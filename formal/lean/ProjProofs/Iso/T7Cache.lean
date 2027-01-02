import Mathlib.Tactic
import ProjModel.Gen.iso19111.search_cache.s01
import ProjModel.Gen.iso19111.search_cache.s02
import ProjModel.Gen.iso19111.shared.s02
import ProjModel.Gen.iso19111.alternatives.s03
import ProjModel.Gen.iso19111.json.s01

/-! # The cache of a search, the state of a list of candidates, and a JSON text around its fields -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ProjModel.T7Cache

open ProjModel Gen.iso19111

variable {α : Type} [Num α]

/-- Dropping everything counts one more write, modulo 2^64, and leaves the count of searches as it is: after it no row and no CRS comes out, even while a search runs, and a ticket given
before is no longer the one of the cache. -/
theorem t7_clear (c : search_cache.SearchCache α) :
    c.clear = { c with generation := (c.generation + 1) % 2 ^ 64, state := default } ∧ (∀ sql params, c.clear.rows sql params = none) ∧ (∀ key, c.clear.crs key = none) ∧
      (0 ≤ c.generation → c.generation < 2 ^ 64 → c.clear.generation ≠ c.generation) := by
  refine ⟨rfl, fun sql params => ?_, fun key => ?_, fun h0 h1 => ?_⟩
  · unfold search_cache.SearchCache.rows
    split
    · rfl
    · rfl
  · unfold search_cache.SearchCache.crs
    split
    · rfl
    · rfl
  · show (c.generation + 1) % 2 ^ 64 ≠ c.generation
    omega

/-- The end of a search counts one search less and empties the cache exactly when it was the last one; the start counts one more and touches nothing else. A search that starts and ends
inside another leaves the cache as it was, rows and CRSs included, and one that runs alone leaves it empty and closed. -/
theorem t7_begin_end (c : search_cache.SearchCache α) (h0 : 0 ≤ c.searching) (h1 : c.searching < 2 ^ 64) :
    c.begin = { c with searching := c.searching + 1 } ∧
      (1 ≤ c.searching → c.end'.searching = c.searching - 1) ∧
      (c.searching = 1 → c.end' = { c with searching := 0, generation := (c.generation + 1) % 2 ^ 64, state := default }) ∧
      (c.searching ≠ 1 → c.end'.state = c.state ∧ c.end'.generation = c.generation) ∧
      (1 ≤ c.searching → c.begin.end' = c) ∧
      (c.searching = 0 → c.begin.end' = c.clear ∧ c.begin.end'.active = false) := by
  have e : c.end' = if c.searching = 1 then ({ c with searching := Rs.wrapU 64 (c.searching - 1) } : search_cache.SearchCache α).clear
      else { c with searching := Rs.wrapU 64 (c.searching - 1) } := rfl
  have b : c.begin.end' = if c.searching + 1 = 1 then ({ c with searching := Rs.wrapU 64 (c.searching + 1 - 1) } : search_cache.SearchCache α).clear
      else { c with searching := Rs.wrapU 64 (c.searching + 1 - 1) } := rfl
  have w : Rs.wrapU 64 (c.searching + 1 - 1) = c.searching := by unfold Rs.wrapU; omega
  rw [w] at b
  refine ⟨rfl, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [e]
    have w : Rs.wrapU 64 (c.searching - 1) = c.searching - 1 := by unfold Rs.wrapU; omega
    split <;> exact w
  · rw [e, if_pos h, h]; rfl
  · rw [e, if_neg h]; exact ⟨rfl, rfl⟩
  · rw [b, if_neg (by omega)]
  · rw [b, if_pos (by omega)]
    refine ⟨rfl, ?_⟩
    show (decide (c.searching > 0)) = false
    rw [h]
    rfl

private theorem t7_foldl_sum {β : Type} (l : List β) (f : β → ℤ) (n : ℤ) (g : β → ℤ → Id (ForInStep ℤ)) (hg : ∀ x s, g x s = pure (ForInStep.yield (s + f x))) :
    Id.run (forIn l n g) = n + (l.map f).sum := by
  induction l generalizing n with
  | nil => simp
  | cons x l ih =>
    rw [List.forIn_cons, hg]
    show Id.run (forIn l (n + f x) g) = _
    rw [ih]
    simp [add_assoc]

/-- The bytes of a text in a cell; a number and an empty cell have none out of the cell. -/
def t7Text : factory.Cell α → ℤ
  | .Text text => Rs.slen text
  | _ => 0

/-- The size counted for the rows kept: 24 bytes for each row, 24 for each cell, and the bytes of the texts; so it is never below 24 bytes a row, and 0 only when there is no row. -/
theorem t7_size_of_rows (rows : Array (Array (factory.Cell α))) :
    search_cache.size_of_rows rows = (rows.toList.map fun row => 24 + (row.toList.map fun cell => 24 + t7Text cell).sum).sum ∧
      24 * (rows.size : ℤ) ≤ search_cache.size_of_rows rows ∧ (search_cache.size_of_rows rows = 0 ↔ rows = #[]) := by
  have key : search_cache.size_of_rows rows = (rows.toList.map fun row => 24 + (row.toList.map fun cell => 24 + t7Text cell).sum).sum := by
    unfold search_cache.size_of_rows
    dsimp only
    rw [bind_pure, ← Array.forIn_toList, t7_foldl_sum _ (fun row => 24 + (row.toList.map fun cell => 24 + t7Text cell).sum), zero_add]
    intro row n
    rw [← Array.forIn_toList]
    have := t7_foldl_sum row.toList (fun cell => 24 + t7Text cell) (n + 24) (fun cell r => pure (ForInStep.yield (r + (24 + match cell with
      | factory.Cell.Text text => Rs.slen text
      | _ => 0)))) (by intro x s; cases x <;> rfl)
    show (ForInStep.yield (Id.run (forIn row.toList (n + 24) _)) : ForInStep ℤ) = ForInStep.yield _
    rw [← add_assoc, ← this]
    rfl
  have low : ∀ l : List (Array (factory.Cell α)), 24 * (l.length : ℤ) ≤ (l.map fun row => 24 + (row.toList.map fun cell => 24 + t7Text cell).sum).sum := by
    intro l
    induction l with
    | nil => simp
    | cons row l ih =>
      have : 0 ≤ (row.toList.map fun cell => 24 + t7Text cell).sum := by
        refine List.sum_nonneg fun x hx => ?_
        obtain ⟨cell, _, rfl⟩ := List.mem_map.1 hx
        cases cell <;> simp [t7Text, Rs.slen]
        omega
      rw [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      omega
  have low := low rows.toList
  rw [← key, Array.length_toList] at low
  refine ⟨key, low, fun h => ?_, fun h => by rw [h]; rfl⟩
  rw [h] at low
  exact Array.eq_empty_of_size_eq_zero (by omega)

/-- Giving a list of candidates back the state it had: the candidate in use, or the mark for none, and the last failure are those of the state; the warning is pending again when a line of
the log ends with its text, and otherwise stays what it was. Nothing else changes, and two times is as once. -/
theorem t7_restore_state (a : alternatives.Alternatives α) (state : alternatives.PointState) (log : Array alternatives.LogLine) :
    let warned := log.any fun line => Rs.endsWith line.text (Rs.pStr (alternatives.WARN_SUFFIX (α := α)))
    a.restore_state state log = { a with current := state.current.getD (2 ^ 64 - 1), warn := a.warn || warned, last_failure := state.last_failure } ∧
      (a.restore_state state log).restore_state state log = a.restore_state state log := by
  dsimp only
  have key : ∀ a : alternatives.Alternatives α, a.restore_state state log = { a with current := state.current.getD (2 ^ 64 - 1), warn := a.warn || log.any fun line => Rs.endsWith line.text (Rs.pStr (alternatives.WARN_SUFFIX (α := α))), last_failure := state.last_failure } := by
    intro a
    unfold alternatives.Alternatives.restore_state
    dsimp only
    split
    · next h => rw [h, Bool.or_true]; rfl
    · next h => rw [Bool.eq_false_iff.2 h, Bool.or_false]; rfl
  refine ⟨key a, ?_⟩
  rw [key (a.restore_state state log), key a]
  simp only [Bool.or_assoc, Bool.or_self]

/-- The text of a list of candidates for a programmer: how many there are and what is done when the best one cannot be used. -/
theorem t7_alternatives_debug (a : alternatives.Alternatives α) (before : String) :
    a.fmt before = .ok (before ++ "Alternatives { candidates: " ++ toString (a.items.size : ℤ) ++ ", policy: " ++
      (match a.policy with | .Warn => "Warn" | .Error => "Error" | .Discard => "Discard") ++ ", .. }") := by
  show Except.ok _ = Except.ok _
  simp only [String.append_assoc]
  rfl

/-- What a JSON writer has written once the object is open, with the field that names the schema when the format has one. -/
def t7Opened (format : json.JsonFormat) : json.Writer :=
  let w := (json.Writer.new (α := α) format).start_object (α := α)
  if format.schema = "" then w else (w.key (α := α) "$schema").string (α := α) format.schema

/-- A JSON text fails exactly when the writer of its fields does, for the same reason. Otherwise it is that writer's text with the object closed. The writer of the
fields starts after the open brace, and after the name of the schema when the format has one. -/
theorem t7_export_wrapped (format : json.JsonFormat) (write : json.Writer → Except model.FactoryError json.Writer) :
    (∀ e, json.export_wrapped (α := α) format write = .error e ↔ write (t7Opened (α := α) format) = .error e) ∧
      (∀ s, json.export_wrapped (α := α) format write = .ok s ↔ ∃ w, write (t7Opened (α := α) format) = .ok w ∧ s = (w.end_object (α := α)).out) ∧
      (format.schema = "" → (t7Opened (α := α) format).out = "{") := by
  have key : json.export_wrapped (α := α) format write = (write (t7Opened (α := α) format)).map fun w => (w.end_object (α := α)).out := by
    unfold json.export_wrapped t7Opened
    dsimp only
    by_cases h : format.schema = ""
    · rw [if_neg (by simp [h]), if_pos h]
      cases write _ <;> rfl
    · rw [if_pos (by simpa using h), if_neg h]
      cases write _ <;> rfl
  rw [key]
  refine ⟨fun e => ?_, fun s => ?_, fun h => ?_⟩
  · cases write (t7Opened (α := α) format) <;> simp [Except.map]
  · cases write (t7Opened (α := α) format) <;> simp [Except.map, eq_comm]
  · unfold t7Opened
    rw [if_pos h]
    rfl

end ProjModel.T7Cache

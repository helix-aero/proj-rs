import ProjProofs.LemmasC
import ProjModel.Gen.projsync
import ProjModel.Gen.engine.nkg.s08

/-! # The list of files of the public server: blanks and words; the error of a Nordic operation -/

namespace ProjModel.Q5Sync

open ProjModel ProjModel.Gen

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

variable {α : Type} [Num α]

/-- The blank under the cursor. -/
def q5_blank (p : projsync.Reader) : Bool :=
  (Option.map (fun x : Int => decide (x = 32 ∨ x = 9 ∨ x = 10 ∨ x = 13)) (Rs.getO p.bytes p.position)).getD false

theorem q5_skip (l : List ℕ) (f : ℕ → projsync.Reader → Id (ForInStep projsync.Reader))
    (hf : ∀ i s, f i s = if ¬ q5_blank s = true then ForInStep.done s else ForInStep.yield { s with position := s.position + 1 }) :
    ∀ s : projsync.Reader, ∃ k ≤ l.length, forIn (m := Id) l s f = ({ s with position := s.position + (k : Int) } : projsync.Reader) ∧
      (∀ i < k, q5_blank { s with position := s.position + (i : Int) } = true) ∧
      (k = l.length ∨ q5_blank { s with position := s.position + (k : Int) } = false) := by
  induction l with
  | nil => intro s; exact ⟨0, le_refl _, by simp, by simp, .inl rfl⟩
  | cons a l ih =>
    intro s
    rw [List.forIn_cons, hf]
    by_cases c : q5_blank s = true
    · rw [if_neg (by simp [c])]
      obtain ⟨k, h1, h2, h3, h4⟩ := ih { s with position := s.position + 1 }
      refine ⟨k + 1, by simp; omega, ?_, ?_, ?_⟩
      · show forIn (m := Id) l _ f = _
        rw [h2]; push_cast; rw [show s.position + ((k : Int) + 1) = s.position + 1 + k by omega]
      · intro i hi
        cases i with
        | zero => simpa using c
        | succ i => have := h3 i (by omega); push_cast; rwa [show s.position + ((i : Int) + 1) = s.position + 1 + i by omega]
      · rcases h4 with h4 | h4
        · exact .inl (by simp [h4])
        · right; push_cast; rwa [show s.position + ((k : Int) + 1) = s.position + 1 + k by omega]
    · rw [if_pos c]
      exact ⟨0, by simp, by simp; rfl, by simp, .inr (by simpa using c)⟩

/-- **The next byte of the list of files, after the blanks**: only blanks of JSON (space, tab, line feed, carriage return) are passed over, and the
byte then seen is none of them, for a text of less than a million bytes. -/
theorem q5_reader_peek (self : projsync.Reader) (h0 : 0 ≤ self.position) (small : self.bytes.size < Rs.loopFuel) :
    let r := projsync.Reader.skip_space (α := α) self
    r.bytes = self.bytes ∧ self.position ≤ r.position ∧
      (∀ c, projsync.Reader.peek (α := α) r = some c → ¬ (c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13)) ∧
      ∀ i, self.position ≤ i → i < r.position → ∃ c, Rs.getO self.bytes i = some c ∧ (c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13) := by
  dsimp only
  obtain ⟨k, h1, h2, h3, h4⟩ := q5_skip (List.range' 0 Rs.loopFuel) (fun _ s => if ¬ q5_blank s = true then ForInStep.done s else ForInStep.yield { s with position := s.position + 1 })
    (fun _ _ => rfl) self
  have sk : projsync.Reader.skip_space (α := α) self = { self with position := self.position + (k : Int) } := by
    rw [← h2]
    unfold projsync.Reader.skip_space
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Id.run, bind, pure]
    rfl
  have some' : ∀ i : Int, q5_blank { self with position := i } = true → ∃ c, Rs.getO self.bytes i = some c ∧ (c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13) := by
    intro i h
    unfold q5_blank at h
    dsimp only at h
    cases e : Rs.getO self.bytes i with
    | none => rw [e] at h; cases h
    | some c => rw [e] at h; exact ⟨c, rfl, of_decide_eq_true h⟩
  rw [sk]
  refine ⟨rfl, by dsimp only; omega, ?_, ?_⟩
  · intro c hc
    unfold projsync.Reader.peek at hc
    dsimp only at hc
    rcases h4 with h4 | h4
    · exfalso
      rw [List.length_range'] at h4
      have : (self.bytes.size : Int) ≤ self.position + k := by omega
      unfold Rs.getO at hc
      rw [Array.getElem?_eq_none (by omega)] at hc; cases hc
    · unfold q5_blank at h4
      dsimp only at h4
      rw [hc] at h4
      exact of_decide_eq_false h4
  · intro i a b
    dsimp only at b
    have := h3 (i - self.position).toNat (by omega)
    rw [show self.position + ((i - self.position).toNat : Int) = i by omega] at this
    exact some' i this

/-- **A word of the list of files** (`true`, `false`, `null`) is read where it stands and passed over whole; any other text there is refused, and the
message names the place, which has not moved. -/
theorem q5_literal (self : projsync.Reader) (word : String) (value : projsync.Json α) :
    (∀ v r, projsync.Reader.literal self word value = .ok (v, r) → v = value ∧ r.position = self.position + Rs.slen word ∧ r.bytes = self.bytes ∧
      (Rs.bytes word).toList <+: (Rs.slice self.bytes self.position (Int.ofNat self.bytes.size)).toList) ∧
    ∀ e, projsync.Reader.literal self word value = .error e → e = projsync.Reader.error (α := α) self "invalid literal" ∧
      (toString self.position).toList <:+: e.toList := by
  unfold projsync.Reader.literal
  dsimp only
  by_cases c : (Rs.bytes word).toList.isPrefixOf (Rs.slice self.bytes self.position (Int.ofNat self.bytes.size)).toList = true
  · rw [if_pos c]
    exact ⟨fun v r h => by cases h; exact ⟨rfl, rfl, rfl, List.isPrefixOf_iff_prefix.mp c⟩, fun e h => by cases h⟩
  · rw [if_neg c]
    refine ⟨fun v r h => (by cases h), fun e h => ?_⟩
    cases h
    refine ⟨rfl, "[json.exception.parse_error] at byte ".toList, ": invalid literal".toList, ?_⟩
    unfold projsync.Reader.error
    have two : ": " ++ "invalid literal" = ": invalid literal" := by decide
    rw [← String.toList_append, ← String.toList_append, String.append_assoc (s₂ := ": ") (s₃ := "invalid literal"), two]

/-- **A Nordic operation is the one the base describes under this code**, authority `NKG`; when the base has none, the only error is the one of a base
that does not serve. -/
theorem q5_nkg_load (code : String) :
    (∀ found, engine.nkg.load (α := α) code = .ok found ↔ ∃ more, engine.nkg.describe (α := α) (outside.embedded (α := α)) "NKG" code #[] = .ok (found, more)) ∧
      ∀ e, engine.nkg.load (α := α) code = .error e → e = .Unsupported "proj.db" := by
  unfold engine.nkg.load projdb.with_db
  dsimp only
  cases h : engine.nkg.describe (α := α) (outside.embedded (α := α)) "NKG" code #[] with
  | error e => exact ⟨fun f => ⟨fun k => (by cases k), fun ⟨_, k⟩ => by cases k⟩, fun e k => by cases k; rfl⟩
  | ok r =>
    obtain ⟨f, more⟩ := r
    exact ⟨fun g => ⟨fun k => (by cases k; exact ⟨more, rfl⟩), fun ⟨_, k⟩ => by cases k; rfl⟩, fun e k => by cases k⟩

end ProjModel.Q5Sync

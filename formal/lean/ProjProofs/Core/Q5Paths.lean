import ProjProofs.LemmasC
import ProjModel.Gen.network.s04
import ProjModel.Gen.network_cache.s01
import ProjModel.Gen.projections.models.json

/-! # Where files are looked for, how long a lock is waited for, blanks of a JSON text -/

namespace ProjModel.Q5Paths

open ProjModel ProjModel.Gen

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

variable {α : Type} [Num α]

/-- **The folders given by the program are the only ones looked in**: after they are set, the search path is their list, in their order,
without the empty ones, whatever the environment says. -/
theorem q5_searchpath (self : network.GridContext α) (paths : Array String) (h : paths ≠ #[]) :
    network.GridContext.searchpath (network.GridContext.replace_search_paths self paths) =
        Rs.join (paths.filter fun p => !p.isEmpty) (String.singleton (datadir.LIST_SEPARATOR (α := α))) ∧
      network.GridContext.added_search_paths (network.GridContext.replace_search_paths self paths) = paths := by
  refine ⟨?_, rfl⟩
  have e : paths.isEmpty = false := by simpa [Array.isEmpty_iff] using h
  unfold network.GridContext.searchpath datadir.Lookup.of
  split
  · unfold datadir.Lookup.searchpath datadir.Lookup.hermetic'
    show Id.run _ = _
    simp [network.GridContext.added_search_paths, network.GridContext.replace_search_paths, e, h]
  · unfold datadir.Lookup.searchpath
    show Id.run _ = _
    simp [network.GridContext.added_search_paths, network.GridContext.replace_search_paths, e, h]

/-- **With no folder at all, the search path is empty**: a context without folders of its own, the reading of the user folder switched off and
no `PROJ_DATA`. This build has no folder written in the program and none beside it. -/
theorem q5_searchpath_none (self : network.GridContext α) (h0 : network.GridContext.added_search_paths self = #[])
    (h1 : network.GridContext.is_hermetic self = false) (h2 : network.GridContext.has_explicit_user_directory self = false)
    (h3 : datadir.skip_user_directory (α := α) = true) (h4 : datadir.proj_data_env (α := α) = none) :
    network.GridContext.searchpath self = "" ∧ datadir.relative_share_proj (α := α) = none ∧ datadir.compiled_data_dir (α := α) = none := by
  refine ⟨?_, rfl, rfl⟩
  unfold network.GridContext.searchpath datadir.Lookup.of
  rw [if_neg (by simp [h1])]
  simp [h0, h2, h3, h4, datadir.Lookup.searchpath, datadir.relative_share_proj, datadir.compiled_data_dir, Id.run, Rs.join]

theorem q5_parseInt (lo hi v : Int) (s : String) (h : (Rs.parseInt lo hi s).toOption = some v) : lo ≤ v ∧ v ≤ hi := by
  unfold Rs.parseInt at h
  dsimp only at h
  split at h
  · split at h
    · rename_i c; cases h; exact c
    · cases h
  · cases h

/-- **The number of tries of a lock** fits in 32 bits whatever `PROJ_LOCK_MAX_ITERS` holds. -/
theorem q5_lock_max_iterations : -(2 ^ 31) ≤ network_cache.lock_max_iterations (α := α) ∧ network_cache.lock_max_iterations (α := α) ≤ 2 ^ 31 - 1 := by
  unfold network_cache.lock_max_iterations
  dsimp only
  split
  · split
    · cases h : (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Rs.trim ‹String›)).toOption with
      | none => simp
      | some v => exact q5_parseInt _ _ _ _ h
    · unfold network_cache.DEFAULT_LOCK_ITERATIONS; decide
  · unfold network_cache.DEFAULT_LOCK_ITERATIONS; decide

/-- **An address is a name that starts with `http://` or `https://`**, in small letters. -/
theorem q5_is_http (name : String) :
    network.is_http (α := α) name = true ↔ "http://".toList <+: name.toList ∨ "https://".toList <+: name.toList := by
  unfold network.is_http Rs.startsWith Rs.pStr
  rw [Bool.or_eq_true, ← List.isPrefixOf_iff_prefix, ← List.isPrefixOf_iff_prefix]
  generalize "http://".toList.isPrefixOf name.toList = a
  generalize "https://".toList.isPrefixOf name.toList = b
  cases a <;> cases b <;> decide

/-- The blank under the cursor. -/
def q5_blank (p : projections.models.json.Parser) : Bool :=
  (Option.map (fun x => decide (x = 32 ∨ x = 9 ∨ x = 10 ∨ x = 13)) (Rs.getO p.bytes p.index)).getD false

theorem q5_skip (l : List ℕ) (f : ℕ → projections.models.json.Parser → Id (ForInStep projections.models.json.Parser))
    (hf : ∀ i s, f i s = if ¬ q5_blank s = true then ForInStep.done s else ForInStep.yield { s with index := s.index + 1 }) :
    ∀ s : projections.models.json.Parser, ∃ k ≤ l.length, forIn (m := Id) l s f = ({ s with index := s.index + (k : Int) } : projections.models.json.Parser) ∧
      (∀ i < k, q5_blank { s with index := s.index + (i : Int) } = true) ∧
      (k = l.length ∨ q5_blank { s with index := s.index + (k : Int) } = false) := by
  induction l with
  | nil => intro s; exact ⟨0, le_refl _, by simp, by simp, .inl rfl⟩
  | cons a l ih =>
    intro s
    rw [List.forIn_cons, hf]
    by_cases c : q5_blank s = true
    · rw [if_neg (by simp [c])]
      obtain ⟨k, h1, h2, h3, h4⟩ := ih { s with index := s.index + 1 }
      refine ⟨k + 1, by simp; omega, ?_, ?_, ?_⟩
      · show forIn (m := Id) l _ f = _
        rw [h2]; push_cast; rw [show s.index + ((k : Int) + 1) = s.index + 1 + k by omega]
      · intro i hi
        cases i with
        | zero => simpa using c
        | succ i => have := h3 i (by omega); push_cast; rwa [show s.index + ((i : Int) + 1) = s.index + 1 + i by omega]
      · rcases h4 with h4 | h4
        · exact .inl (by simp [h4])
        · right; push_cast; rwa [show s.index + ((k : Int) + 1) = s.index + 1 + k by omega]
    · rw [if_pos c]
      exact ⟨0, by simp, by simp; rfl, by simp, .inr (by simpa using c)⟩

/-- **The next byte of a JSON text, after the blanks**: only blanks are passed over, and the byte given is the one under the new place and is no
blank, for a text of less than a million bytes. -/
theorem q5_peek (self : projections.models.json.Parser) (h0 : 0 ≤ self.index) (small : self.bytes.size < Rs.loopFuel) :
    let r := projections.models.json.Parser.peek (α := α) self
    r.2.bytes = self.bytes ∧ self.index ≤ r.2.index ∧ r.1 = Rs.getO self.bytes r.2.index ∧ (∀ c, r.1 = some c → ¬ (c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13)) ∧
      ∀ i, self.index ≤ i → i < r.2.index → ∃ c, Rs.getO self.bytes i = some c ∧ (c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13) := by
  dsimp only
  have eq : projections.models.json.Parser.peek (α := α) self =
      (Rs.getO (projections.models.json.Parser.skip (α := α) self).bytes (projections.models.json.Parser.skip (α := α) self).index,
        projections.models.json.Parser.skip (α := α) self) := rfl
  obtain ⟨k, h1, h2, h3, h4⟩ := q5_skip (List.range' 0 Rs.loopFuel) (fun _ s => if ¬ q5_blank s = true then ForInStep.done s else ForInStep.yield { s with index := s.index + 1 })
    (fun _ _ => rfl) self
  have sk : projections.models.json.Parser.skip (α := α) self = { self with index := self.index + (k : Int) } := by
    rw [← h2]
    unfold projections.models.json.Parser.skip
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Id.run, bind, pure]
    rfl
  have some' : ∀ i : Int, q5_blank { self with index := i } = true → ∃ c, Rs.getO self.bytes i = some c ∧ (c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13) := by
    intro i h
    unfold q5_blank at h
    dsimp only at h
    cases e : Rs.getO self.bytes i with
    | none => rw [e] at h; cases h
    | some c => rw [e] at h; exact ⟨c, rfl, of_decide_eq_true h⟩
  rw [eq, sk]
  refine ⟨rfl, by dsimp only; omega, rfl, ?_, ?_⟩
  · intro c hc
    dsimp only at hc
    rcases h4 with h4 | h4
    · exfalso
      rw [List.length_range'] at h4
      have : (self.bytes.size : Int) ≤ self.index + k := by omega
      unfold Rs.getO at hc
      rw [Array.getElem?_eq_none (by omega)] at hc; cases hc
    · unfold q5_blank at h4
      dsimp only at h4
      rw [hc] at h4
      exact of_decide_eq_false h4
  · intro i a b
    dsimp only at b
    have := h3 (i - self.index).toNat (by omega)
    rw [show self.index + ((i - self.index).toNat : Int) = i by omega] at this
    exact some' i this

end ProjModel.Q5Paths

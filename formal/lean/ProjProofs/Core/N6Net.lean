import ProjProofs.LemmasC
import ProjModel.Gen.network.s01
import ProjModel.Gen.network.s04
import ProjModel.Gen.crs.s01

/-! # `network`, `crs`: small readings

Over any `Num`. The environment, the disk and the database are not in the model: a statement here holds for all of them. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.N6Net

open Gen.network LotC

variable {α : Type} [Num α]

theorem of_toOption {ε β : Type} {x : Except ε β} {a : β} (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | ok b => cases h; rfl
  | error e => cases h

/-- A variable of the environment counts only when it is set and is not empty; its value is then taken as it is. -/
theorem n6_nonempty_env (k v : String) : nonempty_env (α := α) k = some v ↔ Gen.outside.var (α := α) k = .ok v ∧ v ≠ "" := by
  unfold nonempty_env
  rw [Option.filter_eq_some_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨of_toOption h1, ?_⟩
    rintro rfl; exact absurd h2 (by decide)
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1]; rfl, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro h; exact h2 (String.isEmpty_iff.1 h)

/-- A `proj.ini` that is read is one found in the directories of the context, and is 100 KiB at most: a longer one counts as none. -/
theorem n6_read_proj_ini (c : GridContext α) (t : String) (h : read_proj_ini c = some t) :
    Rs.slen t ≤ 102400 ∧ ∃ path, Gen.datadir.Lookup.find (α := α) (Gen.datadir.Lookup.of (α := α) c) "proj.ini" (fun p => Gen.outside.is_file (α := α) p) = some path ∧
      Gen.outside.read_to_string (α := α) path = .ok t := by
  unfold read_proj_ini at h
  rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨path, h1, h⟩ := h
  dsimp only at h
  replace h := Option.bind_eq_some_iff.1 h
  obtain ⟨text, h2, h⟩ := h
  split at h
  · next c =>
    cases h
    exact ⟨by simpa using c, path, h1, of_toOption h2⟩
  · cases h

/-- The address of a grid that can be downloaded alone is never empty. -/
theorem n6_direct_url (name u : String) (h : direct_url (α := α) name = some u) : u ≠ "" := by
  unfold direct_url at h
  replace h := Option.bind_eq_some_iff.1 h
  obtain ⟨st, _, h⟩ := h
  replace h := Option.bind_eq_some_iff.1 h
  obtain ⟨url, _, h⟩ := h
  replace h := Option.bind_eq_some_iff.1 h
  obtain ⟨d, _, h⟩ := h
  by_cases hd : d = some 1
  · replace h := (if_pos hd).symm.trans h
    rw [Option.filter_eq_some_iff] at h
    rintro rfl; exact absurd h.2 (by decide)
  · replace h := (if_neg hd).symm.trans h
    cases h

/-- A name that starts with a slash of either kind, `./`, `../` or `~/` is an explicit path; a name under three bytes is one
only when it starts that way. -/
theorem n6_is_explicit_path (name : String) :
    (Rs.getO (Rs.bytes name) 0 = some 47 ∨ Rs.getO (Rs.bytes name) 0 = some 92 → is_explicit_path (α := α) name = true) ∧
    (Rs.startsWith name (Rs.pStr "./") = true ∨ Rs.startsWith name (Rs.pStr "../") = true ∨ Rs.startsWith name (Rs.pStr "~/") = true →
      is_explicit_path (α := α) name = true) ∧
    (is_explicit_path (α := α) name = true → (Rs.bytes name).size < 3 → Rs.getO (Rs.bytes name) 0 = some 47 ∨ Rs.getO (Rs.bytes name) 0 = some 92 ∨
      ∃ p ∈ ["./", ".\\", "../", "..\\", "~/", "~\\"], Rs.startsWith name (Rs.pStr p) = true) := by
  unfold is_explicit_path
  simp only [id_run, id_pure]
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h) <;> (rw [h]; rfl)
  · intro h
    split
    · rfl
    · rw [if_pos (by rcases h with h | h | h <;> simp [h])]
  · intro h hs
    split at h
    · next c =>
      cases hb : Rs.getO (Rs.bytes name) 0 with
      | none => rw [hb] at c; cases c
      | some b => rw [hb] at c; simpa [or_assoc] using Or.imp_right (Or.inl (b := False)) (by simpa using c : b = 47 ∨ b = 92) |>.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl (h.elim id False.elim)))
    · split at h
      · next c =>
        right; right
        rcases c with ((((c | c) | c) | c) | c) | c <;> exact ⟨_, by simp, c⟩
      · exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have := h.1.1.1
        simp only [Int.ofNat_eq_natCast] at this
        omega

end ProjModel.N6Net

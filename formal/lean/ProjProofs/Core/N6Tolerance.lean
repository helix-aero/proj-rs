import ProjProofs.LemmasC
import ProjModel.Gen.gie

/-! # `gie`: a tolerance

Over any `Num`: the reading of the digits is the one of the standard library. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N6Tolerance

open LotC

variable {α : Type} [Num α]

/-- A tolerance read in a test file: the number is the one written at the front of the text, up to some byte and without
the marks `_`, and what is left (its unit) is the text from this same byte to the end. -/
theorem n6_take_tolerance_number (text rest : String) (v : α) (h : Gen.gie.take_tolerance_number (α := α) text = some (v, rest)) :
    ∃ e : Int, Rs.parseF (Rs.replace (Rs.sliceStr text 0 e) (Rs.pChar '_') "") = (.ok v : Except Unit α) ∧ rest = Rs.sliceStr text e (Rs.slen text) := by
  unfold Gen.gie.take_tolerance_number at h
  extract_lets e0 bytes s0 s1 jp at h
  have q : ∀ x y, jp x y = some (v, rest) → ∃ e : Int, Rs.parseF (Rs.replace (Rs.sliceStr text 0 e) (Rs.pChar '_') "") = (.ok v : Except Unit α) ∧ rest = Rs.sliceStr text e (Rs.slen text) := by
    intro x y h
    unfold jp at h
    beta_reduce at h
    obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨w, h1, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      refine ⟨_, ?_, rfl⟩
      revert h1
      cases Rs.parseF (α := α) _ with
      | ok a => intro h1; cases h1; rfl
      | error a => intro h1; cases h1
  clear_value jp
  split at h <;> exact q _ _ h

end ProjModel.N6Tolerance

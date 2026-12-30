import ProjProofs.LemmasC
import ProjModel.Gen.crs.s00
import ProjModel.Gen.network_chunks.s04

/-! # The steps between two CRS, in full; the bytes read from a window -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R5Assemble

open LotC Gen.crs

variable {α : Type} [Num α]

private theorem r5_push (a : Array String) (x : String) : a.push x = a ++ #[x] := by
  apply Array.ext' ; simp

private theorem r5_noop (x y : Array String) (h : x = y) :
    (if x.isEmpty = true then (pure (x ++ #["+proj=noop"]) : Id (Array String)) else pure x) = if y.isEmpty = true then #["+proj=noop"] else y := by
  subst h
  by_cases e : x.isEmpty = true
  · rw [ite_eq_left e, ite_eq_left e, Array.isEmpty_iff.1 e]; rfl
  · rw [ite_eq_right e, ite_eq_right e]; rfl

end ProjModel.R5Assemble

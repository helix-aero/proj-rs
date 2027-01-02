import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.defmodel.s00

/-! # `defmodel`: the names of a bound and of a displacement kind -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.models.defmodel

/-- A bound is read from a name exactly when that name is the one it is written with. -/
theorem Bound.parse_iff (text message : String) (b : Bound) :
    Bound.parse (α := ℝ) text message = .ok b ↔ text = Bound.as_str (α := ℝ) b := by
  unfold Bound.parse
  constructor
  · intro h
    split at h
    all_goals first
      | (simp only [Except.ok.injEq] at h; subst h; rfl)
      | (simp [parsing] at h)
  · intro h
    subst h
    cases b <;> rfl

/-- A displacement kind is read from a name exactly when that name is the one it is written with. -/
theorem Displacement.parse_iff (text : String) (d : Displacement) :
    Displacement.parse (α := ℝ) text = .ok d ↔ text = Displacement.as_str (α := ℝ) d := by
  unfold Displacement.parse
  constructor
  · intro h
    split at h
    all_goals first
      | (simp only [Except.ok.injEq] at h; subst h; rfl)
      | (simp [parsing] at h)
  · intro h
    subst h
    cases d <;> rfl

end ProjModel.Gen.projections.models.defmodel

import ProjProofs.LemmasC
import ProjModel.Gen.engine.nkg.s01

/-! # `nkg`: the method codes -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.engine.nkg

open LotC

/-- EPSG methods read as position vector: 1031, 1033, 1053, 1065; as coordinate frame: 1032, 1056, 1066;
every other code is refused. -/
theorem geocentric_convention_table (m : Int) :
    (geocentric_convention (α := ℝ) m = .ok .PositionVector ↔ m = 1031 ∨ m = 1033 ∨ m = 1053 ∨ m = 1065) ∧
    (geocentric_convention (α := ℝ) m = .ok .CoordinateFrame ↔ m = 1032 ∨ m = 1056 ∨ m = 1066) := by
  unfold geocentric_convention
  split <;> constructor <;> simp_all

end ProjModel.Gen.engine.nkg

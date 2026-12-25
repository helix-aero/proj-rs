import ProjProofs.LemmasA
import ProjModel.Gen.projections.spheroid.s01

/-! # `spheroid`: `geoc`, geographic to geocentric latitude -/

namespace ProjModel.Gen.projections.spheroid

open Real ProjModel.LotA

/-- The two conversions `Geoc` uses undo each other, on the same side of the `1e-9` cut of the source. -/
theorem latitude_round_trip (phi one_es : ℝ) (h1 : 0 < one_es) (h : |phi| ≤ π / 2 - 1.0e-9)
    (h' : |arctan (one_es * tan phi)| ≤ π / 2 - 1.0e-9) :
    Gen.engine.geocentric_to_geographic (Gen.engine.geographic_to_geocentric phi one_es) one_es = phi := by
  have hp := abs_le.mp h
  have hp' := abs_le.mp h'
  have hlt : |phi| < π / 2 := lt_of_le_of_lt h (by norm_num)
  unfold Gen.engine.geocentric_to_geographic Gen.engine.geographic_to_geocentric
  simp only [fracPi2_real, num_eq, num_tan, num_atan, lit1, gt_iff_lt, not_lt.mpr hp.1, not_lt.mpr hp.2, or_self, false_or]
  by_cases he : one_es = 1
  · simp only [he, or_true, ite_true]
  · simp only [he, ite_false, not_lt.mpr hp'.1, not_lt.mpr hp'.2, or_self]
    rw [tan_arctan, mul_div_cancel_left₀ _ h1.ne', arctan_tan (abs_lt.mp hlt).1 (abs_lt.mp hlt).2]

end ProjModel.Gen.projections.spheroid

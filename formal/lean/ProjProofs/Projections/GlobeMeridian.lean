import ProjProofs.Projections.Globe
import ProjProofs.Core.RoundTripBounds

/-! # The latitude of a meridian arc and back, as an inverse gives it -/

namespace ProjModel.Gen.projections.globe

open Real

/-- The latitude of a meridian arc and back is never refused, for a third flattening up to `1/100`. -/
theorem meridian_near {n phi : ℝ} (hn : |n| ≤ 1 / 100) (h : |phi| ≤ π / 2) :
    |Gen.projmath.Meridian.inverse (Gen.projmath.Meridian.new n) (Gen.projmath.Meridian.forward (Gen.projmath.Meridian.new n) phi)|
      ≤ π / 2 + 1e-9 := by
  have a := Gen.projmath.Meridian.round_trip hn phi
  have b : 3500 * |n| ^ 7 ≤ 1e-9 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg n) hn 7) (by norm_num)).trans (by norm_num)
  have c := abs_add_le (Gen.projmath.Meridian.inverse (Gen.projmath.Meridian.new n)
    (Gen.projmath.Meridian.forward (Gen.projmath.Meridian.new n) phi) - phi) phi
  rw [sub_add_cancel] at c
  linarith

end ProjModel.Gen.projections.globe

import ProjProofs.LemmasC
import ProjProofs.Projections.GridSample
import ProjModel.Gen.projections.gridshift.s06

/-! # Grids: a height node without data is refused, and where the biquadratic window moves the value jumps -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift

open LotC

/-- `g_interpolate` changes its window of three nodes at the middle of a cell. There the two quadratics differ by one
eighth of the third difference of the four nodes: the biquadratic shift is continuous only where that is zero. -/
theorem GridInv.biquadratic_window_jump (f0 f1 f2 f3 : ℝ) :
    quadratic (3 / 2) f0 f1 f2 - quadratic (1 / 2) f1 f2 f3 = (f3 - 3 * f2 + 3 * f1 - f0) / 8 := by
  simp only [quadratic, num_add, num_sub, num_mul, one_lit]
  norm_num
  ring

/-- A biquadratic plan never answers when the first node of its height band holds no data. -/
theorem GridInv.g_biquad_nodata (node : Node ℝ) (ix iy : ℤ) (fx fy : ℝ) (plan : Plan) (sample : ℤ)
    (hz : plan.z = some sample) (nd : sample_raw node sample ix iy = none) :
    g_biquad node ix iy fx fy plan = none := by
  have r : (Rs.rangeI 0 3).toList = [0, 1, 2] := by simp [Rs.rangeI, List.range_succ]
  unfold g_biquad
  dsimp only
  simp only [hz, ← Array.forIn_toList, r, List.forIn_cons, add_zero, nd, Option.bind_eq_bind, Option.bind_none]
  cases plan.x <;> cases plan.y <;> simp

end ProjModel.Gen.projections.gridshift

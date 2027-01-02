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

/-- A horizontal shift read with a height band answers nothing when the height does not interpolate, bilinear or
biquadratic. -/
theorem GridInv.g_shift_nodata (plan : Plan) (take : ℤ → Option ℝ) (x y z : ℤ) (hx : plan.x = some x) (hy : plan.y = some y)
    (hz : plan.z = some z) (nd : take z = none) : g_shift plan take = none := by
  unfold g_shift
  cases h1 : take x <;> cases h2 : take y <;> simp [hx, hy, hz, nd, h1, h2]

end ProjModel.Gen.projections.gridshift

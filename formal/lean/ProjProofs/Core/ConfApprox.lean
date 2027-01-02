import ProjProofs.Core.TmercApprox
import ProjProofs.LemmasA
import ProjModel.Gen.tmerc_approx.s01

/-! # `tmerc_approx`: the origin of the projection goes to the false origin -/

namespace ProjModel.Gen.tmerc_approx

open Real LemmasB

set_option linter.all false

/-- Whatever the ellipsoid, the point `(lam0, phi0)` is projected to `(x0, y0)`. -/
theorem ApproxTmerc.origin (ell : ellipsoid.Ellipsoid ℝ) (lam0 phi0 k0 x0 y0 : ℝ) (hl : |lam0| ≤ π)
    (hp : |phi0| ≤ π / 2) :
    ApproxTmerc.forward (ApproxTmerc.from_radians ell lam0 phi0 k0 x0 y0) lam0 phi0 = .ok ⟨x0, y0⟩ := by
  set s := ApproxTmerc.from_radians ell lam0 phi0 k0 x0 y0 with hs
  have f1 : s.lam0 = lam0 := rfl
  have f2 : s.x0 = x0 := rfl
  have f3 : s.y0 = y0 := rfl
  have f4 : s.k0 = k0 := rfl
  have f5 : s.ml0 = projmath.Meridian.forward s.meridian phi0 := rfl
  have pp := pi_pos
  have unit : ApproxTmerc.fwd_unit s 0 phi0 = .ok (0, 0) := by
    unfold ApproxTmerc.fwd_unit
    num_goal
    rw [ite_eq_right (by rw [not_or, not_lt, not_lt]; constructor <;> linarith), f5]
    simp
  have z : angle.adjlon (angle.adjlon lam0 - s.lam0) = 0 := by
    rw [f1, adjlon_id hl, sub_self, adjlon_id (by rw [abs_zero]; exact pp.le)]
  unfold ApproxTmerc.forward
  num_goal
  simp only [not_true_eq_false, false_or, LotA.clampF_eq hp, z, unit, f2, f3]
  simp [bind, Except.bind, pure, Except.pure]

end ProjModel.Gen.tmerc_approx

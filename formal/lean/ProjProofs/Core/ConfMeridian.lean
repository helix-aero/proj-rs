import ProjProofs.Core.Tmerc
import ProjProofs.LemmasA

/-! # `tmerc`: the central meridian is a straight line -/

namespace ProjModel.Gen.tmerc

open Real LemmasB

set_option linter.all false

/-- The exact transverse Mercator sends every point of the central meridian to the easting `x0`, on every ellipsoid and
for whatever series coefficients. -/
theorem Tmerc.central_meridian_straight (self : Tmerc ℝ) (hl : |self.lam0| ≤ π) (phi : ℝ) (hp : |phi| ≤ π / 2) :
    ∃ north, Tmerc.forward_rad self self.lam0 phi = .ok ⟨self.x0, north⟩ := by
  set β := Gen.projmath.auxlat_convert phi self.cbg with hβ
  have h0 : √(sin β ^ 2 + (cos β * cos 0) ^ 2) = 1 := by
    rw [cos_zero, mul_one, sin_sq_add_cos_sq, sqrt_one]
  set cn' := Complex.arg ⟨cos β * cos 0, sin β⟩ with hn
  set d := clenshaw_complex self.gtu (sin (2 * cn')) (cos (2 * cn')) (Real.sinh (2 * arsinh 0))
    (Real.cosh (2 * arsinh 0)) with hd
  have d2 : d.2 = 0 := by
    have key := clenshaw_complex_eq self.gtu cn' (arsinh 0)
    rw [← hd] at key
    have im := congrArg Complex.im key
    have z : ∀ k ∈ Finset.range 6, (((Rs.idx self.gtu k : ℝ) : ℂ) *
        Complex.sin (2 * (k + 1) * ((cn' : ℂ) + (arsinh 0 : ℝ) * Complex.I))).im = 0 := by
      intro k _
      have e : (2 : ℂ) * (k + 1) * ((cn' : ℂ) + (arsinh 0 : ℝ) * Complex.I) = ((2 * (k + 1) * cn' : ℝ) : ℂ) := by
        rw [arsinh_zero]; push_cast; ring
      rw [e, ← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.ofReal_im]
    rw [Complex.im_sum, Finset.sum_eq_zero z] at im
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at im
    exact im
  have a0 : Gen.fmath.asinh (0 : ℝ) = 0 := by
    unfold Gen.fmath.asinh
    num_goal
    split
    · ring
    · exact arsinh_zero
  have unit := Tmerc.forward_eq self 0 phi β cn' 0 hβ hn (by rw [sin_zero]; ring) (by rw [h0]; exact one_pos) d hd
  have lim : |Gen.fmath.asinh (0 : ℝ) + d.2| ≤ CE_LIMIT := by
    rw [a0, d2, add_zero, abs_zero]
    unfold CE_LIMIT
    norm_num
  rw [if_pos lim, a0, d2, add_zero, mul_zero] at unit
  have z : angle.adjlon (angle.adjlon self.lam0 - self.lam0) = 0 := by
    rw [adjlon_id hl, sub_self, adjlon_id (by rw [abs_zero]; exact pi_pos.le)]
  have big : ¬ (π / 2 + 1.0e-12 < |phi|) := by
    have : (0 : ℝ) < 1.0e-12 := by norm_num
    exact not_lt.2 (by linarith)
  refine ⟨self.a * (self.qn * (cn' + d.1) + self.zb) + self.y0, ?_⟩
  unfold Tmerc.forward_rad
  num_goal
  simp only [if_neg big, not_true_eq_false, false_or, LotA.clampF_eq hp, z, unit]
  simp [bind, Except.bind, pure, Except.pure]

end ProjModel.Gen.tmerc

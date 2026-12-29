import ProjProofs.Core.TmercApprox
import ProjProofs.Core.RectifyingRoundTrip
import ProjProofs.Core.MeridianArc

/-! # `tmerc_approx`: the public round trip on the central meridian -/

namespace ProjModel.Gen.tmerc_approx

open Real LemmasB projmath

/-- The inverse meridian series undoes the forward one to `3500 |n|^7`. -/
theorem flat_meridian_back {n : ℝ} (hn : |n| ≤ 1 / 100) (phi : ℝ) :
    |Gen.projmath.Meridian.inverse (Gen.projmath.Meridian.new n)
        (Gen.projmath.Meridian.forward (Gen.projmath.Meridian.new n) phi) - phi| ≤ 3500 * |n| ^ 7 := by
  have hb := abs_le.mp hn
  have hr : rectifying_radius n ≠ 0 := by
    rw [rectifying_radius_eq]
    have : 0 < 1 + n := by linarith
    have h2 : 0 ≤ n ^ 2 := sq_nonneg n
    have h4 : 0 ≤ n ^ 4 := by positivity
    have h6 : 0 ≤ n ^ 6 := by positivity
    exact (div_pos (by linarith) this).ne'
  have h := rectifying_round_trip hn phi
  rw [phi_to_mu, mu_to_phi] at h
  simp only [Option.map_some, Option.getD_some] at h
  unfold Gen.projmath.Meridian.inverse Gen.projmath.Meridian.forward Gen.projmath.Meridian.new
  simp only [phi_to_mu, mu_to_phi, Option.getD_some]
  rw [mul_div_cancel_left₀ _ hr]
  exact h

/-- **Public round trip on the central meridian.** The point `(λ₀, φ)`, in radians, goes to
`(x₀, y₀ + a k0 (M(φ) - ml0))`, and the public inverse gives back `λ₀` and a latitude within `3500 |n|^7` of `φ`,
both in degrees. -/
theorem ApproxTmerc.flat_central_round_trip (o : ApproxTmerc ℝ) (n phi : ℝ) (hn : |n| ≤ 1 / 100)
    (hm : o.meridian = Gen.projmath.Meridian.new n) (ha : o.a ≠ 0) (hra : o.ra = 1 / o.a) (hk : o.k0 ≠ 0)
    (hl : |o.lam0| ≤ π) (hp : |phi| + 3500 * |n| ^ 7 < π / 2) :
    ∃ xy ψ, ApproxTmerc.forward o o.lam0 phi = .ok xy ∧ xy.east = o.x0 ∧
      xy.north = o.a * (o.k0 * (Gen.projmath.Meridian.forward o.meridian phi - o.ml0)) + o.y0 ∧
      ApproxTmerc.inverse o xy = .ok ⟨Rs.toDegrees o.lam0, Rs.toDegrees ψ⟩ ∧ |ψ - phi| ≤ 3500 * |n| ^ 7 := by
  have hback := flat_meridian_back hn phi
  rw [← hm] at hback
  set ψ := Gen.projmath.Meridian.inverse o.meridian (Gen.projmath.Meridian.forward o.meridian phi) with hψ
  have h7 : 0 ≤ 3500 * |n| ^ 7 := by positivity
  have hphi : |phi| ≤ π / 2 := by linarith
  have hψb : |ψ| < π / 2 := by
    have := abs_sub_abs_le_abs_sub ψ phi
    linarith
  have hc := ApproxTmerc.central_meridian o hk phi (by rw [← hψ]; exact hψb)
  rw [← hψ] at hc
  have hpb := abs_le.mp hphi
  have z : Gen.angle.adjlon (0 : ℝ) = 0 := adjlon_id (by rw [abs_zero]; exact pi_pos.le)
  have hclamp : Rs.clampF phi (-(π / 2)) (π / 2) = phi := by
    unfold Rs.clampF
    num_goal
    rw [ite_eq_right (not_lt.mpr hpb.1), ite_eq_right (not_lt.mpr hpb.2)]
  refine ⟨⟨o.a * 0 + o.x0, o.a * (o.k0 * (Gen.projmath.Meridian.forward o.meridian phi - o.ml0)) + o.y0⟩, ψ,
    ?_, ?_, rfl, ?_, hback⟩
  · unfold ApproxTmerc.forward
    num_goal
    simp only [fracPi2_real, hclamp, adjlon_id hl, sub_self, z, hc.1]
  · show o.a * 0 + o.x0 = o.x0
    ring
  · have ex : (o.a * 0 + o.x0 - o.x0) * o.ra = 0 := by ring
    have ey : (o.a * (o.k0 * (Gen.projmath.Meridian.forward o.meridian phi - o.ml0)) + o.y0 - o.y0) * o.ra =
        o.k0 * (Gen.projmath.Meridian.forward o.meridian phi - o.ml0) := by
      rw [hra]; field_simp; ring
    unfold ApproxTmerc.inverse
    num_goal
    simp only [Gen.coord.Projected.is_finite, ex, ey, hc.2, zero_add, adjlon_id hl]
    rfl

end ProjModel.Gen.tmerc_approx

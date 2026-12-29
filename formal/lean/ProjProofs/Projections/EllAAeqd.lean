import ProjProofs.Projections.Aeqd

/-! # `aeqd`: the polar aspects of the sphere -/

namespace ProjModel.Gen.projections.aeqd

open Real LemmasB

/-- Sphere, polar aspects: wherever the forward answers at least `EPS10` from the pole of the projection, the inverse
gives the point back exactly. -/
theorem Aeqd.round_trip_polar (self : Aeqd ℝ) (hg : self.geodesic = none) (hm : self.meridian = none)
    (hu : self.guam = false) (hmode : self.mode = .North ∨ self.mode = .South) (lam phi x y : ℝ) (h1 : -π < lam)
    (h2 : lam ≤ π) (hp : |phi| < π / 2) (far : EPS10 ≤ √(x ^ 2 + y ^ 2))
    (ok : Aeqd.forward self lam phi = .ok (x, y)) : Aeqd.inverse self x y = .ok (lam, phi) := by
  obtain ⟨l, u⟩ := abs_lt.mp hp
  have hE := eps_pos
  unfold Aeqd.forward Aeqd.forward_sphere at ok
  unfold Aeqd.inverse Aeqd.inverse_sphere
  rcases hmode with h | h
  · simp only [hg, hm, hu, h, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false, ite_true,
      Option.isNone_none] at ok ⊢
    num_at ok
    split at ok
    · cases ok
    cases ok
    simp only [fracPi2_real] at far ⊢
    have hr : 0 < π / 2 + -phi := by linarith
    have hd : √(((π / 2 + -phi) * sin lam) ^ 2 + ((π / 2 + -phi) * -cos lam) ^ 2) = π / 2 + -phi := by
      rw [mul_neg, neg_sq, sqrt_polar hr.le]
    rw [hd] at far
    num_goal
    simp only [hd, not_lt.mpr far, gt_iff_lt, not_lt.mpr (show π / 2 + -phi ≤ π by linarith), ite_false]
    rw [arg_of (r := π / 2 + -phi) (θ := lam) hr (by ring) rfl h1 h2,
      show π / 2 - (π / 2 + -phi) = phi by ring]
  · simp only [hg, hm, hu, h, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false, ite_true,
      Option.isNone_none] at ok ⊢
    num_at ok
    split at ok
    · cases ok
    cases ok
    simp only [fracPi2_real] at far ⊢
    have hr : 0 < π / 2 + phi := by linarith
    have hd : √(((π / 2 + phi) * sin lam) ^ 2 + ((π / 2 + phi) * cos lam) ^ 2) = π / 2 + phi := sqrt_polar hr.le _
    rw [hd] at far
    num_goal
    simp only [hd, not_lt.mpr far, gt_iff_lt, not_lt.mpr (show π / 2 + phi ≤ π by linarith), ite_false]
    rw [arg_of (r := π / 2 + phi) (θ := lam) hr rfl rfl h1 h2, show π / 2 + phi - π / 2 = phi by ring]

end ProjModel.Gen.projections.aeqd

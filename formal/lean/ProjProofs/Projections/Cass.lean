import ProjProofs.Projections.Globe
import ProjProofs.Projections.GenericInverse
import ProjModel.Gen.projections.cass.s02

/-! # `cass`: the Cassini projection -/

namespace ProjModel.Gen.projections.cass

open Real LemmasB

/-- On the sphere the inverse gives back every point of the hemisphere centred on the origin meridian. -/
theorem Cass.sphere_round_trip (self : Cass ℝ) (hs : self.meridian = none) (lam phi x y : ℝ) (hl : |lam| < π / 2)
    (hp : |phi| < π / 2) (ok : Cass.forward self lam phi = .ok (x, y)) : Cass.inverse self x y = .ok (lam, phi) := by
  have hcp := cos_pos' hp
  have hcl := cos_pos' hl
  have hm := abs_lt.mp hl
  unfold Cass.forward at ok
  simp only [hs] at ok
  num_at ok
  simp only [Option.isNone_none, ite_true, Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨hx, hy⟩ := ok
  set m := cos phi * sin lam with hmm
  have h1 : -1 < m ∧ m < 1 := by
    have a := abs_lt.mp (not_le.mp (abs_sin_lt hl))
    have := cos_le_one phi
    constructor <;> nlinarith
  have hcx : cos x = √(1 - m ^ 2) := by rw [← hx, cos_arcsin]
  have hcx0 : 0 < cos x := by rw [hcx]; exact sqrt_pos.mpr (by nlinarith)
  have hcx2 : cos x ^ 2 = 1 - m ^ 2 := by rw [hcx, sq_sqrt (by nlinarith)]
  have hsx : sin x = m := by rw [← hx, sin_arcsin h1.1.le h1.2.le]
  -- `y + phi0` is the angle of `(cos lam, tan phi)`, whose length is `cos x / cos phi`
  have hd : cos (y + self.phi0) = cos phi * cos lam / cos x ∧ sin (y + self.phi0) = sin phi / cos x := by
    have hn : ‖(⟨cos lam, tan phi⟩ : ℂ)‖ = cos x / cos phi := by
      rw [Complex.norm_def, Complex.normSq_mk, tan_eq_sin_div_cos]
      rw [show cos lam * cos lam + sin phi / cos phi * (sin phi / cos phi) = (cos x / cos phi) ^ 2 by
        rw [div_pow, hcx2, hmm]; field_simp
        linear_combination cos phi ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq phi]
      exact sqrt_sq (by positivity)
    have hz : (⟨cos lam, tan phi⟩ : ℂ) ≠ 0 := fun h => hcl.ne' (congrArg Complex.re h)
    rw [← hy, sub_add_cancel, Complex.cos_arg hz, Complex.sin_arg, hn]
    constructor
    · field_simp
    · simp only [tan_eq_sin_div_cos]; field_simp
  unfold Cass.inverse
  simp only [hs]
  num_goal
  rw [hd.1, hd.2, div_mul_cancel₀ _ hcx0.ne', arcsin_sin' hp.le, tan_eq_sin_div_cos, hsx,
    arg_of (r := cos phi / cos x) (θ := lam) (by positivity) (by ring) (by rw [hmm]; ring) (by linarith [pi_pos])
      (by linarith [pi_pos])]

private theorem bind_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β} (h : (m >>= f) = .ok b) :
    ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- On the ellipsoid, whatever the inverse answers is the nearest latitude to a point whose own forward, hyperbolic or not, is
the one asked for, to `1e-12`. -/
theorem Cass.ellipsoid_inverse_sound (self : Cass ℝ) (m : Gen.projmath.Meridian ℝ) (hs : self.meridian = some m)
    (x y lam phi : ℝ) (ok : Cass.inverse self x y = .ok (lam, phi)) :
    ∃ p x' y', phi = globe.cap p ∧ |p| ≤ π / 2 + 1e-9 ∧ Cass.forward self lam p = .ok (x', y') ∧ |x' - x| < 1e-12 ∧ |y' - y| < 1e-12 := by
  unfold Cass.inverse at ok
  simp only [hs] at ok
  obtain ⟨⟨l, p⟩, found, ok⟩ := bind_ok ok
  obtain ⟨rfl, h2, h3⟩ := globe.on_globe_sound ok
  obtain ⟨x', y', h, a, b⟩ := generic_inverse.generic_inverse_sound _ _ _ _ _ _ _ _ found
  refine ⟨p, x', y', h2.symm, h3, ?_, by norm_num at a ⊢; exact a, by norm_num at b ⊢; exact b⟩
  unfold Cass.forward
  simp only [hs, Option.isNone_some, Bool.false_eq_true, ite_false]
  exact h

end ProjModel.Gen.projections.cass

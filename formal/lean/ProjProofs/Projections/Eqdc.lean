import ProjProofs.Projections.Globe
import ProjProofs.LemmasB
import ProjModel.Gen.projections.eqdc.s01
import ProjModel.Gen.projections.eqdc.s02

/-! # `eqdc`: the equidistant conic projection -/

namespace ProjModel.Gen.projections.eqdc

open Real LemmasB

/-- Distance along the meridian, as the forward measures it, and its inverse. -/
noncomputable def Eqdc.along (o : Eqdc ℝ) (phi : ℝ) : ℝ :=
  match o.meridian with
  | some m => Gen.projmath.Meridian.forward m phi
  | none => phi

noncomputable def Eqdc.back (o : Eqdc ℝ) (d : ℝ) : ℝ :=
  match o.meridian with
  | some m => Gen.projmath.Meridian.inverse m d
  | none => d

/-- On the side of the apex the longitude comes back exactly, in both hemispheres, and the latitude is the inverse of
the meridian series at its forward, no farther than the pole: nothing else is lost. -/
theorem Eqdc.round_trip (self : Eqdc ℝ) (lam phi x y : ℝ) (h1 : -π < lam * self.n) (h2 : lam * self.n ≤ π)
    (side : 0 < (self.c - self.along phi) * self.n)
    (near : |self.back (self.along phi)| ≤ π / 2 + 1e-9) (ok : Eqdc.forward self lam phi = .ok (x, y)) :
    Eqdc.inverse self x y = .ok (lam, globe.cap (self.back (self.along phi))) := by
  rw [← globe.on_globe_cap near]
  have hn : self.n ≠ 0 := by rintro h; rw [h, mul_zero] at side; exact lt_irrefl _ side
  have ok' : (self.c - self.along phi) * sin (lam * self.n) = x ∧
      self.rho0 - (self.c - self.along phi) * cos (lam * self.n) = y := by
    unfold Eqdc.forward at ok
    num_at ok
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    unfold Eqdc.along
    cases hm : self.meridian <;> simp only [hm] at ok ⊢ <;> exact ok
  obtain ⟨hx, hy⟩ := ok'
  have hy' : self.rho0 - y = (self.c - self.along phi) * cos (lam * self.n) := by rw [← hy]; ring
  obtain ⟨neg, pos⟩ := cone_back side h1 h2
  unfold Eqdc.inverse
  num_goal
  rw [hy', ← hx]
  rcases lt_or_gt_of_ne hn with h | h
  · obtain ⟨a, b, c⟩ := neg h
    rw [a, ite_eq_right (show ¬ -(self.c - self.along phi) = 0 by linarith), ite_eq_left h, c, neg_neg,
      mul_div_cancel_right₀ _ hn, sub_sub_cancel]
    unfold Eqdc.back
    cases self.meridian <;> rfl
  · obtain ⟨a, b, c⟩ := pos h
    rw [a, ite_eq_right b.ne', ite_eq_right (not_lt.mpr (le_of_lt h)), c, mul_div_cancel_right₀ _ hn, sub_sub_cancel]
    unfold Eqdc.back
    cases self.meridian <;> rfl

/-- On the sphere the round trip is exact. -/
theorem Eqdc.sphere_round_trip (self : Eqdc ℝ) (hs : self.meridian = none) (lam phi x y : ℝ) (h1 : -π < lam * self.n)
    (h2 : lam * self.n ≤ π) (side : 0 < (self.c - phi) * self.n) (hp : |phi| ≤ π / 2) (ok : Eqdc.forward self lam phi = .ok (x, y)) :
    Eqdc.inverse self x y = .ok (lam, phi) := by
  have a : self.along phi = phi := by unfold Eqdc.along; rw [hs]
  have b : self.back phi = phi := by unfold Eqdc.back; rw [hs]
  rw [Eqdc.round_trip self lam phi x y h1 h2 (by rwa [a]) (by rw [a, b]; linarith [(by norm_num : (0 : ℝ) < 1e-9)]) ok, a, b, globe.cap_eq hp]

/-- Two points of a meridian are on the map as far apart as on the ellipsoid, in the length `along`. -/
theorem Eqdc.equidistant (self : Eqdc ℝ) (lam phi phi' : ℝ) :
    ∃ x y x' y', Eqdc.forward self lam phi = .ok (x, y) ∧ Eqdc.forward self lam phi' = .ok (x', y') ∧
      √((x - x') ^ 2 + (y - y') ^ 2) = |self.along phi - self.along phi'| := by
  have e : ∀ p, Eqdc.forward self lam p = .ok ((self.c - self.along p) * sin (lam * self.n),
      self.rho0 - (self.c - self.along p) * cos (lam * self.n)) := by
    intro p
    unfold Eqdc.forward Eqdc.along
    num_goal
    cases self.meridian <;> rfl
  refine ⟨_, _, _, _, e phi, e phi', ?_⟩
  rw [← sqrt_sq_eq_abs]
  congr 1
  linear_combination (self.along phi - self.along phi') ^ 2 * sin_sq_add_cos_sq (lam * self.n)

end ProjModel.Gen.projections.eqdc

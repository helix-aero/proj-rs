import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjModel.Gen.projections.more.s02

/-! # `poly`: what a point returned by the Newton inverse satisfies -/

namespace ProjModel.Gen.projections.more

open Real ProjModel.LotA

/-- The Newton step of the spherical inverse, for the ordinate `y` and `b = x² + y²`. -/
noncomputable def polyStep (y b phi : ℝ) : ℝ :=
  (y * (phi * tan phi + 1) - phi - 1 / 2 * (phi * phi + b) * tan phi) / ((phi - y) / tan phi - 1)

/-- Within `1e-10` of the latitude of origin the inverse answers the equator, `lam = x`. -/
theorem Poly.inverse_equator (self : Poly ℝ) (x y : ℝ) (hs : self.meridian = none) (h : |self.phi0 + y| ≤ 1e-10) :
    Poly.inverse self x y = .ok (x, 0) := by
  have h' : |self.phi0 + y| ≤ 1.0e-10 := by norm_num at h ⊢; exact h
  unfold Poly.inverse
  simp only [hs, num_abs, lit0]
  rw [ite_eq_left h']; rfl

/-- Elsewhere on the sphere, a returned latitude is a Newton step of at most `1e-10` away from the previous iterate
(a slow convergence, or a latitude past a pole, is an error, never a point), and `sin phi` times the longitude is the direction
of `(x, y)` seen from the centre of the arc: all the way round, where PROJ 9.9.1 reads an arcsine and folds the far half. -/
theorem Poly.inverse_stop (self : Poly ℝ) (x y lam phi : ℝ) (hs : self.meridian = none) (h : 1e-10 < |self.phi0 + y|)
    (ok : Poly.inverse self x y = .ok (lam, phi)) :
    lam = Complex.arg ⟨1 - (self.phi0 + y - phi) * tan phi, x * tan phi⟩ / sin phi ∧ |phi| ≤ π / 2 ∧
      ∃ prev, |polyStep (self.phi0 + y) (x * x + (self.phi0 + y) * (self.phi0 + y)) prev| ≤ 1e-10 ∧
        phi = prev - polyStep (self.phi0 + y) (x * x + (self.phi0 + y) * (self.phi0 + y)) prev := by
  have h' : ¬ |self.phi0 + y| ≤ 1.0e-10 := by norm_num at h ⊢; exact h
  unfold Poly.inverse at ok
  simp only [hs, num_abs, lit0, lit1, litHalf, num_tan, num_atan2, fracPi2_real, num_sin, pure_ok, throw_error] at ok
  rw [ite_eq_right h'] at ok
  set Y := self.phi0 + y
  set b := x * x + Y * Y
  obtain ⟨s, hloop, ok⟩ := ProjModel.LotC.bind_eq_ok ok
  have key := ProjModel.LotC.while_inv_e Rs.loopFuel _ s _
    (fun s : ℝ × Int => 0 < s.2 ∧ s.2 ≤ 10)
    (fun s : ℝ × Int => ∃ prev, |polyStep Y b prev| ≤ 1e-10 ∧ s.1 = prev - polyStep Y b prev)
    (fun s => s.2.toNat) ⟨by norm_num, le_refl _⟩ (by simp [Rs.loopFuel]) ?_ hloop
  · obtain ⟨prev, h1, h2⟩ := key
    split at ok
    · cases ok
    rename_i hp
    injection ok with ok
    injection ok with e1 e2
    rw [e2] at e1 h2 hp
    exact ⟨e1.symm, not_lt.mp hp, prev, h1, h2⟩
  · intro i s t hP ht
    change (if |polyStep Y b s.1| ≤ 1.0e-10 then _ else _) = _ at ht
    split at ht
    · rename_i c
      cases ht
      exact ⟨s.1, le_trans c (by norm_num), rfl⟩
    · split at ht
      · cases ht
      · rename_i c
        cases ht
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · show (0 : Int) < s.2 - 1; omega
        · show s.2 - 1 ≤ 10; omega
        · show (s.2 - 1).toNat < s.2.toNat; omega

/-- The Newton step of the ellipsoidal inverse, for the shifted ordinate `y` and `r = y² + x²`. -/
noncomputable def polyEllStep (es one_es : ℝ) (m : Gen.projmath.Meridian ℝ) (y r phi : ℝ) : ℝ :=
  let sp := sin phi
  let cp := cos phi
  let s2ph := sp * cp
  let mlp := √(1 - es * sp * sp)
  let c := sp * mlp / cp
  let ml := Gen.projmath.Meridian.forward m phi
  let mlb := ml * ml + r
  let mlp' := one_es / (mlp * mlp * mlp)
  (ml + ml + c * mlb - 2 * y * (c * ml + 1)) /
    (es * s2ph * (mlb - 2 * y * ml) / c + 2 * (y - ml) * (c * mlp' - 1 / s2ph) - mlp' - mlp')

/-- On the ellipsoid, a returned latitude is a last Newton step of at most `1e-12` from an iterate off the poles
(20 steps without that, or a latitude past a pole, is an error), and the longitude follows from it, all the way round. -/
theorem Poly.inverse_stop_ell (self : Poly ℝ) (m : Gen.projmath.Meridian ℝ) (x y lam phi : ℝ)
    (hs : self.meridian = some m) (h : 1e-10 < |y + self.ml0|)
    (ok : Poly.inverse self x y = .ok (lam, phi)) :
    lam = Complex.arg ⟨1 - (y + self.ml0 - Gen.projmath.Meridian.forward m phi) * (tan phi * √(1 - self.es * sin phi * sin phi)),
        x * (tan phi * √(1 - self.es * sin phi * sin phi))⟩ / sin phi ∧ |phi| ≤ π / 2 ∧
      ∃ prev, 1e-12 ≤ |cos prev| ∧
        |polyEllStep self.es self.one_es m (y + self.ml0) ((y + self.ml0) * (y + self.ml0) + x * x) prev| ≤ 1e-12 ∧
        phi = prev + polyEllStep self.es self.one_es m (y + self.ml0) ((y + self.ml0) * (y + self.ml0) + x * x) prev := by
  have h' : ¬ |y + self.ml0| ≤ 1.0e-10 := by norm_num at h ⊢; exact h
  unfold Poly.inverse at ok
  simp only [hs, num_abs, lit0, lit1, lit2, num_tan, num_atan2, fracPi2_real, num_sin, num_cos, num_sqrt, pure_ok, throw_error] at ok
  rw [ite_eq_right h'] at ok
  set Y := y + self.ml0
  set r := Y * Y + x * x
  obtain ⟨s, hloop, ok⟩ := ProjModel.LotC.bind_eq_ok ok
  have key := ProjModel.LotC.while_inv_e Rs.loopFuel _ s _
    (fun s : ℝ × Int => 0 ≤ s.2 ∧ s.2 ≤ 20)
    (fun s : ℝ × Int => s.2 ≠ 0 → ∃ prev, 1e-12 ≤ |cos prev| ∧
      |polyEllStep self.es self.one_es m Y r prev| ≤ 1e-12 ∧ s.1 = prev + polyEllStep self.es self.one_es m Y r prev)
    (fun s => s.2.toNat) ⟨by norm_num, le_refl _⟩ (by simp [Rs.loopFuel]) ?_ hloop
  · split at ok
    · cases ok
    rename_i g
    obtain ⟨prev, h0, h1, h2⟩ := key g
    split at ok
    · cases ok
    rename_i hp
    injection ok with ok
    injection ok with e1 e2
    rw [e2] at e1 h2 hp
    exact ⟨e1.symm, not_lt.mp hp, prev, h0, h1, h2⟩
  · intro i s t hP ht
    split at ht
    · rename_i stop
      cases ht
      intro g
      exact absurd g stop
    rename_i go
    split at ht
    · cases ht
    rename_i off
    change (if |polyEllStep self.es self.one_es m Y r s.1| ≤ 1.0e-12 then _ else _) = _ at ht
    split at ht
    · rename_i c
      cases ht
      intro _
      exact ⟨s.1, le_trans (by norm_num) (not_lt.mp off), le_trans c (by norm_num), rfl⟩
    · rename_i tiny
      cases ht
      have : s.2 ≠ 0 := not_not.mp go
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show 0 ≤ s.2 - 1; omega
      · show s.2 - 1 ≤ 20; omega
      · show (s.2 - 1).toNat < s.2.toNat; omega

end ProjModel.Gen.projections.more

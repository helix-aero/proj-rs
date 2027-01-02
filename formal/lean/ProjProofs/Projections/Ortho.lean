import ProjProofs.LemmasB
import ProjModel.Gen.projections.ortho.s01

/-! # `ortho`: the orthographic projection, sphere and ellipsoid -/

namespace ProjModel.Gen.projections.ortho

open Real LemmasB

/-- What `build` stores that the round trips need. -/
structure Ortho.Built (o : Ortho ℝ) : Prop where
  k0 : o.k0 ≠ 0
  rot : o.sinalpha ^ 2 + o.cosalpha ^ 2 = 1
  oblique : o.mode = .Oblique →
    |o.phi0| < π / 2 ∧ o.sinph0 = sin o.phi0 ∧ o.cosph0 = cos o.phi0

theorem Ortho.rotate_back (self : Ortho ℝ) (hb : self.Built) (x y : ℝ) :
    Ortho.rotate_inv self (Ortho.rotate_fwd self x y).1 (Ortho.rotate_fwd self x y).2 = (x, y) := by
  have hk := hb.k0
  have hr := hb.rot
  unfold Ortho.rotate_inv Ortho.rotate_fwd
  num_goal
  simp only [Prod.mk.injEq]
  constructor
  · field_simp; linear_combination x * hr
  · field_simp; linear_combination y * hr

theorem eps_pos : (0 : ℝ) < EPS10 := by show (0 : ℝ) < 1.0e-10; norm_num

theorem clamp_eq {phi : ℝ} (h : |phi| < π / 2) : clamp_asin (sin phi) = phi := by
  unfold clamp_asin
  num_goal
  rw [ite_eq_right (abs_sin_lt h), arcsin_sin' h.le]

theorem arg_im {x lam : ℝ} (hx : x ≠ 0) (h : Complex.arg ⟨0, x⟩ = lam) :
    (if x = 0 then 0 else if x < 0 then -(π / 2) else π / 2) = lam := by
  rw [ite_eq_right hx, ← h]
  split
  · rename_i hn
    exact (arg_of (r := -x) (by linarith) (by simp) (by simp) (by linarith [pi_pos]) (by linarith [pi_pos])).symm
  · rename_i hn
    have : 0 < x := lt_of_le_of_ne (not_lt.mp hn) hx.symm
    exact (arg_of (r := x) this (by simp) (by simp) (by linarith [pi_pos]) (by linarith [pi_pos])).symm

/-- On the sphere, each point of the visible hemisphere comes back, all four modes, whatever `+alpha` and `+k_0`;
nearer than `EPS10` to the origin the code answers the origin. -/
theorem Ortho.sphere_round_trip (self : Ortho ℝ) (hb : self.Built) (hs : self.ellips = false)
    (lam phi x y : ℝ) (h1 : -π < lam) (h2 : lam ≤ π) (hp : |phi| < π / 2)
    (hn : self.mode = .North → 0 ≤ phi) (hsu : self.mode = .South → phi ≤ 0)
    (heq : self.mode = .Equator → 0 ≤ cos phi * cos lam)
    (hob : self.mode = .Oblique → 0 ≤ sin self.phi0 * sin phi + cos self.phi0 * cos phi * cos lam)
    (far : EPS10 < √((Ortho.rotate_inv self x y).1 ^ 2 + (Ortho.rotate_inv self x y).2 ^ 2))
    (ok : Ortho.forward self lam phi = .ok (x, y)) : Ortho.inverse self x y = .ok (lam, phi) := by
  have hE := eps_pos
  have hcos := cos_pos' hp
  have hp' := abs_lt.mp hp
  have back := Ortho.rotate_back self hb
  have main : ∀ u v : ℝ, Ortho.rotate_fwd self u v = (x, y) → EPS10 < √(u ^ 2 + v ^ 2) →
      Ortho.sphere_inverse_unrotated self u v = .ok (lam, phi) → Ortho.inverse self x y = .ok (lam, phi) := by
    intro u v huv _ h
    have := back u v
    rw [huv] at this
    unfold Ortho.inverse Ortho.sphere_inverse
    simp only [hs, this, h]
    rfl
  have far2 : ∀ u v : ℝ, Ortho.rotate_fwd self u v = (x, y) → EPS10 < √(u ^ 2 + v ^ 2) := by
    intro u v huv
    have := back u v
    rw [huv] at this
    rw [this] at far
    exact far
  have cosc : ∀ S C : ℝ, 0 < S → 0 ≤ C → S ^ 2 + C ^ 2 = 1 → ¬ 1 < S ∧ √(1 - S * S) = C := by
    intro S C a b c
    exact ⟨by nlinarith, by rw [show 1 - S * S = C ^ 2 by linarith, sqrt_sq b]⟩
  unfold Ortho.forward Ortho.sphere_forward at ok
  cases hm : self.mode
  · simp only [hs, hm] at ok
    num_at ok
    split at ok
    · cases ok
    simp only [Except.ok.injEq] at ok
    refine main _ _ ok (far2 _ _ ok) ?_
    have hrh : √((cos phi * sin lam) ^ 2 + (cos phi * -cos lam) ^ 2) = cos phi := by
      rw [mul_neg, neg_sq, sqrt_polar hcos.le]
    have hf := far2 _ _ ok
    rw [hrh] at hf
    unfold Ortho.sphere_inverse_unrotated
    simp only [hm]
    num_goal
    rw [hrh]
    simp only [ite_eq_right (not_lt.mpr (cos_le_one phi)), abs_of_pos hcos, ite_eq_right (not_le.mpr hf), and_false,
      ite_false, arccos_cos (hn hm) (by linarith [pi_pos])]
    rw [arg_of (θ := lam) (r := cos phi) hcos (by ring) rfl h1 h2]
  · simp only [hs, hm] at ok
    num_at ok
    split at ok
    · cases ok
    simp only [Except.ok.injEq] at ok
    refine main _ _ ok (far2 _ _ ok) ?_
    have hrh : √((cos phi * sin lam) ^ 2 + (cos phi * cos lam) ^ 2) = cos phi := sqrt_polar hcos.le _
    have hf := far2 _ _ ok
    rw [hrh] at hf
    unfold Ortho.sphere_inverse_unrotated
    simp only [hm]
    num_goal
    rw [hrh]
    simp only [ite_eq_right (not_lt.mpr (cos_le_one phi)), abs_of_pos hcos, ite_eq_right (not_le.mpr hf), and_false,
      ite_false]
    rw [← cos_neg phi, arccos_cos (by linarith [hsu hm]) (by linarith [pi_pos]), neg_neg, cos_neg,
      arg_of (θ := lam) (r := cos phi) hcos rfl rfl h1 h2]
  · simp only [hs, hm] at ok
    num_at ok
    split at ok
    · cases ok
    simp only [Except.ok.injEq] at ok
    refine main _ _ ok (far2 _ _ ok) ?_
    have hf := far2 _ _ ok
    obtain ⟨S, C, hCd, hS, hSC, hrh, hphi, hlam⟩ :=
      azimuth_eq (x := cos phi * sin lam) (y := sin phi) one_pos hp h1 h2 (by ring) (by ring) (hE.trans hf)
    rw [one_mul] at hrh
    rw [hrh] at hf hphi hlam
    obtain ⟨a, b⟩ := cosc S C hS (hCd ▸ heq hm) hSC
    unfold Ortho.sphere_inverse_unrotated
    simp only [hm]
    num_goal
    rw [hrh]
    simp only [ite_eq_right a, b, abs_of_pos hS, ite_eq_right (not_le.mpr hf), hphi, clamp_eq hp]
    congr 2
    split
    · rename_i h0
      rw [h0] at hlam
      have hC0 : C = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact h
        · linarith
      have hsl : cos lam = 0 := by
        rcases mul_eq_zero.mp (hCd ▸ hC0) with h | h
        · linarith
        · exact h
      refine arg_im (mul_ne_zero (mul_ne_zero hcos.ne' ?_) hS.ne') hlam
      intro h
      have := sin_sq_add_cos_sq lam
      rw [h, hsl] at this
      norm_num at this
    · exact hlam
  · obtain ⟨h0, hs0, hc0⟩ := hb.oblique hm
    have hc0' := cos_pos' h0
    simp only [hs, hm, hs0, hc0] at ok
    num_at ok
    split at ok
    · cases ok
    simp only [Except.ok.injEq] at ok
    refine main _ _ ok (far2 _ _ ok) ?_
    have hf := far2 _ _ ok
    obtain ⟨S, C, hCd, hS, hSC, hrh, hphi, hlam⟩ :=
      azimuth (φ₀ := self.phi0) (x := cos phi * sin lam)
        (y := cos self.phi0 * sin phi - sin self.phi0 * cos phi * cos lam) one_pos hc0' hp h1 h2 (by ring) (by ring)
        (hE.trans hf)
    rw [one_mul] at hrh
    rw [hrh] at hf hphi hlam
    obtain ⟨a, b⟩ := cosc S C hS (hCd ▸ hob hm) hSC
    unfold Ortho.sphere_inverse_unrotated
    simp only [hm, hs0, hc0]
    num_goal
    rw [hrh]
    simp only [ite_eq_right a, b, abs_of_pos hS, ite_eq_right (not_le.mpr hf), hphi, clamp_eq hp]
    rw [← mul_assoc] at hlam
    congr 2
    split
    · rename_i h0
      rw [h0] at hlam
      have hsl : cos lam = 0 := by
        rw [hCd, sphere_cos] at h0
        simpa [hS.ne', hcos.ne', hc0'.ne'] using h0
      refine arg_im (mul_ne_zero (mul_ne_zero (mul_ne_zero hcos.ne' ?_) hS.ne') hc0'.ne') hlam
      intro h
      have := sin_sq_add_cos_sq lam
      rw [h, hsl] at this
      norm_num at this
    · exact hlam

end ProjModel.Gen.projections.ortho

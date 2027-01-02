import ProjProofs.LemmasB
import ProjModel.Gen.projections.gnom.s01

/-! # `gnom`: the gnomonic projection of the sphere -/

namespace ProjModel.Gen.projections.gnom

open Real LemmasB

/-- What `build` stores for each mode. -/
def Gnom.Built (self : Gnom ℝ) : Prop :=
  self.geodesic = none ∧
    (self.mode = .Oblique → |self.phi0| < π / 2 ∧ self.sinph0 = sin self.phi0 ∧ self.cosph0 = cos self.phi0)

theorem dist_facts {S C : ℝ} (hC : 0 < C) (h : S ^ 2 + C ^ 2 = 1) :
    sin (arctan (1 / C * S)) = S ∧ √(1 - S * S) = C := by
  have e : √(1 + (1 / C * S) ^ 2) = 1 / C := by
    rw [show 1 + (1 / C * S) ^ 2 = (1 / C) ^ 2 by field_simp; linarith, sqrt_sq (by positivity)]
  constructor
  · rw [sin_arctan, e]; field_simp
  · rw [show 1 - S * S = C ^ 2 by linarith, sqrt_sq hC.le]

/-- Wherever the spherical forward answers, farther than `EPS10` from the origin, the inverse gives the
point back, in the four modes. -/
theorem Gnom.round_trip (self : Gnom ℝ) (hb : self.Built) (lam phi x y : ℝ) (h1 : -π < lam) (h2 : lam ≤ π)
    (hp : |phi| < π / 2) (far : EPS10 < √(x ^ 2 + y ^ 2)) (ok : Gnom.forward self lam phi = .ok (x, y)) :
    Gnom.inverse self x y = .ok (lam, phi) := by
  obtain ⟨hg, hob⟩ := hb
  have hE : (0 : ℝ) < EPS10 := by show (0 : ℝ) < 1.0e-10; norm_num
  have hcos := cos_pos' hp
  have hp' := abs_lt.mp hp
  have far' : ¬ |√(x ^ 2 + y ^ 2)| ≤ (EPS10 : ℝ) := by rw [abs_of_nonneg (sqrt_nonneg _)]; exact not_le.mpr far
  unfold Gnom.forward at ok
  unfold Gnom.inverse
  cases hm : self.mode
  · -- North
    simp only [hg, hm] at ok ⊢
    num_at ok; num_goal
    split at ok
    · cases ok
    rename_i hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨hx, hy⟩ := ok
    have hC : 0 < sin phi := by linarith [not_le.mp hv]
    have hrh : √(x ^ 2 + y ^ 2) = cos phi / sin phi := by
      rw [← hx, ← hy, show 1 / sin phi * cos phi * -cos lam = -(1 / sin phi * cos phi * cos lam) by ring, neg_sq,
        sqrt_polar (by positivity)]
      ring
    rw [ite_eq_right far', hrh, show cos phi / sin phi = tan (π / 2 - phi) by rw [tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div],
      arctan_tan (by linarith) (by
        have : 0 < phi := by
          by_contra hn
          have := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hn) (by linarith)
          linarith
        linarith)]
    congr 2
    · exact arg_of (r := cos phi / sin phi) (by positivity) (by rw [← hy]; ring) (by rw [← hx]; ring) h1 h2
    · ring
  · -- South
    simp only [hg, hm] at ok ⊢
    num_at ok; num_goal
    split at ok
    · cases ok
    rename_i hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨hx, hy⟩ := ok
    have hC : 0 < -sin phi := by linarith [not_le.mp hv]
    have hK : 0 < cos phi / -sin phi := by positivity
    have hrh : √(x ^ 2 + y ^ 2) = cos phi / -sin phi := by
      rw [← hx, ← hy, sqrt_polar (by positivity)]; ring
    rw [ite_eq_right far', hrh, show cos phi / -sin phi = tan (π / 2 - -phi) by
        rw [tan_pi_div_two_sub, tan_eq_sin_div_cos, inv_div, sin_neg, cos_neg],
      arctan_tan (by linarith) (by
        have : phi < 0 := by
          by_contra hn
          have := sin_nonneg_of_nonneg_of_le_pi (not_lt.mp hn) (by linarith)
          linarith
        linarith)]
    congr 2
    · exact arg_of hK (by rw [← hy]; ring) (by rw [← hx]; ring) h1 h2
    · ring
  · -- Equator
    simp only [hg, hm] at ok ⊢
    num_at ok; num_goal
    split at ok
    · cases ok
    rename_i hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨hx, hy⟩ := ok
    have hC : 0 < cos phi * cos lam := by linarith [not_le.mp hv]
    obtain ⟨S, C, hCd, hS, hSC, hrh, hphi, hlam⟩ :=
      azimuth_eq (one_div_pos.mpr hC) hp h1 h2 (by rw [← hx]; ring) hy.symm (hE.trans far)
    rw [← hCd] at hrh hC
    obtain ⟨hsin, hcosz⟩ := dist_facts hC hSC
    rw [← hrh] at hsin
    rw [ite_eq_right far']
    simp only [hsin, hcosz, hphi, hlam, ite_eq_right (abs_sin_lt hp), arcsin_sin' hp.le]
  · -- Oblique
    obtain ⟨h0, hs0, hc0⟩ := hob hm
    have hc0' := cos_pos' h0
    simp only [hg, hm, hs0, hc0] at ok ⊢
    num_at ok; num_goal
    split at ok
    · cases ok
    rename_i hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨hx, hy⟩ := ok
    have hC : 0 < sin self.phi0 * sin phi + cos self.phi0 * cos phi * cos lam := by linarith [not_le.mp hv]
    obtain ⟨S, C, hCd, hS, hSC, hrh, hphi, hlam⟩ :=
      azimuth (one_div_pos.mpr hC) hc0' hp h1 h2 (by rw [← hx]; ring) hy.symm (hE.trans far)
    rw [← hCd] at hrh hC
    obtain ⟨hsin, hcosz⟩ := dist_facts hC hSC
    rw [← hrh] at hsin
    rw [ite_eq_right far']
    simp only [hsin, hcosz, hphi, hlam, ite_eq_right (abs_sin_lt hp), arcsin_sin' hp.le]

end ProjModel.Gen.projections.gnom

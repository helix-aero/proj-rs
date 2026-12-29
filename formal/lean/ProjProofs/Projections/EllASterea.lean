import ProjProofs.LemmasB
import ProjModel.Gen.projections.sterea.s02

/-! # `sterea`: what `gauss_ini` and `build` store -/

namespace ProjModel.Gen.projections.sterea

open Real LemmasB

theorem srat_pos {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (phi0 r : ℝ) : 0 < srat (e * sin phi0) r := by
  have a : |e * sin phi0| < 1 := by
    rw [abs_mul, abs_of_nonneg h0]
    exact lt_of_le_of_lt (mul_le_of_le_one_right h0 (abs_sin_le_one _)) h1
  obtain ⟨l, u⟩ := abs_lt.mp a
  unfold srat
  num_goal
  norm_num only
  exact rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _

/-- What `gauss_ini` computes, for a latitude of origin away from the poles. -/
theorem gauss_ini_values (e n phi0 : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) (hp : |phi0| < π / 2) :
    ∃ g : Gauss ℝ, ∃ χ r : ℝ, gauss_ini e n phi0 = .ok (g, χ, r) ∧ g.e = e ∧ 1 ≤ g.c ∧ 0 < g.k ∧ g.inv_c = 1 / g.c ∧
      g.ratexp = 1 / 2 * g.c * g.e ∧ χ = arcsin (sin phi0 / g.c) ∧ |χ| < π / 2 ∧
      g.c = √(1 + e * e * (cos phi0 * cos phi0) * (cos phi0 * cos phi0) / (1 - e * e)) ∧
      r = √(1 - e * e) / (1 - e * e * sin phi0 * sin phi0) ∧ 0 < r ∧
      (¬ 1 / 2 * phi0 + π / 4 < 1e-10 →
        g.k = tan (1 / 2 * χ + π / 4) / (tan (1 / 2 * phi0 + π / 4) ^ g.c * srat (e * sin phi0) g.ratexp)) := by
  have hes : e * e < 1 := by nlinarith
  have hes0 : 0 ≤ e * e := mul_self_nonneg e
  set c := √(1 + e * e * (cos phi0 * cos phi0) * (cos phi0 * cos phi0) / (1 - e * e)) with hc
  have hc1 : 1 ≤ c := by
    rw [hc]
    refine le_sqrt_of_sq_le ?_
    have : 0 ≤ e * e * (cos phi0 * cos phi0) * (cos phi0 * cos phi0) / (1 - e * e) :=
      div_nonneg (mul_nonneg (mul_nonneg hes0 (mul_self_nonneg _)) (mul_self_nonneg _)) (by linarith)
    linarith
  have hc0 : 0 < c := by linarith
  have hsin : |sin phi0 / c| < 1 := by
    rw [abs_div, abs_of_pos hc0, div_lt_one hc0]
    exact lt_of_lt_of_le (not_le.mp (abs_sin_lt hp)) hc1
  have hchi : |arcsin (sin phi0 / c)| < π / 2 := by
    obtain ⟨l, u⟩ := abs_lt.mp hsin
    rw [abs_lt]
    exact ⟨neg_pi_div_two_lt_arcsin.mpr l, arcsin_lt_pi_div_two.mpr u⟩
  have htan : ∀ a : ℝ, |a| < π / 2 → 0 < tan (1 / 2 * a + π / 4) := fun a ha => by
    obtain ⟨l, u⟩ := abs_lt.mp ha
    exact tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hs := srat_pos he0 he1 phi0 (1 / 2 * c * e)
  have hrc : 0 < √(1 - e * e) / (1 - e * e * sin phi0 * sin phi0) := by
    refine div_pos (sqrt_pos.mpr (by linarith)) ?_
    have := sin_sq_le_one phi0
    nlinarith
  unfold gauss_ini
  num_goal
  simp only [show (1.0 : ℝ) = 1 by norm_num, show (0.0 : ℝ) = 0 by norm_num, show (0.5 : ℝ) = 1 / 2 by norm_num,
    show (1.0e-10 : ℝ) = 1e-10 by norm_num, fracPi4_real, ← hc, if_neg hc0.ne', if_neg hs.ne', pure_bind]
  refine ⟨_, _, _, rfl, rfl, hc1, ?_, rfl, rfl, rfl, hchi, hc, rfl, hrc, ?_⟩
  · dsimp only
    split
    · exact div_pos one_pos hs
    · exact div_pos (htan _ hchi) (mul_pos (rpow_pos_of_pos (htan _ hp) _) hs)
  · intro h
    exact if_neg h

/-- The latitude of origin goes to the latitude `χ` that `gauss_ini` returns, on the sphere of Gauss. -/
theorem gauss_ini_origin (e n phi0 : ℝ) (he0 : 0 ≤ e) (he1 : e < 1) (hp : |phi0| < π / 2)
    (hs : ¬ 1 / 2 * phi0 + π / 4 < 1e-10) (g : Gauss ℝ) (χ r : ℝ) (ok : gauss_ini e n phi0 = .ok (g, χ, r)) :
    Gauss.forward g 0 phi0 = (0, χ) := by
  obtain ⟨g', χ', r', h, ge, hc, hk, -, -, -, hchi, -, -, -, hkv⟩ := gauss_ini_values e n phi0 he0 he1 hp
  rw [ok] at h
  cases h
  have ht : 0 < tan (1 / 2 * phi0 + π / 4) := by
    obtain ⟨l, u⟩ := abs_lt.mp hp
    exact tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hsr := srat_pos he0 he1 phi0 g.ratexp
  have key : g.k * tan (1 / 2 * phi0 + π / 4) ^ g.c * srat (g.e * sin phi0) g.ratexp = tan (1 / 2 * χ + π / 4) := by
    rw [hkv hs, ge]
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (mul_ne_zero (rpow_pos_of_pos ht g.c).ne' hsr.ne')
  unfold Gauss.forward
  num_goal
  simp only [show (2.0 : ℝ) = 2 by norm_num, show (0.5 : ℝ) = 1 / 2 by norm_num, fracPi4_real, fracPi2_real, mul_zero]
  obtain ⟨l, u⟩ := abs_lt.mp hchi
  rw [key, arctan_tan (by linarith) (by linarith)]
  exact Prod.ext rfl (by dsimp only; ring)

/-- `+proj=sterea` on an ellipsoid, origin away from the poles: the step built holds the constants that the round trip
and the value at the origin assume. -/
theorem build_built (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (he0 : 0 ≤ frame.earth.e)
    (he1 : frame.earth.e < 1) (hp : |frame.phi0| < π / 2) (hk : 0 < frame.k0) :
    ∃ o : Sterea ℝ, ∃ χ : ℝ,
      build "sterea" params frame =
        .ok (some (Gen.engine.classic_step_batch frame (Sterea.toKernel o) default)) ∧
      0 < o.gauss.c ∧ 0 < o.gauss.k ∧ o.gauss.inv_c = 1 / o.gauss.c ∧ o.gauss.ratexp = 1 / 2 * o.gauss.c * o.gauss.e ∧
      0 ≤ o.gauss.e ∧ o.gauss.e < 1 ∧ 0 < o.r2 ∧ 0 < o.k0 ∧ |χ| < π / 2 ∧ o.sinc0 = sin χ ∧ o.cosc0 = cos χ ∧
      o.gauss.e = frame.earth.e ∧ o.k0 = frame.k0 ∧ χ = arcsin (sin frame.phi0 / o.gauss.c) := by
  obtain ⟨g, χ, r, h, ge, hc, hk', hi, hr, hchi, hχ, -, -, hr0, -⟩ :=
    gauss_ini_values frame.earth.e (Gen.ellipsoid.Ellipsoid.n' frame.earth) frame.phi0 he0 he1 hp
  refine ⟨⟨g, sin χ, cos χ, 2 * r, frame.k0⟩, χ, ?_, by dsimp only; linarith, hk', hi, hr, by rw [ge]; exact he0,
    by rw [ge]; exact he1, by dsimp only; linarith, hk, hχ, rfl, rfl, ge, rfl, hchi⟩
  · unfold build
    simp only [ne_eq, not_true_eq_false, ite_false, Gen.ellipsoid.Ellipsoid.e', pure_bind]
    rw [h]
    simp only [show (2.0 : ℝ) = 2 by norm_num]
    rfl

end ProjModel.Gen.projections.sterea

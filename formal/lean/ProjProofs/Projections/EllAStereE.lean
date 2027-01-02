import ProjProofs.LemmasB
import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.stere.s02

/-! # `stere` on the ellipsoid: what `build` stores -/

namespace ProjModel.Gen.projections.stere

open Real LemmasB

theorem sqrt_one_sub_pos {e s : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (hs : |s| ≤ 1) : 0 < √(1 - s * e * (s * e)) := by
  have a : |s * e| < 1 := by
    rw [abs_mul, abs_of_nonneg h0]; exact lt_of_le_of_lt (mul_le_of_le_one_left h0 hs) h1
  obtain ⟨l, u⟩ := abs_lt.mp a
  exact sqrt_pos.mpr (by nlinarith)

theorem ssfn_pos {e φ : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (hp : |φ| < π / 2) : 0 < ssfn φ (sin φ) e := by
  have a : |sin φ * e| < 1 := by
    rw [abs_mul, abs_of_nonneg h0]; exact lt_of_le_of_lt (mul_le_of_le_one_left h0 (abs_sin_le_one _)) h1
  obtain ⟨l, u⟩ := abs_lt.mp a
  obtain ⟨l', u'⟩ := abs_lt.mp hp
  unfold ssfn
  simp only [Id.run, bind, pure]
  num_goal
  norm_num only [fracPi2_real]
  exact mul_pos (tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith))
    (rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _)

/-- The polar constant of the ellipsoid, for a latitude of true scale in `[0, π/2]`, is positive. -/
theorem akm1_polar_pos {t k0 e : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) (hk : 0 < k0) (e0 : 0 ≤ e) (e1 : e < 1) :
    0 < if |t - π / 2| < 1e-10 then 2 * k0 / √((1 + e) ^ (1 + e) * (1 - e) ^ (1 - e))
      else cos t / Gen.projmath.tsfn t (sin t) e / √(1 - sin t * e * (sin t * e)) := by
  split
  · exact div_pos (by linarith)
      (sqrt_pos.mpr (mul_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos (by linarith) _)))
  · rename_i h
    have lt : t < π / 2 := lt_of_le_of_ne h1 fun c => h (by rw [c, sub_self, abs_zero]; norm_num)
    have hab : |t| < π / 2 := by rwa [abs_of_nonneg h0]
    refine div_pos (div_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], lt⟩) ?_)
      (sqrt_one_sub_pos e0 e1 (abs_sin_le_one _))
    rw [projmath.tsfn_eq hab]
    exact mul_pos (exp_pos _) (tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith [pi_pos]))

/-- `+proj=stere` on an ellipsoid of the Earth: all four modes hold the constants that the round trip assumes, `χ₀`
being the conformal latitude of the origin. An origin within `1e-10` of the equator must be on it. -/
theorem build_ellipsoid (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (ts : Option ℝ)
    (hr : Gen.engine.Params.radians params "lat_ts" = .ok ts) (hes : frame.earth.es ≠ 0) (e0 : 0 ≤ frame.earth.e)
    (e2 : frame.earth.e ^ 2 ≤ 1 / 51) (hp : |frame.phi0| ≤ π / 2) (hq : |frame.phi0| ≤ 1e-10 → frame.phi0 = 0)
    (hk : 0 < frame.k0) (ht : |ts.getD (π / 2)| ≤ π / 2) :
    ∃ o : Stere ℝ, ∃ χ₀ : ℝ,
      build "stere" params frame = .ok (some (Gen.engine.classic_step frame (Stere.toKernel o))) ∧
      o.ellips = true ∧ 0 ≤ o.e ∧ o.e ^ 2 ≤ 1 / 51 ∧ 0 < o.akm1 ∧ |χ₀| < π / 2 ∧
      ((o.mode = .Oblique ∨ o.mode = .Equator) → o.sin_x1 = sin χ₀ ∧ o.cos_x1 = cos χ₀) ∧
      (o.mode = .Equator → χ₀ = 0) ∧ o.e = frame.earth.e := by
  have e1 : frame.earth.e < 1 := by nlinarith
  have zero : |(0 : ℝ)| < π / 2 := by rw [abs_zero]; positivity
  unfold build origin_stere
  simp only [hr, bind, Except.bind, pure, Except.pure]
  num_goal
  simp only [Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.e', show (0.0 : ℝ) = 0 by norm_num, hes,
    not_false_eq_true, decide_true, ite_true, EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num,
    show (2.0 : ℝ) = 2 by norm_num, show (0.5 : ℝ) = 1 / 2 by norm_num, show (1.0 : ℝ) = 1 by norm_num,
    fracPi2_real, show ¬ ("stere" = "ups") by decide, ite_false]
  by_cases hpole : |(|frame.phi0|) - π / 2| < 1e-10
  · simp only [if_pos hpole]
    have hak := akm1_polar_pos (abs_nonneg _) ht hk e0 e1 (e := frame.earth.e)
    have none : ∀ m : Mode, m = .North ∨ m = .South → ¬ (m = .Oblique ∨ m = .Equator) := by
      rintro m (rfl | rfl) (h | h) <;> cases h
    by_cases hs : frame.phi0 < 0 <;>
      by_cases hts : |(|ts.getD (π / 2)|) - π / 2| < 1e-10
    all_goals
      first | simp only [if_pos hs] | simp only [if_neg hs]
      first | (simp only [if_pos hts]; rw [if_pos hts] at hak) | (simp only [if_neg hts]; rw [if_neg hts] at hak)
      refine ⟨_, 0, rfl, ?_⟩
      exact ⟨rfl, e0, e2, hak, zero, fun h => absurd h (none _ (by first | exact Or.inl rfl | exact Or.inr rfl)),
        fun _ => rfl, rfl⟩
  · simp only [if_neg hpole]
    have hlt : |frame.phi0| < π / 2 :=
      lt_of_le_of_ne hp fun e => hpole (by rw [e, sub_self, abs_zero]; norm_num)
    obtain ⟨l, u⟩ := abs_lt.mp hlt
    have hc : 0 < cos frame.phi0 := cos_pos_of_mem_Ioo ⟨l, u⟩
    have hak : 0 < 2 * frame.k0 * cos frame.phi0 / √(1 - sin frame.phi0 * frame.earth.e * (sin frame.phi0 * frame.earth.e)) :=
      div_pos (mul_pos (by linarith) hc) (sqrt_one_sub_pos e0 e1 (abs_sin_le_one _))
    have hx : |2 * arctan (ssfn frame.phi0 (sin frame.phi0) frame.earth.e) - π / 2| < π / 2 := by
      have a := arctan_pos.mpr (ssfn_pos e0 e1 hlt)
      have b := arctan_lt_pi_div_two (ssfn frame.phi0 (sin frame.phi0) frame.earth.e)
      rw [abs_lt]; constructor <;> linarith
    by_cases ho : |frame.phi0| > 1e-10
    · simp only [if_pos ho]
      refine ⟨_, 2 * arctan (ssfn frame.phi0 (sin frame.phi0) frame.earth.e) - π / 2, rfl, ?_⟩
      exact ⟨rfl, e0, e2, hak, hx, fun _ => ⟨rfl, rfl⟩, fun h => Mode.noConfusion h, rfl⟩
    · simp only [if_neg ho]
      have h0 := hq (not_lt.mp ho)
      have hz : 2 * arctan (ssfn frame.phi0 (sin frame.phi0) frame.earth.e) - π / 2 = 0 := by
        have : ssfn frame.phi0 (sin frame.phi0) frame.earth.e = 1 := by
          unfold ssfn
          simp only [Id.run, bind, pure]
          num_goal
          simp only [h0, sin_zero, zero_mul, add_zero, sub_zero, show (1.0 : ℝ) = 1 by norm_num,
            show (0.5 : ℝ) = 1 / 2 by norm_num, fracPi2_real, div_one, one_rpow, mul_one]
          rw [show 1 / 2 * (π / 2) = π / 4 by ring, tan_pi_div_four]
        rw [this, arctan_one]; ring
      refine ⟨_, 2 * arctan (ssfn frame.phi0 (sin frame.phi0) frame.earth.e) - π / 2, rfl, ?_⟩
      exact ⟨rfl, e0, e2, hak, hx, fun _ => ⟨rfl, rfl⟩, fun _ => hz, rfl⟩

/-- `+proj=ups` on an ellipsoid: the polar step, `lam0 = 0`, false easting and northing of 2000 km, and a positive
scale constant; South exactly with `+south`. -/
theorem build_ups (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (south : Bool)
    (hr : Gen.engine.Params.switch (α := ℝ) params "south" = .ok south) (hes : frame.earth.es ≠ 0)
    (e0 : 0 ≤ frame.earth.e) (e1 : frame.earth.e < 1) :
    ∃ o : Stere ℝ, build "ups" params frame = .ok (some (Gen.engine.classic_step
        { frame with lam0 := 0, x0 := 2000000, y0 := 2000000 } (Stere.toKernel o))) ∧
      o.ellips = true ∧ o.mode = (if south then .South else .North) ∧
      o.akm1 = 2 * 0.994 / √((1 + o.e) ^ (1 + o.e) * (1 - o.e) ^ (1 - o.e)) ∧ 0 < o.akm1 ∧ o.e = frame.earth.e := by
  have hk : (0 : ℝ) < 0.994 := by norm_num
  have pos : 0 < 2 * 0.994 / √((1 + frame.earth.e) ^ (1 + frame.earth.e) * (1 - frame.earth.e) ^ (1 - frame.earth.e)) :=
    div_pos (by linarith) (sqrt_pos.mpr (mul_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos (by linarith) _)))
  have hz : ¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' frame.earth) (0.0 : ℝ) := by
    rw [num_eq, show (0.0 : ℝ) = 0 by norm_num]; exact hes
  have ha : |(-(π / 2) : ℝ)| = π / 2 := by rw [abs_neg, abs_of_pos (by positivity)]
  have hb : |(π / 2 : ℝ)| = π / 2 := abs_of_pos (by positivity)
  have hn : -(π / 2) < (0 : ℝ) := by linarith [pi_pos]
  have hm : ¬ π / 2 < (0 : ℝ) := by linarith [pi_pos]
  unfold build origin_ups
  simp only [if_neg hz, hr, bind, Except.bind, pure, Except.pure]
  cases south <;>
  · num_goal
    simp only [Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.e', show (0.0 : ℝ) = 0 by norm_num, hes,
      not_false_eq_true, decide_true, ite_true, EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num,
      show (2.0 : ℝ) = 2 by norm_num, show (1.0 : ℝ) = 1 by norm_num, fracPi2_real, Bool.false_eq_true, ite_false,
      ha, hb, sub_self, abs_zero, show (0 : ℝ) < 1e-10 by norm_num, if_pos hn, if_neg hm,
      show (2000000.0 : ℝ) = 2000000 by norm_num]
    exact ⟨_, rfl, rfl, rfl, rfl, pos, rfl⟩

end ProjModel.Gen.projections.stere

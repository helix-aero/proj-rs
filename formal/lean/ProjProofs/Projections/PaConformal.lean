import ProjProofs.Reals
import ProjModel.Gen.projections.stere.s01
import ProjModel.Gen.projections.sterea.s01

/-!
# The conformal functions of `stere` and `sterea`
-/

namespace ProjModel.PaConf

open Real

section ops
variable (a b : ℝ)
theorem nadd : @HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Num.toAdd) a b = a + b := rfl
theorem nsub : @HSub.hSub ℝ ℝ ℝ (@instHSub ℝ Num.toSub) a b = a - b := rfl
theorem nmul : @HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Num.toMul) a b = a * b := rfl
theorem ndiv : @HDiv.hDiv ℝ ℝ ℝ (@instHDiv ℝ Num.toDiv) a b = a / b := rfl
theorem nneg : @Neg.neg ℝ Num.toNeg a = -a := rfl
theorem nlt : @LT.lt ℝ Num.toLT a b = (a < b) := rfl
theorem nle : @LE.le ℝ Num.toLE a b = (a ≤ b) := rfl
theorem ngt : @GT.gt ℝ Num.toLT a b = (b < a) := rfl
theorem nge : @GE.ge ℝ Num.toLE a b = (b ≤ a) := rfl
theorem lit0 : (0.0 : ℝ) = 0 := by norm_num
theorem lit1 : (1.0 : ℝ) = 1 := by norm_num
theorem lit2 : (2.0 : ℝ) = 2 := by norm_num
theorem lit05 : (0.5 : ℝ) = 1 / 2 := by norm_num
end ops

theorem fracPi4_real : (Rs.fracPi4 : ℝ) = π / 4 := by
  show π / (4.0 : ℝ) = π / 4
  norm_num

/-- Reads the generated term over `ℝ`. -/
macro "pa_conf" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub,
    nmul, ndiv, nneg, nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit05, num_eq, num_ofInt, num_pi, num_sqrt,
    num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_hypot, num_abs, num_powf, num_powi, num_copysign, fracPi2_real,
    fracPi4_real, not_true_eq_false, not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and,
    and_true, ite_false, ite_true] $[$loc]?)


/-- `tan(π/4 + φ/2)` is the exponential of the isometric latitude of the sphere. -/
theorem tan_half {p : ℝ} (h : |p| < π / 2) : tan (1 / 2 * (π / 2 + p)) = exp (arsinh (tan p)) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hc : 0 < cos p := cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have hd : 0 < cos (1 / 2 * (π / 2 + p)) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : sin p = 2 * sin (1 / 2 * (π / 2 + p)) ^ 2 - 1 := by
    rw [sin_sq_eq_half_sub, show 2 * (1 / 2 * (π / 2 + p)) = p + π / 2 by ring, cos_add_pi_div_two]
    ring
  have hk : cos p = 2 * sin (1 / 2 * (π / 2 + p)) * cos (1 / 2 * (π / 2 + p)) := by
    rw [← sin_two_mul, show 2 * (1 / 2 * (π / 2 + p)) = p + π / 2 by ring, sin_add_pi_div_two]
  rw [exp_arsinh, show 1 + tan p ^ 2 = (1 / cos p) ^ 2 by
    rw [tan_eq_sin_div_cos]; field_simp; linarith [sin_sq_add_cos_sq p], sqrt_sq (by positivity), tan_eq_sin_div_cos,
    tan_eq_sin_div_cos, ← add_div, div_eq_div_iff hd.ne' hc.ne']
  linear_combination sin (1 / 2 * (π / 2 + p)) * hk - cos (1 / 2 * (π / 2 + p)) * hs

/-- `((1 - x) / (1 + x))^r` as an exponential. -/
theorem ratio_exp {x : ℝ} (h : |x| < 1) (r : ℝ) : ((1 - x) / (1 + x)) ^ r = exp (-(2 * r * artanh x)) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hp : 0 < (1 - x) / (1 + x) := div_pos (by linarith) (by linarith)
  rw [rpow_def_of_pos hp, artanh_eq_half_log ⟨h1.le, h2.le⟩, ← inv_div (1 + x), log_inv]
  congr 1
  ring

theorem small {e s : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (hs : |s| ≤ 1) : |s * e| < 1 := by
  rw [abs_mul, abs_of_nonneg h0]
  nlinarith [abs_nonneg s]

theorem artanh_opp (x : ℝ) : artanh (-x) = -artanh x := by
  have h : ∀ y : ℝ, |y| < 1 → artanh (-y) = -artanh y := fun y hy => by
    obtain ⟨h1, h2⟩ := abs_lt.mp hy
    rw [artanh_eq_half_log ⟨h1.le, h2.le⟩, artanh_eq_half_log ⟨by linarith, by linarith⟩, sub_neg_eq_add,
      ← sub_eq_add_neg, ← inv_div (1 + y), log_inv, mul_neg]
  by_cases hx : |x| < 1
  · exact h x hx
  · have h0 : ∀ y : ℝ, ¬ |y| < 1 → artanh y = 0 := fun y hy => by
      rw [artanh_eq_zero_iff]
      rcases le_abs.mp (not_lt.mp hy) with h | h
      · exact .inr (.inr h)
      · exact .inl (by linarith)
    rw [h0 x hx, h0 (-x) (by rwa [abs_neg]), neg_zero]

end ProjModel.PaConf

namespace ProjModel.Gen.projections.stere

open Real PaConf

/-- `ssfn` is the exponential of the isometric latitude `ψ = arsinh(tan φ) - e artanh(e sin φ)` of the ellipsoid. -/
theorem ssfn_pa {phi e : ℝ} (h : |phi| < π / 2) (h0 : 0 ≤ e) (h1 : e < 1) :
    ssfn phi (sin phi) e = exp (arsinh (tan phi) - e * artanh (e * sin phi)) := by
  unfold ssfn
  pa_conf
  simp only [Id.run]
  rw [tan_half h, ratio_exp (small h0 h1 (abs_sin_le_one phi)), sub_eq_add_neg, exp_add, mul_comm (sin phi) e]
  congr 2
  ring

/-- `ssfn` of the opposite latitude is the inverse. -/
theorem ssfn_pa_neg {phi e : ℝ} (h : |phi| < π / 2) (h0 : 0 ≤ e) (h1 : e < 1) :
    ssfn (-phi) (sin (-phi)) e * ssfn phi (sin phi) e = 1 := by
  rw [ssfn_pa h h0 h1, ssfn_pa (by rwa [abs_neg]) h0 h1, ← exp_add, tan_neg, arsinh_neg, sin_neg, mul_neg e, artanh_opp]
  rw [show -arsinh (tan phi) - e * -artanh (e * sin phi) + (arsinh (tan phi) - e * artanh (e * sin phi)) = 0 by ring,
    exp_zero]

/-- The centre of a polar ellipsoidal map comes back as the pole, exactly. -/
theorem Stere.pa_centre_is_pole (s : Stere ℝ) :
    (s.mode = .North → Stere.inverse_ellipsoid s 0 0 = .ok (0, π / 2)) ∧
      (s.mode = .South → Stere.inverse_ellipsoid s 0 0 = .ok (0, -(π / 2))) := by
  constructor
  all_goals
    intro hm
    unfold Stere.inverse_ellipsoid
    pa_conf
    obtain ⟨t, ht⟩ : ∃ t, (Rs.rangeI 0 8).toList = 0 :: t := ⟨[1, 2, 3, 4, 5, 6, 7], by simp [Rs.rangeI, Array.toList_range, List.range_succ]⟩
    have hc : (0 : ℝ) < CONV := by unfold CONV; norm_num
    simp [hm, ← Array.forIn_toList, ht, List.forIn_cons, hc, pure, Except.pure, bind, Except.bind]

end ProjModel.Gen.projections.stere

namespace ProjModel.Gen.projections.sterea

open Real PaConf

/-- `srat` is positive, and the opposite latitude gives the inverse. -/
theorem srat_pa {x : ℝ} (h : |x| < 1) (r : ℝ) :
    srat x r = exp (-(2 * r * artanh x)) ∧ srat (-x) r * srat x r = 1 := by
  have key : ∀ y : ℝ, |y| < 1 → srat y r = exp (-(2 * r * artanh y)) := fun y hy => by
    unfold srat
    pa_conf
    exact ratio_exp hy r
  refine ⟨key x h, ?_⟩
  rw [key x h, key (-x) (by rwa [abs_neg]), ← exp_add, artanh_opp,
    show -(2 * r * -artanh x) + -(2 * r * artanh x) = 0 by ring, exp_zero]

/-- The inverse of the sphere of Gauss: the longitude is divided by `c`, and the latitude is the inverse series at the
conformal latitude `chi` that solves `k tan(π/4 + chi/2)^c = tan(π/4 + phi/2)`. -/
theorem Gauss.pa_inverse (g : Gauss ℝ) (hc : 0 < g.c) (hk : 0 < g.k) (hi : g.inv_c = 1 / g.c) (lam phi : ℝ)
    (hp : |phi| < π / 2) :
    ∃ chi, |chi| < π / 2 ∧ g.k * tan (1 / 2 * chi + π / 4) ^ g.c = tan (1 / 2 * phi + π / 4) ∧
      Gauss.inverse g lam phi = .ok (lam / g.c, projmath.auxlat_convert chi g.cgb) := by
  obtain ⟨p1, p2⟩ := abs_lt.mp hp
  have hT : 0 < tan (1 / 2 * phi + π / 4) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hq : 0 < tan (1 / 2 * phi + π / 4) / g.k := div_pos hT hk
  have hr : 0 < (tan (1 / 2 * phi + π / 4) / g.k) ^ g.inv_c := rpow_pos_of_pos hq _
  refine ⟨2 * arctan ((tan (1 / 2 * phi + π / 4) / g.k) ^ g.inv_c) - π / 2, ?_, ?_, ?_⟩
  · have a := arctan_pos.mpr hr
    have b := arctan_lt_pi_div_two ((tan (1 / 2 * phi + π / 4) / g.k) ^ g.inv_c)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rw [show 1 / 2 * (2 * arctan ((tan (1 / 2 * phi + π / 4) / g.k) ^ g.inv_c) - π / 2) + π / 4 =
      arctan ((tan (1 / 2 * phi + π / 4) / g.k) ^ g.inv_c) by ring, tan_arctan, ← rpow_mul hq.le, hi,
      one_div_mul_cancel hc.ne', rpow_one, mul_div_cancel₀ _ hk.ne']
  · unfold Gauss.inverse
    pa_conf
    exact ite_eq_right (not_not.mpr rfl)

end ProjModel.Gen.projections.sterea

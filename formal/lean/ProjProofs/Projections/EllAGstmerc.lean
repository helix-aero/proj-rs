import ProjProofs.LemmasB
import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.ellip.s02

/-! # `gstmerc` (Gauss-Schreiber transverse Mercator): the round trip -/

namespace ProjModel.Gen.projections.ellip

open Real LemmasB

/-- The call of `tsfn` on the sphere at `-asin s`: `tan(π/4 + asin s / 2)`. -/
theorem tsfn_neg_asin {s : ℝ} (hs : |s| < 1) :
    Gen.projmath.tsfn (-(arcsin s)) (-s) 0 = (1 + s) / √(1 - s ^ 2) := by
  obtain ⟨l, u⟩ := abs_lt.mp hs
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  have hr := sqrt_pos.mpr h1
  have h2 := sq_sqrt h1.le
  unfold Gen.projmath.tsfn
  num_goal
  simp only [zero_mul, exp_zero, one_mul, cos_neg, cos_arcsin, show (1.0 : ℝ) = 1 by norm_num,
    show (0.0 : ℝ) = 0 by norm_num, sub_neg_eq_add]
  split
  · have : (1 : ℝ) - s ≠ 0 := by linarith
    rw [← sub_eq_add_neg, div_eq_div_iff this hr.ne']
    linear_combination h2
  · rfl

/-- The hyperbolic functions of the logarithm of it. -/
theorem sinh_cosh_log {s : ℝ} (hs : |s| < 1) :
    sinh (log ((1 + s) / √(1 - s ^ 2))) = s / √(1 - s ^ 2) ∧
      cosh (log ((1 + s) / √(1 - s ^ 2))) = 1 / √(1 - s ^ 2) := by
  obtain ⟨l, u⟩ := abs_lt.mp hs
  have h1 : 0 < 1 - s ^ 2 := by nlinarith
  have hr := sqrt_pos.mpr h1
  have h2 := sq_sqrt h1.le
  have hp : 0 < (1 + s) / √(1 - s ^ 2) := div_pos (by linarith) hr
  have hs1 : (1 : ℝ) + s ≠ 0 := by linarith
  have hi : ((1 + s) / √(1 - s ^ 2))⁻¹ = (1 - s) / √(1 - s ^ 2) := by
    rw [inv_div, div_eq_div_iff hs1 hr.ne']
    linear_combination h2
  rw [sinh_eq, cosh_eq, exp_neg, exp_log hp, hi]
  constructor <;> field_simp <;> ring

/-- `Gstmerc`: the inverse gives the longitude back exactly, and as latitude the answer of `phi2` for the `tsfn` of the
latitude asked (negated twice, as the code does). `|n1 λ| < π/2`. -/
theorem Gstmerc.back (self : Gstmerc ℝ) (h1 : self.n1 ≠ 0) (h2 : self.n2 ≠ 0) (lam phi phi' x y : ℝ)
    (hl : |self.n1 * lam| < π / 2) (ok : Gstmerc.forward self lam phi = .ok (x, y))
    (h : Gen.projmath.phi2 (Gen.projmath.tsfn (-phi) (-(sin phi)) self.e) self.e = .ok phi')
    (ht : 0 < Gen.projmath.tsfn (-phi) (-(sin phi)) self.e) :
    Gstmerc.inverse self x y = .ok (lam, -phi') := by
  unfold Gstmerc.forward at ok
  num_at ok
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨hx, hy⟩ := ok
  set l := self.n1 * lam with hld
  set ls := self.c + self.n1 * log (Gen.projmath.tsfn (-phi) (-(sin phi)) self.e) with hls
  obtain ⟨a, b⟩ := abs_lt.mp hl
  have hcl : 0 < cos l := cos_pos_of_mem_Ioo ⟨a, b⟩
  have hch : 0 < cosh ls := cosh_pos ls
  have hsl : |sin l| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith [sin_sq_add_cos_sq l]
  set s := sin l / cosh ls with hsd
  have hs : |s| < 1 := by
    rw [hsd, abs_div, abs_of_pos hch, div_lt_one hch]
    exact lt_of_lt_of_le hsl (one_le_cosh ls)
  set D := √(sinh ls ^ 2 + cos l ^ 2) with hDd
  have hD0 : 0 < sinh ls ^ 2 + cos l ^ 2 := by positivity
  have hD : 0 < D := sqrt_pos.mpr hD0
  have hD2 : D ^ 2 = sinh ls ^ 2 + cos l ^ 2 := sq_sqrt hD0.le
  have hr : √(1 - s ^ 2) = D / cosh ls := by
    rw [show 1 - s ^ 2 = (D / cosh ls) ^ 2 by
      rw [hsd, div_pow, div_pow, hD2]; field_simp
      linear_combination cosh_sq ls - sin_sq_add_cos_sq l]
    exact sqrt_sq (by positivity)
  have hxn : x / self.n2 = log ((1 + s) / √(1 - s ^ 2)) := by
    rw [← hx, tsfn_neg_asin hs]; field_simp
  have hyn : (y - self.ys) / self.n2 = arctan (sinh ls / cos l) := by
    rw [← hy]; field_simp; ring
  have hsinh : sinh (x / self.n2) = sin l / D := by
    rw [hxn, (sinh_cosh_log hs).1, hr, hsd]; field_simp
  have hcosh : cosh (x / self.n2) = cosh ls / D := by
    rw [hxn, (sinh_cosh_log hs).2, hr]; field_simp
  have hq : √(1 + (sinh ls / cos l) ^ 2) = D / cos l := by
    rw [show 1 + (sinh ls / cos l) ^ 2 = (D / cos l) ^ 2 by
      rw [div_pow, div_pow, hD2]; field_simp; ring]
    exact sqrt_sq (by positivity)
  have hcy : cos ((y - self.ys) / self.n2) = cos l / D := by
    rw [hyn, cos_arctan, hq, one_div_div]
  have hsy : sin ((y - self.ys) / self.n2) = sinh ls / D := by
    rw [hyn, sin_arctan, hq]; field_simp
  have hL : arctan (sinh (x / self.n2) / cos ((y - self.ys) / self.n2)) = l := by
    rw [hsinh, hcy, show sin l / D / (cos l / D) = tan l by rw [tan_eq_sin_div_cos]; field_simp]
    exact arctan_tan a b
  have hC : sin ((y - self.ys) / self.n2) / cosh (x / self.n2) = tanh ls := by
    rw [hsy, hcosh, tanh_eq_sinh_div_cosh]; field_simp
  have ht1 : |tanh ls| < 1 := abs_tanh_lt_one ls
  have hlc : log (Gen.projmath.tsfn (-(arcsin (tanh ls))) (-(tanh ls)) 0) = ls := by
    rw [tsfn_neg_asin ht1]
    have hr' : √(1 - tanh ls ^ 2) = 1 / cosh ls := by
      rw [show 1 - tanh ls ^ 2 = (1 / cosh ls) ^ 2 by
        rw [tanh_eq_sinh_div_cosh, div_pow, div_pow]; field_simp
        linear_combination cosh_sq ls]
      exact sqrt_sq (by positivity)
    rw [hr', show (1 + tanh ls) / (1 / cosh ls) = exp ls by
      rw [tanh_eq_sinh_div_cosh, ← cosh_add_sinh]; field_simp]
    exact log_exp ls
  have he : exp ((ls - self.c) / self.n1) = Gen.projmath.tsfn (-phi) (-(sin phi)) self.e := by
    rw [hls, add_sub_cancel_left, mul_div_cancel_left₀ _ h1, exp_log ht]
  unfold Gstmerc.inverse
  num_goal
  simp only [show (0.0 : ℝ) = 0 by norm_num, hL, hC, hlc, he, h, Except.mapError, bind, Except.bind, pure, Except.pure]
  rw [hld, mul_div_cancel_left₀ _ h1]

/-- On the sphere the round trip is exact. -/
theorem Gstmerc.round_trip_sphere (self : Gstmerc ℝ) (he : self.e = 0) (h1 : self.n1 ≠ 0) (h2 : self.n2 ≠ 0)
    (lam phi x y : ℝ) (hl : |self.n1 * lam| < π / 2) (hp : |phi| < π / 2) (hb : |tan phi| < 2 ^ 27)
    (ok : Gstmerc.forward self lam phi = .ok (x, y)) : Gstmerc.inverse self x y = .ok (lam, phi) := by
  have hn : |(-phi)| < π / 2 := by rwa [abs_neg]
  have e : -(sin phi) = sin (-phi) := (sin_neg phi).symm
  have h := Gen.projmath.phi2_sphere hn (by rwa [tan_neg, abs_neg])
  have ht : 0 < Gen.projmath.tsfn (-phi) (sin (-phi)) 0 := by
    obtain ⟨a, b⟩ := abs_lt.mp hn
    rw [Gen.projmath.tsfn_eq hn]
    exact mul_pos (exp_pos _) (tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith))
  rw [← e] at h ht
  have := Gstmerc.back self h1 h2 lam phi (-phi) x y hl ok (by rw [he]; exact h) (by rw [he]; exact ht)
  rwa [neg_neg] at this

/-- `+proj=gstmerc`, origin away from the poles: the constants are those the round trip assumes (`n1 ≠ 0`, `n2 ≠ 0`),
and the origin goes to `(0, 0)`. -/
theorem build_gstmerc (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (es0 : 0 ≤ frame.earth.es)
    (es1 : frame.earth.es < 1) (hk : frame.k0 ≠ 0) (hp : |frame.phi0| < π / 2) :
    ∃ o : Gstmerc ℝ,
      build "gstmerc" params frame = .ok (some (Gen.engine.classic_step frame (Gstmerc.toKernel o))) ∧
      1 ≤ o.n1 ∧ o.n2 ≠ 0 ∧ o.e = frame.earth.e ∧ Gstmerc.forward o 0 frame.phi0 = .ok (0, 0) := by
  set n1 := √(1 + frame.earth.es * cos frame.phi0 ^ (4 : ℤ) / (1 - frame.earth.es)) with hn1
  have h1 : 1 ≤ n1 := by
    rw [hn1]
    refine le_sqrt_of_sq_le ?_
    have : 0 ≤ frame.earth.es * cos frame.phi0 ^ (4 : ℤ) / (1 - frame.earth.es) :=
      div_nonneg (mul_nonneg es0 (Even.zpow_nonneg (by decide) _)) (by linarith)
    linarith
  have h10 : 0 < n1 := by linarith
  have hs : |sin frame.phi0 / n1| < 1 := by
    rw [abs_div, abs_of_pos h10, div_lt_one h10]
    exact lt_of_lt_of_le (not_le.mp (abs_sin_lt hp)) h1
  set n2 := frame.k0 * √(1 - frame.earth.es) / (1 - frame.earth.es * sin frame.phi0 ^ (2 : ℤ)) with hn2
  have h2 : n2 ≠ 0 := by
    have : 0 < 1 - frame.earth.es * sin frame.phi0 ^ (2 : ℤ) := by
      have a := sin_sq_le_one frame.phi0
      rw [zpow_two, ← sq]; nlinarith [sq_nonneg (sin frame.phi0)]
    exact div_ne_zero (mul_ne_zero hk (sqrt_pos.mpr (by linarith)).ne') this.ne'
  set phic := arcsin (sin frame.phi0 / n1) with hphic
  set c := log (Gen.projmath.tsfn (-phic) (-(sin frame.phi0) / n1) 0) -
    n1 * log (Gen.projmath.tsfn (-frame.phi0) (-(sin frame.phi0)) frame.earth.e) with hc
  refine ⟨⟨c, n1, n2, -n2 * phic, frame.earth.e⟩, ?_, h1, h2, rfl, ?_⟩
  · unfold build
    simp only [Gen.ellipsoid.Ellipsoid.e', Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.one_es]
    num_goal
    simp only [show (1.0 : ℝ) = 1 by norm_num, show (0.0 : ℝ) = 0 by norm_num, ← hn1, ← hphic, ← hc, ← hn2]
  · have hT : log (Gen.projmath.tsfn (-phic) (-(sin frame.phi0) / n1) 0) =
        log ((1 + sin frame.phi0 / n1) / √(1 - (sin frame.phi0 / n1) ^ 2)) := by
      rw [neg_div, hphic, tsfn_neg_asin hs]
    have hls : c + n1 * log (Gen.projmath.tsfn (-frame.phi0) (-(sin frame.phi0)) frame.earth.e) =
        log ((1 + sin frame.phi0 / n1) / √(1 - (sin frame.phi0 / n1) ^ 2)) := by
      rw [hc, sub_add_cancel, hT]
    unfold Gstmerc.forward
    num_goal
    simp only [mul_zero, sin_zero, zero_div, arcsin_zero, neg_zero, cos_zero, div_one, hls]
    have z : Gen.projmath.tsfn (0 : ℝ) 0 0 = 1 := by
      have := tsfn_neg_asin (s := 0) (by norm_num)
      simpa using this
    have hat : arctan (sinh (log ((1 + sin frame.phi0 / n1) / √(1 - (sin frame.phi0 / n1) ^ 2)))) = phic := by
      rw [(sinh_cosh_log hs).1, hphic, arcsin_eq_arctan (abs_lt.mp hs)]
    simp only [show (0.0 : ℝ) = 0 by norm_num, z, log_one, mul_zero, hat]
    rw [neg_mul, neg_add_cancel]

end ProjModel.Gen.projections.ellip

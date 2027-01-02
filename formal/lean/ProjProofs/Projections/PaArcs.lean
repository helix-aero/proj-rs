import ProjProofs.Reals
import ProjModel.Gen.projections.calcofi.s00
import ProjModel.Gen.projections.col_urban.s00
import ProjModel.Gen.projections.krovak.s00
import ProjModel.Gen.projections.aeqd.s01
import ProjModel.Gen.projections.chamb.s01
import ProjModel.Gen.projections.ellip.s01
import ProjModel.Gen.projections.guyou.s01
import ProjModel.Gen.projections.misc.s01
import ProjModel.Gen.projections.oea.s01
import ProjModel.Gen.projections.omerc.s01
import ProjModel.Gen.projections.simple.s01
import ProjModel.Gen.projections.simple.s02
import ProjModel.Gen.projections.sphere3.s01
import ProjModel.Gen.projections.sphere3.s02
import ProjModel.Gen.projections.tpeqd.s01

/-!
# The bounded arcs and the small helpers of the projections

Each projection has its own `asin` and `acos` that forgive a rounding of 1e-14 past 1: here is what each one answers, and
exactly when it refuses.
-/

namespace ProjModel.PaArcs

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
macro "pa_arc" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub,
    nmul, ndiv, nneg, nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit05, num_eq, num_ofInt, num_pi, num_sqrt,
    num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_hypot, num_abs, num_powf, num_powi, num_copysign, fracPi2_real,
    fracPi4_real, not_true_eq_false, not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and,
    and_true, ite_false, ite_true] $[$loc]?)


theorem one_le_tol : (1 : ℝ) ≤ Gen.projmath.ONE_TOL := by unfold Gen.projmath.ONE_TOL; norm_num

/-- What the tolerant arc sine answers for any error type. -/
theorem aasin_map {ε : Type} (e : ε) (v : ℝ) : (Gen.projmath.aasin v).mapError (fun _ => e) =
    if Gen.projmath.ONE_TOL < |v| then .error e else .ok (arcsin v) := by
  have ht := one_le_tol
  unfold Gen.projmath.aasin
  pa_arc
  by_cases h : Gen.projmath.ONE_TOL < |v|
  · simp only [h, ht.trans h.le, ite_true, Except.mapError]
  by_cases h1 : 1 ≤ |v|
  · simp only [h, h1, ite_true, ite_false, Except.mapError, Except.ok.injEq]
    split
    · next h0 => rw [abs_of_neg h0] at h1; rw [arcsin_of_le_neg_one (by linarith)]
    · next h0 => rw [abs_of_nonneg (not_lt.mp h0)] at h1; rw [arcsin_of_one_le h1]
  · simp only [h, h1, ite_false, Except.mapError]

/-- What the tolerant arc cosine answers for any error type. -/
theorem aacos_map {ε : Type} (e : ε) (v : ℝ) : (Gen.projmath.aacos v).mapError (fun _ => e) =
    if Gen.projmath.ONE_TOL < |v| then .error e else .ok (arccos v) := by
  have ht := one_le_tol
  unfold Gen.projmath.aacos
  pa_arc
  by_cases h : Gen.projmath.ONE_TOL < |v|
  · simp only [h, ht.trans h.le, ite_true, Except.mapError]
  by_cases h1 : 1 ≤ |v|
  · simp only [h, h1, ite_true, ite_false, Except.mapError, Except.ok.injEq]
    split
    · next h0 => rw [abs_of_neg h0] at h1; rw [arccos_of_le_neg_one (by linarith)]
    · next h0 => rw [abs_of_nonneg (not_lt.mp h0)] at h1; rw [arccos_of_one_le h1]
  · simp only [h, h1, ite_false, Except.mapError]

theorem isometric {p : ℝ} (h : |p| < π / 2) : tan (π / 4 + 1 / 2 * p) = exp (arsinh (tan p)) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hc : 0 < cos p := cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have hd : 0 < cos (π / 4 + 1 / 2 * p) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : sin p = 2 * sin (π / 4 + 1 / 2 * p) ^ 2 - 1 := by
    rw [sin_sq_eq_half_sub, show 2 * (π / 4 + 1 / 2 * p) = p + π / 2 by ring, cos_add_pi_div_two]
    ring
  have hk : cos p = 2 * sin (π / 4 + 1 / 2 * p) * cos (π / 4 + 1 / 2 * p) := by
    rw [← sin_two_mul, show 2 * (π / 4 + 1 / 2 * p) = p + π / 2 by ring, sin_add_pi_div_two]
  rw [exp_arsinh, show 1 + tan p ^ 2 = (1 / cos p) ^ 2 by
    rw [tan_eq_sin_div_cos]; field_simp; linarith [sin_sq_add_cos_sq p], sqrt_sq (by positivity), tan_eq_sin_div_cos,
    tan_eq_sin_div_cos, ← add_div, div_eq_div_iff hd.ne' hc.ne']
  linear_combination sin (π / 4 + 1 / 2 * p) * hk - cos (π / 4 + 1 / 2 * p) * hs

end ProjModel.PaArcs

namespace ProjModel.Gen.projections

open Real PaArcs

theorem ellip.asin_or_pa (v : ℝ) :
    ellip.asin_or v = if projmath.ONE_TOL < |v| then .error .OutsideDomain else .ok (arcsin v) := aasin_map _ v

theorem guyou.asin_proj_pa (v : ℝ) :
    guyou.asin_proj v = if projmath.ONE_TOL < |v| then .error .OutsideDomain else .ok (arcsin v) := aasin_map _ v

theorem oea.asin_or_pa (v : ℝ) :
    oea.asin_or v = if projmath.ONE_TOL < |v| then .error .OutsideDomain else .ok (arcsin v) := aasin_map _ v

theorem tpeqd.asin_or_pa (v : ℝ) :
    tpeqd.asin_or v = if projmath.ONE_TOL < |v| then .error .OutsideDomain else .ok (arcsin v) := aasin_map _ v

theorem simple.asin_proj_pa (v : ℝ) :
    simple.asin_proj v = if projmath.ONE_TOL < |v| then .error .OutsideDomain else .ok (arcsin v) := aasin_map _ v

theorem misc.asin_or_pa (v : ℝ) :
    misc.asin_or v = if projmath.ONE_TOL < |v| then .error .OutsideDomain else .ok (arcsin v) := aasin_map _ v

theorem aeqd.asin_or_pa (v : ℝ) :
    aeqd.asin_or v = if projmath.ONE_TOL < |v| then .error .OutsideDomain else .ok (arcsin v) := aasin_map _ v

theorem guyou.acos_proj_pa (v : ℝ) :
    guyou.acos_proj v = if projmath.ONE_TOL < |v| then .error .OutsideDomain else .ok (arccos v) := aacos_map _ v

theorem oea.acos_or_pa (v : ℝ) :
    oea.acos_or v = if projmath.ONE_TOL < |v| then .error .OutsideDomain else .ok (arccos v) := aacos_map _ v

theorem tpeqd.acos_or_pa (v : ℝ) :
    tpeqd.acos_or v = if projmath.ONE_TOL < |v| then .error .OutsideDomain else .ok (arccos v) := aacos_map _ v

theorem omerc.asin_arg_pa (v : ℝ) (name : String) :
    omerc.asin_arg v name = if projmath.ONE_TOL < |v| then .error (.IllegalValue name) else .ok (arcsin v) :=
  aasin_map _ v

/-- `asin_side` of Krovak, given the sine and the cosine of one angle, is that angle in `(-π, π]`. -/
theorem krovak.asin_side_pa (t : ℝ) (h1 : -π < t) (h2 : t ≤ π) : krovak.asin_side (sin t) (cos t) = t := by
  have hs := neg_one_le_sin t
  have hs' := sin_le_one t
  unfold krovak.asin_side Rs.clampF
  pa_arc
  rw [ite_eq_right (not_lt.mpr hs), ite_eq_right (not_lt.mpr hs')]
  by_cases hc : cos t < 0
  · rw [ite_eq_left hc]
    rcases lt_or_ge t 0 with h | h
    · have ht : t < -(π / 2) := by
        by_contra hn
        exact absurd (cos_nonneg_of_neg_pi_div_two_le_of_le (not_lt.mp hn) (by linarith [pi_pos])) (not_le.mpr hc)
      have ha : arcsin (sin t) = -π - t := by
        rw [show sin t = sin (-π - t) by rw [show -π - t = -(t + π) by ring, sin_neg, sin_add_pi, neg_neg]]
        exact arcsin_sin (by linarith) (by linarith [pi_pos])
      rw [ha, ite_eq_left (by linarith), abs_of_pos pi_pos]
      ring
    · have ht : π / 2 < t := by
        by_contra hn
        exact absurd (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) (not_lt.mp hn)) (not_le.mpr hc)
      have ha : arcsin (sin t) = π - t := by
        rw [← sin_pi_sub]
        exact arcsin_sin (by linarith) (by linarith)
      rw [ha, ite_eq_right (by linarith), abs_of_pos pi_pos]
      ring
  · rw [ite_eq_right hc]
    refine arcsin_sin ?_ ?_ <;> by_contra hn
    · refine hc ?_
      rw [← cos_neg]
      exact cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [pi_pos])
    · exact hc (cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [pi_pos]))

/-- The spherical ordinate of Mercator is the isometric latitude. -/
theorem calcofi.mercator_pa (phi e : ℝ) (h : |phi| < π / 2) : calcofi.mercator phi e true = arsinh (tan phi) := by
  unfold calcofi.mercator
  pa_arc
  rw [isometric h]
  exact log_exp _

/-- The two radii of curvature of `col_urban`: positive, `rho ≤ nu` between the equator and the pole, equal at the
pole. -/
theorem col_urban.radii_pa {es s : ℝ} (h0 : 0 ≤ es) (h1 : es < 1) (hs : s ^ 2 ≤ 1) :
    0 < col_urban.rho es s ∧ col_urban.rho es s ≤ col_urban.nu es s ∧
      (s ^ 2 = 1 → col_urban.rho es s = col_urban.nu es s) := by
  have hD : 0 < 1 - es * s * s := by nlinarith [sq_nonneg s]
  have hD1 : 1 - es ≤ 1 - es * s * s := by nlinarith [sq_nonneg s]
  have hq : 0 < √(1 - es * s * s) := sqrt_pos.mpr hD
  have h15 : (1 - es * s * s) ^ (1.5 : ℝ) = (1 - es * s * s) * √(1 - es * s * s) := by
    rw [show (1.5 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hD, rpow_one, sqrt_eq_rpow]
  unfold col_urban.rho col_urban.nu
  pa_arc
  rw [h15]
  refine ⟨div_pos (by linarith) (mul_pos hD hq), ?_, fun h => ?_⟩
  · rw [div_le_div_iff₀ (mul_pos hD hq) hq, one_mul]
    exact mul_le_mul_of_nonneg_right hD1 hq.le
  · have e : 1 - es * s * s = 1 - es := by linear_combination -es * h
    rw [e] at hD hq ⊢
    field_simp

/-- The radius of the parallel of `tissot`: refused exactly when no real radius exists, else `n r² = rho_c - 2 sin φ`, on
the side of the sign of `n`. -/
theorem sphere3.tissot_radius_pa {n c phi : ℝ} (hn : n ≠ 0) :
    (sphere3.tissot_radius n c phi = .error .OutsideDomain ↔ (c - 2 * sin phi) / n < 0) ∧
      ∀ r, sphere3.tissot_radius n c phi = .ok r → n * r ^ 2 = c - 2 * sin phi ∧ 0 ≤ n * r := by
  unfold sphere3.tissot_radius
  pa_arc
  by_cases h : 0 ≤ (c - 2 * sin phi) / n
  · simp only [h, ite_true, reduceCtorEq, not_lt.mpr h, iff_self, true_and, Except.ok.injEq]
    rintro r rfl
    have e := sq_sqrt h
    have q := sqrt_nonneg ((c - 2 * sin phi) / n)
    rw [abs_of_nonneg q]
    have e2 : n * ((c - 2 * sin phi) / n) = c - 2 * sin phi := mul_div_cancel₀ _ hn
    split
    · next h0 => exact ⟨by rw [neg_sq, e, e2], by nlinarith⟩
    · next h0 => exact ⟨by rw [e, e2], mul_nonneg (not_lt.mp h0) q⟩
  · simp only [h, ite_false, not_le.mp h, reduceCtorEq, false_implies, implies_true, and_true]

end ProjModel.Gen.projections

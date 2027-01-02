import ProjProofs.Reals
import ProjModel.Gen.projections.spilhaus.s02

/-! # `spilhaus`: the conformal latitude, the symmetries and the refusals of the square -/

namespace ProjModel.Gen.projections.spilhaus

open Real ProjModel.Gen.engine

set_option linter.unusedSimpArgs false

/-! ## The conformal latitude -/

/-- On a sphere it is the latitude, both ways. -/
theorem pb_conformal_lat_sphere (phi : ℝ) : conformal_lat phi 0 = phi ∧ conformal_lat_inverse phi 0 = .ok phi := by
  constructor
  · unfold conformal_lat
    rw [ite_eq_left (by rw [num_eq]; norm_num)]
    rfl
  · unfold conformal_lat_inverse
    rw [ite_eq_left (by rw [num_eq]; norm_num)]
    rfl

/-- The south mirrors the north. -/
theorem pb_conformal_lat_neg (phi e : ℝ) : conformal_lat (-phi) e = -conformal_lat phi e := by
  unfold conformal_lat
  simp only [Id.run, pure, num_eq, num_sin, num_cos, num_atan, num_sinh, num_asinh, Num.atanh, sin_neg, cos_neg]
  split_ifs
  · rfl
  · rw [neg_div, arsinh_neg, mul_neg, ← arctan_neg, ← sinh_neg]
    congr 2
    have : ∀ a : ℝ, Num.atanh (e * -a) = -Num.atanh (e * a) := by
      intro a
      show log _ / _ = -(log _ / _)
      rw [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, ← inv_div (1 + e * a), log_inv, neg_div]
    rw [show ∀ x : ℝ, log ((1 + x) / (1 - x)) / 2 = Num.atanh x from fun _ => rfl,
      show ∀ x : ℝ, log ((1 + x) / (1 - x)) / 2 = Num.atanh x from fun _ => rfl, ← mul_neg e, this]
    ring

/-- It is a latitude: strictly between the poles on an ellipsoid. -/
theorem pb_conformal_lat_range (phi e : ℝ) (he : e ≠ 0) : |conformal_lat phi e| < π / 2 := by
  unfold conformal_lat
  simp only [Id.run, pure, num_eq, show (0.0 : ℝ) = 0 by norm_num, ite_eq_right he, num_atan]
  exact abs_lt.mpr ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩

/-! ## The square -/

private noncomputable def far (v : ℝ) : Prop := 1.00000000000001 < |v|

private theorem far_neg (v : ℝ) : far (-v) = far v := by unfold far; rw [abs_neg]

private theorem aasin_eq (v : ℝ) [Decidable (far v)] :
    (domain_err (α := ℝ) (projmath.aasin (α := ℝ) v) : Except TransformError ℝ) = if far v then .error TransformError.OutsideDomain else .ok (arcsin v) := by
  unfold domain_err projmath.aasin projmath.ONE_TOL far
  simp only [num_abs, fracPi2_real, num_asin, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, gt_iff_lt,
    ge_iff_le, show (1.0 : ℝ) = 1 by norm_num, show (0.0 : ℝ) = 0 by norm_num]
  by_cases f : 1.00000000000001 < |v|
  · have h : 1 ≤ |v| := le_trans (by norm_num) f.le
    simp only [h, f, ite_true]
    rfl
  by_cases h : 1 ≤ |v|
  · by_cases h2 : v < 0
    · simp only [h, f, h2, ite_true, ite_false]
      rw [arcsin_of_le_neg_one (by rw [abs_of_neg h2] at h; linarith)]; rfl
    · simp only [h, f, h2, ite_true, ite_false]
      rw [arcsin_of_one_le (by rwa [abs_of_nonneg (not_lt.mp h2)] at h)]; rfl
  · simp only [h, f, ite_false]
    rfl

private theorem aacos_eq (v : ℝ) [Decidable (far v)] :
    (domain_err (α := ℝ) (projmath.aacos (α := ℝ) v) : Except TransformError ℝ) = if far v then .error TransformError.OutsideDomain else .ok (arccos v) := by
  unfold domain_err projmath.aacos projmath.ONE_TOL far
  simp only [num_abs, num_pi, num_acos, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, gt_iff_lt,
    ge_iff_le, show (1.0 : ℝ) = 1 by norm_num, show (0.0 : ℝ) = 0 by norm_num]
  by_cases f : 1.00000000000001 < |v|
  · have h : 1 ≤ |v| := le_trans (by norm_num) f.le
    simp only [h, f, ite_true]
    rfl
  by_cases h : 1 ≤ |v|
  · by_cases h2 : v < 0
    · simp only [h, f, h2, ite_true, ite_false]
      rw [arccos_of_le_neg_one (by rw [abs_of_neg h2] at h; linarith)]; rfl
    · simp only [h, f, h2, ite_true, ite_false]
      rw [arccos_of_one_le (by rwa [abs_of_nonneg (not_lt.mp h2)] at h)]; rfl
  · simp only [h, f, ite_false]
    rfl

private noncomputable def amp (c : ℝ) : ℝ := arcsin √(1 + min c 0)
private noncomputable def bmp (c : ℝ) : ℝ := arcsin √|1 - max c 0|

private theorem bmp_neg {c : ℝ} (hc : |c| ≤ 1) : bmp (-c) = amp c := by
  unfold amp bmp
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  congr 2
  rcases le_total 0 c with h | h
  · rw [max_eq_right (by linarith), min_eq_right h]; norm_num
  · rw [max_eq_left (by linarith), min_eq_left h, abs_of_nonneg (by linarith)]; ring

private theorem amp_neg {c : ℝ} (hc : |c| ≤ 1) : amp (-c) = bmp c := by
  rw [← bmp_neg (by rwa [abs_neg]), neg_neg]

private theorem sqrt_near {v : ℝ} (h : v ≤ 1) : ¬ far √v := by
  unfold far
  rw [abs_of_nonneg (sqrt_nonneg v), not_lt]
  exact (sqrt_le_one.mpr h).trans (by norm_num)

private theorem amp_near (c : ℝ) : ¬ far √(1 + min c 0) := sqrt_near (by linarith [min_le_right c 0])

private theorem bmp_near {c : ℝ} (hc : |c| ≤ 1) : ¬ far √|1 - max c 0| := by
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  refine sqrt_near (abs_le.mpr ⟨?_, ?_⟩)
  · linarith [max_le h2 zero_le_one]
  · linarith [le_max_right c 0]

private theorem ell_neg (t : ℝ) : ell_int_5 (-t) = -ell_int_5 t := by
  unfold ell_int_5
  simp only [neg_mul, mul_neg, neg_neg]
  rfl

private noncomputable def stage (A B : ℝ) (nm nn : Prop) [Decidable nm] [Decidable nn] : ℝ × ℝ :=
  let X := ell_int_5 (if nm then -amp (cos (A + B)) else amp (cos (A + B)))
  let Y := ell_int_5 (if nn then -bmp (cos (A - B)) else bmp (cos (A - B)))
  (RSQRT2 * (X - Y), RSQRT2 * (X + Y))

open Classical in
private theorem form (lam phi : ℝ) : adams_ws2_forward lam phi =
    (let sp := tan (1 / 2 * phi)
     let a := cos (arcsin sp) * sin (1 / 2 * lam)
     if far sp ∨ far a then .error TransformError.OutsideDomain
     else .ok (stage (arccos a) (arccos sp) (sp + a < 0) (sp - a < 0))) := by
  unfold adams_ws2_forward
  simp only [aasin_eq, aacos_eq, num_tan, num_cos, num_sin, num_sqrt, num_abs, num_min, num_max, show (0.5 : ℝ) = 1 / 2 by norm_num,
    show (0.0 : ℝ) = 0 by norm_num, show (1.0 : ℝ) = 1 by norm_num]
  generalize tan (1 / 2 * phi) = sp
  by_cases h1 : far sp
  · rw [ite_eq_left h1, ite_eq_left (Or.inl h1)]; rfl
  · simp only [ite_eq_right h1, bind, Except.bind]
    generalize cos (arcsin sp) * sin (1 / 2 * lam) = a
    by_cases h2 : far a
    · rw [ite_eq_left h2, ite_eq_left (Or.inr h2)]
    · simp only [ite_eq_right h2, ite_eq_right (amp_near _), ite_eq_right (bmp_near (abs_cos_le_one _)), ite_eq_right (not_or.mpr ⟨h1, h2⟩)]
      unfold stage amp bmp
      by_cases h3 : sp + a < 0 <;> by_cases h4 : sp - a < 0 <;> simp [h3, h4, pure, Except.pure]

/-- The square is refused exactly when the half-angle tangent leaves `[-1, 1]` by more than `1e-14`. -/
theorem pb_adams_refused_iff (lam phi : ℝ) :
    adams_ws2_forward lam phi = .error .OutsideDomain ↔ 1.00000000000001 < |tan (1 / 2 * phi)| := by
  classical
  rw [form]
  dsimp only
  generalize tan (1 / 2 * phi) = sp
  have : ¬ far (cos (arcsin sp) * sin (1 / 2 * lam)) := by
    unfold far
    rw [not_lt, abs_mul]
    have := mul_le_mul (abs_cos_le_one (arcsin sp)) (abs_sin_le_one (1 / 2 * lam)) (abs_nonneg _) zero_le_one
    exact this.trans (by norm_num)
  constructor
  · intro h
    split_ifs at h with c
    exact c.resolve_right this
  · intro h
    exact ite_eq_left (Or.inl h)

/-- The square is symmetric about its central meridian, refusals included. -/
theorem pb_adams_neg_lam (lam phi : ℝ) :
    adams_ws2_forward (-lam) phi = (adams_ws2_forward lam phi).map (fun p => (-p.1, p.2)) := by
  classical
  rw [form, form]
  dsimp only
  rw [show 1 / 2 * -lam = -(1 / 2 * lam) by ring, sin_neg, mul_neg, far_neg]
  generalize tan (1 / 2 * phi) = sp
  generalize cos (arcsin sp) * sin (1 / 2 * lam) = a
  by_cases h : far sp ∨ far a
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]
    show Except.ok _ = Except.ok _
    congr 1
    unfold stage
    simp only [arccos_neg, ← sub_eq_add_neg, sub_neg_eq_add]
    rw [show ∀ A B : ℝ, π - A + B = π - (A - B) by intros; ring, show ∀ A B : ℝ, π - A - B = π - (A + B) by intros; ring, cos_pi_sub,
      cos_pi_sub, amp_neg (abs_cos_le_one _), bmp_neg (abs_cos_le_one _)]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

end ProjModel.Gen.projections.spilhaus

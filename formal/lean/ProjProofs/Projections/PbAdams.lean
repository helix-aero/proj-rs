import ProjProofs.Reals
import ProjModel.Gen.projections.adams.s01

/-! # `adams_hemi`, `adams_ws1`, `adams_ws2`: the clamped arcs, the symmetries, the poles, the range of the inverse -/

namespace ProjModel.Gen.projections.adams

open Real

set_option linter.unusedSimpArgs false

theorem pb_aacos (v : ℝ) : aacos v = ⟨arccos v, decide (|v| > 1.00000000000001)⟩ := by
  unfold aacos ONE_TOL
  simp only [num_abs, num_pi, num_acos]
  by_cases h : (1.0 : ℝ) ≤ |v|
  · rw [ite_eq_left h]
    congr 1
    by_cases h0 : v < (0.0 : ℝ)
    · rw [ite_eq_left h0]
      norm_num at h h0
      rw [arccos_of_le_neg_one (by rw [abs_of_neg h0] at h; linarith)]
    · rw [ite_eq_right h0]
      norm_num at h h0
      rw [arccos_of_one_le (by rwa [abs_of_nonneg h0] at h)]; norm_num
  · rw [ite_eq_right h]
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    intro h2
    apply h
    norm_num at h2 ⊢
    linarith

theorem pb_aasin (v : ℝ) : aasin v = ⟨arcsin v, decide (|v| > 1.00000000000001)⟩ := by
  unfold aasin ONE_TOL
  simp only [num_abs, fracPi2_real, num_asin]
  by_cases h : (1.0 : ℝ) ≤ |v|
  · rw [ite_eq_left h]
    congr 1
    by_cases h0 : v < (0.0 : ℝ)
    · rw [ite_eq_left h0]
      norm_num at h h0
      rw [arcsin_of_le_neg_one (by rw [abs_of_neg h0] at h; linarith)]
    · rw [ite_eq_right h0]
      norm_num at h h0
      rw [arcsin_of_one_le (by rwa [abs_of_nonneg h0] at h)]
  · rw [ite_eq_right h]
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    intro h2
    apply h
    norm_num at h2 ⊢
    linarith

private theorem cpp_max_eq (a b : ℝ) : cpp_max a b = max a b := by
  unfold cpp_max
  split
  · next h => rw [max_eq_right (le_of_lt h)]
  · next h => rw [max_eq_left (not_lt.mp h)]

private theorem cpp_min_eq (a b : ℝ) : cpp_min a b = min a b := by
  unfold cpp_min
  split
  · next h => rw [min_eq_right (le_of_lt h)]
  · next h => rw [min_eq_left (not_lt.mp h)]

/-! ## The last stage, shared by the three modes -/

private noncomputable def amp (c : ℝ) : ℝ := arcsin √(1 + min 0 c)
private noncomputable def bmp (c : ℝ) : ℝ := arcsin √|1 - max 0 c|

private theorem bmp_neg {c : ℝ} (hc : |c| ≤ 1) : bmp (-c) = amp c := by
  unfold amp bmp
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  congr 2
  rcases le_total 0 c with h | h
  · rw [max_eq_left (by linarith), min_eq_left h]; norm_num
  · rw [max_eq_right (by linarith), min_eq_right h, abs_of_nonneg (by linarith)]; ring

private theorem amp_neg {c : ℝ} (hc : |c| ≤ 1) : amp (-c) = bmp c := by
  rw [← bmp_neg (by rwa [abs_neg]), neg_neg]

private theorem sqrt_flag {v : ℝ} (h : v ≤ 1) : decide (|√v| > 1.00000000000001) = false := by
  rw [decide_eq_false_iff_not, abs_of_nonneg (sqrt_nonneg v), not_lt]
  exact (sqrt_le_one.mpr h).trans (by norm_num)

private theorem amp_flag (c : ℝ) : decide (|√(1 + min 0 c)| > 1.00000000000001) = false :=
  sqrt_flag (by linarith [min_le_left 0 c])

private theorem bmp_flag {c : ℝ} (hc : |c| ≤ 1) : decide (|(√|1 - max 0 c|)| > 1.00000000000001) = false := by
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  refine sqrt_flag (abs_le.mpr ⟨?_, ?_⟩)
  · linarith [max_le (zero_le_one) h2]
  · linarith [le_max_left 0 c]

private noncomputable def stage (rot : Bool) (a b : ℝ) (nm nn out : Bool) : Raw ℝ :=
  let X := ell_int_5 (if nm then -amp (cos (a + b)) else amp (cos (a + b)))
  let Y := ell_int_5 (if nn then -bmp (cos (a - b)) else bmp (cos (a - b)))
  ⟨if rot then (RSQRT2 : ℝ) * (X - Y) else X, if rot then (RSQRT2 : ℝ) * (X + Y) else Y, out⟩

private theorem half : (0.5 : ℝ) = 1 / 2 := by norm_num
private theorem zero : (0.0 : ℝ) = 0 := by norm_num
private theorem one : (1.0 : ℝ) = 1 := by norm_num

private noncomputable def far (v : ℝ) : Bool := decide (|v| > 1.00000000000001)

private theorem far_neg (v : ℝ) : far (-v) = far v := by unfold far; rw [abs_neg]

private theorem ws1_form (lam phi : ℝ) : adams_forward .Ws1 lam phi = .ok
    (let sp := tan (1 / 2 * phi)
     let b := cos (arcsin sp) * sin (1 / 2 * lam)
     let p := (b - sp) * RSQRT2
     let q := (b + sp) * RSQRT2
     stage false (arccos p) (arccos q) (decide (lam < 0)) (decide (phi < 0)) (far sp || far p || far q)) := by
  unfold adams_forward take
  simp only [pb_aasin, pb_aacos, cpp_max_eq, cpp_min_eq, Id.run, half, zero, one, num_tan, num_cos, num_sin, num_sqrt,
    num_abs, pure, bind, Except.bind, Except.pure, Bool.false_or, Bool.false_eq_true, ite_false, amp_flag, bmp_flag (abs_cos_le_one _), Bool.or_false]
  unfold stage amp bmp far
  by_cases h1 : lam < 0 <;> by_cases h2 : phi < 0 <;> simp [h1, h2]

private theorem ws2_form (lam phi : ℝ) : adams_forward .Ws2 lam phi = .ok
    (let sp := tan (1 / 2 * phi)
     let a := cos (arcsin sp) * sin (1 / 2 * lam)
     stage true (arccos a) (arccos sp) (decide (sp + a < 0)) (decide (sp - a < 0)) (far sp || far sp || far a)) := by
  unfold adams_forward take
  simp only [pb_aasin, pb_aacos, cpp_max_eq, cpp_min_eq, Id.run, half, zero, one, num_tan, num_cos, num_sin, num_sqrt,
    num_abs, pure, bind, Except.bind, Except.pure, Bool.false_or, Bool.false_eq_true, ite_false, amp_flag, bmp_flag (abs_cos_le_one _), Bool.or_false]
  unfold stage amp bmp far
  generalize cos (arcsin (tan (1 / 2 * phi))) * sin (1 / 2 * lam) = a
  generalize tan (1 / 2 * phi) = sp
  by_cases h1 : sp + a < 0 <;> by_cases h2 : sp - a < 0 <;> simp [h1, h2]

private theorem hemi_form (lam phi : ℝ) (h : |lam| ≤ π / 2 + 1.0e-9) : adams_forward .Hemi lam phi = .ok
    (let a := cos phi * sin lam
     stage true (arccos a) (π / 2 - phi) (decide (sin phi + a < 0)) (decide (sin phi - a < 0)) (far a)) := by
  unfold adams_forward take TOL
  have h' : ¬ |lam| - 1.0e-9 > π / 2 := by intro h2; linarith
  simp only [pb_aasin, pb_aacos, cpp_max_eq, cpp_min_eq, Id.run, half, zero, one, num_tan, num_cos, num_sin, num_sqrt,
    num_abs, fracPi2_real, pure, bind, Except.bind, Except.pure, Bool.false_or, Bool.false_eq_true, ite_false, amp_flag, bmp_flag (abs_cos_le_one _), Bool.or_false, h']
  unfold stage amp bmp far
  generalize cos phi * sin lam = a
  by_cases h1 : sin phi + a < 0 <;> by_cases h2 : sin phi - a < 0 <;> simp [h1, h2]

private theorem ell_neg (t : ℝ) : ell_int_5 (-t) = -ell_int_5 t := by
  unfold ell_int_5
  simp only [neg_mul, mul_neg, neg_neg]
  rfl

private theorem ell_zero : ell_int_5 (0 : ℝ) = 0 := by
  have := ell_neg 0
  rw [neg_zero] at this
  linarith

private theorem amp_pi : amp (cos π) = 0 := by unfold amp; rw [cos_pi]; norm_num
private theorem bmp_zero : bmp (cos 0) = 0 := by unfold bmp; rw [cos_zero]; norm_num

/-! ## Symmetries -/

private theorem sign_flip {u M : ℝ} (h : u = 0 → M = 0) :
    (if decide (-u < 0) = true then -M else M) = -(if decide (u < 0) = true then -M else M) := by
  rcases lt_trichotomy u 0 with h1 | h1 | h1
  · simp [h1, not_lt.mpr (le_of_lt h1)]
  · simp [h1, h h1]
  · simp [h1, not_lt.mpr (le_of_lt h1)]

private theorem ell_flip {u M : ℝ} (h : u = 0 → M = 0) :
    ell_int_5 (if decide (-u < 0) = true then -M else M) = -ell_int_5 (if decide (u < 0) = true then -M else M) := by
  rw [sign_flip h, ell_neg]

private theorem stage_neg_lam (A B : ℝ) (nm nn o : Bool) :
    stage true (π - A) B nn nm o = ⟨-(stage true A B nm nn o).x, (stage true A B nm nn o).y, o⟩ := by
  unfold stage
  simp only [ite_true]
  rw [show π - A + B = π - (A - B) by ring, show π - A - B = π - (A + B) by ring, cos_pi_sub, cos_pi_sub,
    amp_neg (abs_cos_le_one _), bmp_neg (abs_cos_le_one _)]
  congr 1 <;> ring

private theorem stage_neg_phi {A B u a : ℝ} (o : Bool) (h1 : u = a → A = B) (h2 : u + a = 0 → A + B = π) :
    stage true A (π - B) (decide (-u + a < 0)) (decide (-u - a < 0)) o =
      ⟨(stage true A B (decide (u + a < 0)) (decide (u - a < 0)) o).x,
        -(stage true A B (decide (u + a < 0)) (decide (u - a < 0)) o).y, o⟩ := by
  unfold stage
  simp only [ite_true]
  rw [show A + (π - B) = π + (A - B) by ring, show A - (π - B) = (A + B) - π by ring, cos_sub_pi,
    show cos (π + (A - B)) = -cos (A - B) by rw [add_comm, cos_add_pi],
    amp_neg (abs_cos_le_one _), bmp_neg (abs_cos_le_one _), show -u + a = -(u - a) by ring, show -u - a = -(u + a) by ring,
    ell_flip (fun h => by rw [h1 (sub_eq_zero.mp h), sub_self]; exact bmp_zero),
    ell_flip (fun h => by rw [h2 h]; exact amp_pi)]
  congr 1 <;> ring

private theorem finish (r s : Raw ℝ) (g : ℝ × ℝ → ℝ × ℝ) (ho : s.outside = r.outside) (hg : (s.x, s.y) = g (r.x, r.y)) :
    (do let t ← (.ok s : Except Gen.engine.TransformError (Raw ℝ))
        if t.outside = true then throw Gen.engine.TransformError.OutsideDomain else return (t.x, t.y))
    = Except.map g (do let t ← (.ok r : Except Gen.engine.TransformError (Raw ℝ))
                       if t.outside = true then throw Gen.engine.TransformError.OutsideDomain else return (t.x, t.y)) := by
  show (if s.outside = true then .error Gen.engine.TransformError.OutsideDomain else .ok (s.x, s.y))
    = Except.map g (if r.outside = true then .error Gen.engine.TransformError.OutsideDomain else .ok (r.x, r.y))
  rw [ho, hg]
  split <;> rfl

/-- `adams_ws1` is symmetric about the central meridian, refusals included. -/
theorem Adams.pb_ws1_neg_lam (lam phi : ℝ) : Adams.forward ⟨.Ws1⟩ (-lam) phi
    = (Adams.forward ⟨.Ws1⟩ lam phi).map (fun p => (-p.1, p.2)) := by
  unfold Adams.forward
  simp only [ws1_form]
  rw [show 1 / 2 * -lam = -(1 / 2 * lam) by ring, sin_neg]
  generalize tan (1 / 2 * phi) = sp
  have hz : lam = 0 → sin (1 / 2 * lam) = 0 := by rintro rfl; simp
  generalize sin (1 / 2 * lam) = s at *
  generalize cos (arcsin sp) = c
  rw [show (c * -s - sp) * RSQRT2 = -((c * s + sp) * RSQRT2) by ring, show (c * -s + sp) * RSQRT2 = -((c * s - sp) * RSQRT2) by ring,
    arccos_neg, arccos_neg, far_neg, far_neg]
  have hz' : lam = 0 → amp (cos (arccos ((c * s - sp) * RSQRT2) + arccos ((c * s + sp) * RSQRT2))) = 0 := by
    intro h
    rw [hz h, show (c * 0 + sp) * RSQRT2 = -((c * 0 - sp) * RSQRT2) by ring, arccos_neg, add_sub_cancel]
    exact amp_pi
  apply finish
  · simp only [stage]; rw [Bool.or_right_comm]
  · simp only [stage, Bool.false_eq_true, ite_false]
    rw [show ∀ P Q : ℝ, π - Q + (π - P) = 2 * π - (P + Q) by intros; ring, show ∀ P Q : ℝ, π - Q - (π - P) = P - Q by intros; ring,
      cos_two_pi_sub, ell_flip hz']

/-- `adams_ws1` is symmetric about the equator, refusals included. -/
theorem Adams.pb_ws1_neg_phi (lam phi : ℝ) : Adams.forward ⟨.Ws1⟩ lam (-phi)
    = (Adams.forward ⟨.Ws1⟩ lam phi).map (fun p => (p.1, -p.2)) := by
  unfold Adams.forward
  simp only [ws1_form]
  rw [show 1 / 2 * -phi = -(1 / 2 * phi) by ring, tan_neg, arcsin_neg, cos_neg]
  have hz : phi = 0 → tan (1 / 2 * phi) = 0 := by rintro rfl; simp
  generalize tan (1 / 2 * phi) = sp at *
  generalize cos (arcsin sp) * sin (1 / 2 * lam) = b
  rw [show b - -sp = b + sp by ring, show b + -sp = b - sp by ring, far_neg]
  have hz' : phi = 0 → bmp (cos (arccos ((b - sp) * RSQRT2) - arccos ((b + sp) * RSQRT2))) = 0 := by
    intro h
    rw [hz h, sub_zero, add_zero, sub_self]
    exact bmp_zero
  apply finish
  · simp only [stage]; rw [Bool.or_right_comm]
  · simp only [stage, Bool.false_eq_true, ite_false]
    rw [show ∀ P Q : ℝ, Q + P = P + Q by intros; ring, show ∀ P Q : ℝ, cos (Q - P) = cos (P - Q) by intro P Q; rw [← neg_sub, cos_neg],
      ell_flip hz']

/-- `adams_ws2` is symmetric about the central meridian, refusals included. -/
theorem Adams.pb_ws2_neg_lam (lam phi : ℝ) : Adams.forward ⟨.Ws2⟩ (-lam) phi
    = (Adams.forward ⟨.Ws2⟩ lam phi).map (fun p => (-p.1, p.2)) := by
  unfold Adams.forward
  simp only [ws2_form]
  rw [show 1 / 2 * -lam = -(1 / 2 * lam) by ring, sin_neg, mul_neg, arccos_neg, far_neg, ← sub_eq_add_neg, sub_neg_eq_add,
    stage_neg_lam]
  exact finish _ _ _ rfl rfl

/-- `adams_ws2` is symmetric about the equator, refusals included. -/
theorem Adams.pb_ws2_neg_phi (lam phi : ℝ) : Adams.forward ⟨.Ws2⟩ lam (-phi)
    = (Adams.forward ⟨.Ws2⟩ lam phi).map (fun p => (p.1, -p.2)) := by
  unfold Adams.forward
  simp only [ws2_form]
  rw [show 1 / 2 * -phi = -(1 / 2 * phi) by ring, tan_neg, arcsin_neg, cos_neg]
  generalize cos (arcsin (tan (1 / 2 * phi))) * sin (1 / 2 * lam) = a
  generalize tan (1 / 2 * phi) = sp
  rw [arccos_neg, far_neg, stage_neg_phi]
  · exact finish _ _ _ rfl rfl
  · intro h; rw [h]
  · intro h; rw [eq_neg_of_add_eq_zero_left h, arccos_neg]; ring

/-- `adams_hemi` is symmetric about the central meridian, refusals included. -/
theorem Adams.pb_hemi_neg_lam (lam phi : ℝ) : Adams.forward ⟨.Hemi⟩ (-lam) phi
    = (Adams.forward ⟨.Hemi⟩ lam phi).map (fun p => (-p.1, p.2)) := by
  unfold Adams.forward
  by_cases h : |lam| ≤ π / 2 + 1.0e-9
  · simp only [hemi_form lam phi h, hemi_form (-lam) phi (by rwa [abs_neg])]
    rw [sin_neg, mul_neg, arccos_neg, far_neg, ← sub_eq_add_neg, sub_neg_eq_add, stage_neg_lam]
    exact finish _ _ _ rfl rfl
  · unfold adams_forward TOL
    have h' : |lam| - 1.0e-9 > π / 2 := by push Not at h; linarith
    simp only [num_abs, abs_neg, fracPi2_real, ite_eq_left h']
    rfl

/-- `adams_hemi` is symmetric about the equator, refusals included. -/
theorem Adams.pb_hemi_neg_phi (lam phi : ℝ) (hp : |phi| ≤ π / 2) : Adams.forward ⟨.Hemi⟩ lam (-phi)
    = (Adams.forward ⟨.Hemi⟩ lam phi).map (fun p => (p.1, -p.2)) := by
  unfold Adams.forward
  by_cases h : |lam| ≤ π / 2 + 1.0e-9
  · simp only [hemi_form lam _ h]
    obtain ⟨h1, h2⟩ := abs_le.mp hp
    have hs : arccos (sin phi) = π / 2 - phi := by
      rw [← cos_pi_div_two_sub, arccos_cos (by linarith) (by linarith)]
    rw [sin_neg, cos_neg, show π / 2 - -phi = π - (π / 2 - phi) by ring, stage_neg_phi]
    · exact finish _ _ _ rfl rfl
    · intro h; rw [← h, hs]
    · intro h
      rw [← hs, show cos phi * sin lam = -sin phi by linarith, arccos_neg]; ring
  · unfold adams_forward TOL
    have h' : |lam| - 1.0e-9 > π / 2 := by push Not at h; linarith
    simp only [num_abs, fracPi2_real, ite_eq_left h']
    rfl

/-! ## The poles -/

private theorem pole_half : arcsin (tan (1 / 2 * (π / 2))) = π / 2 := by
  rw [show 1 / 2 * (π / 2) = π / 4 by ring, tan_pi_div_four, arcsin_one]

/-- `adams_ws1` and `adams_ws2` send the pole to one point, whatever the longitude in `[0, ∞)` (`ws1`: a sign is read on
the longitude). -/
theorem Adams.pb_pole (mode : Mode) (hm : mode ≠ .Hemi) (lam lam' : ℝ) (h : 0 ≤ lam) (h' : 0 ≤ lam') :
    Adams.forward ⟨mode⟩ lam (π / 2) = Adams.forward ⟨mode⟩ lam' (π / 2) := by
  unfold Adams.forward
  cases mode with
  | Hemi => exact absurd rfl hm
  | Ws1 => simp only [ws1_form, pole_half, cos_pi_div_two, zero_mul, not_lt.mpr h, not_lt.mpr h']
  | Ws2 => simp only [ws2_form, pole_half, cos_pi_div_two, zero_mul]

/-! ## What the forward refuses -/

private theorem half_arc (sp t : ℝ) (h : |sp| ≤ 1.00000000000001) (q : ℝ) (hq : q = cos (arcsin sp) * sin t - sp ∨ q = cos (arcsin sp) * sin t + sp) :
    far (q * RSQRT2) = false := by
  unfold far
  rw [decide_eq_false_iff_not, not_lt, abs_mul]
  have hR : |(RSQRT2 : ℝ)| = 0.7071067811865475244008443620 := by unfold RSQRT2; norm_num [abs_of_pos]
  rw [hR]
  have hb : |q| ≤ 1.4142135623730951 := by
    rw [cos_arcsin] at hq
    by_cases h1 : |sp| ≤ 1
    · have h2 : √(1 - sp ^ 2) ^ 2 = 1 - sp ^ 2 := sq_sqrt (by nlinarith [abs_nonneg sp, sq_abs sp])
      have h3 : sin t ^ 2 ≤ 1 := sin_sq_le_one t
      have h4 : 0 ≤ 1 - sp ^ 2 := by nlinarith [abs_nonneg sp, sq_abs sp]
      refine abs_le_of_sq_le_sq (le_trans (b := 2) ?_ (by norm_num)) (by norm_num)
      generalize √(1 - sp ^ 2) = c at *
      have h5 : (c * sin t) ^ 2 ≤ 1 - sp ^ 2 := by rw [mul_pow, h2]; nlinarith
      rcases hq with rfl | rfl
      · nlinarith [sq_nonneg (c * sin t + sp)]
      · nlinarith [sq_nonneg (c * sin t - sp)]
    · have h2 : √(1 - sp ^ 2) = 0 := sqrt_eq_zero_of_nonpos (by nlinarith [abs_nonneg sp, sq_abs sp])
      rw [h2, zero_mul] at hq
      have : |q| = |sp| := by
        rcases hq with rfl | rfl
        · rw [zero_sub, abs_neg]
        · rw [zero_add]
      rw [this]
      exact h.trans (by norm_num)
  calc |q| * 0.7071067811865475244008443620 ≤ 1.4142135623730951 * 0.7071067811865475244008443620 := by gcongr
    _ ≤ _ := by norm_num

private theorem forward_flag (r : Raw ℝ) :
    (do let t ← (.ok r : Except Gen.engine.TransformError (Raw ℝ))
        if t.outside = true then throw Gen.engine.TransformError.OutsideDomain else return (t.x, t.y))
      = .error .OutsideDomain ↔ r.outside = true := by
  show (if r.outside = true then Except.error Gen.engine.TransformError.OutsideDomain else Except.ok (r.x, r.y)) = _ ↔ _
  split
  · next h => simp [h]
  · next h => simp [h]

/-- `adams_ws1` and `adams_ws2` refuse a latitude whose half has a tangent beyond the tolerance, and nothing else. -/
theorem Adams.pb_refused_iff (mode : Mode) (hm : mode ≠ .Hemi) (lam phi : ℝ) :
    Adams.forward ⟨mode⟩ lam phi = .error .OutsideDomain ↔ 1.00000000000001 < |tan (phi / 2)| := by
  have e : phi / 2 = 1 / 2 * phi := by ring
  unfold Adams.forward
  cases mode with
  | Hemi => exact absurd rfl hm
  | Ws1 =>
    simp only [ws1_form]
    rw [forward_flag, e]
    simp only [stage]
    generalize tan (1 / 2 * phi) = sp
    by_cases h : |sp| ≤ 1.00000000000001
    · rw [half_arc sp _ h _ (.inl rfl), half_arc sp _ h _ (.inr rfl)]
      simp [far]
    · simp [far, not_le.mp h]
  | Ws2 =>
    simp only [ws2_form]
    rw [forward_flag, e]
    simp only [stage]
    generalize tan (1 / 2 * phi) = sp
    have : far (cos (arcsin sp) * sin (1 / 2 * lam)) = false := by
      unfold far
      rw [decide_eq_false_iff_not, not_lt, abs_mul]
      have h1 := abs_cos_le_one (arcsin sp)
      have h2 := abs_sin_le_one (1 / 2 * lam)
      have : |cos (arcsin sp)| * |sin (1 / 2 * lam)| ≤ 1 := by nlinarith [abs_nonneg (cos (arcsin sp))]
      exact this.trans (by norm_num)
    rw [this]
    simp [far]

/-- So neither refuses a latitude of the sphere. -/
theorem Adams.pb_never_refused (mode : Mode) (hm : mode ≠ .Hemi) (lam phi : ℝ) (h : |phi| ≤ π / 2) :
    Adams.forward ⟨mode⟩ lam phi ≠ .error .OutsideDomain := by
  rw [Ne, Adams.pb_refused_iff mode hm, not_lt]
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have pp := pi_pos
  have t1 : tan (phi / 2) ≤ 1 := by
    rw [← tan_pi_div_four]
    exact strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have t2 : -1 ≤ tan (phi / 2) := by
    rw [← tan_pi_div_four, ← tan_neg]
    exact strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  exact (abs_le.mpr ⟨t2, t1⟩).trans (by norm_num)

/-! ## The range of the inverse -/

private theorem array_inv {ι σ ε : Type} (l : Array ι) (f : ι → σ → Except ε (ForInStep σ)) (P : σ → Prop)
    (hf : ∀ a s, P s → ∀ s', f a s = .ok (.yield s') ∨ f a s = .ok (.done s') → P s') (s r : σ) (hs : P s)
    (h : forIn l s f = .ok r) : P r := by
  rw [← Array.forIn_toList] at h
  generalize l.toList = l at h
  induction l generalizing s with
  | nil => rw [List.forIn_nil] at h; cases h; exact hs
  | cons a l ih =>
    rw [List.forIn_cons] at h
    match e : f a s with
    | .error _ => rw [e] at h; cases h
    | .ok (.done s') => rw [e] at h; cases h; exact hf a s hs _ (.inr e)
    | .ok (.yield s') => rw [e] at h; exact ih s' (hf a s hs _ (.inl e)) h

private theorem unit_scaled (t : ℝ) {c : ℝ} (hc : 0 ≤ c) : |max (min t 1) (-1) * c| ≤ c := by
  rw [abs_mul, abs_of_nonneg hc]
  have : |max (min t 1) (-1)| ≤ 1 := abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by norm_num)⟩
  nlinarith

private def OnSphere (l p : ℝ) : Prop := |l| ≤ π ∧ |p| ≤ π / 2

private def Good (s : Option (ℝ × ℝ) × ℝ × ℝ × Bool × ℝ × ℝ × ℝ × ℝ) : Prop :=
  (∀ q, s.1 = some q → OnSphere q.1 q.2) ∧ OnSphere s.2.2.1 s.2.1

private def Out (e : Except Gen.engine.TransformError (ForInStep (Option (ℝ × ℝ) × ℝ × ℝ × Bool × ℝ × ℝ × ℝ × ℝ))) : Prop :=
  ∀ s', e = .ok (.yield s') ∨ e = .ok (.done s') → Good s'

private theorem Out.ite {c : Prop} [Decidable c] {a b} (h1 : c → Out a) (h2 : ¬c → Out b) : Out (if c then a else b) := by
  split
  · next h => exact h1 h
  · next h => exact h2 h

private theorem Out.err (e : Gen.engine.TransformError) : Out (.error e) := by rintro s (h | h) <;> cases h

private theorem Out.yield {q : Option (ℝ × ℝ)} {l p : ℝ} (b k1 k2 k3 k4) (hq : ∀ q', q = some q' → OnSphere q'.1 q'.2) (hl : |l| ≤ π)
    (hp : |p| ≤ π / 2) : Out (.ok (.yield (q, p, l, b, k1, k2, k3, k4))) := by
  rintro s (h | h) <;> cases h; exact ⟨hq, hl, hp⟩

private theorem Out.done {q : Option (ℝ × ℝ)} {l p : ℝ} (b k1 k2 k3 k4) (hq : ∀ q', q = some q' → OnSphere q'.1 q'.2) (hl : |l| ≤ π)
    (hp : |p| ≤ π / 2) : Out (.ok (.done (q, p, l, b, k1, k2, k3, k4))) := by
  rintro s (h | h) <;> cases h; exact ⟨hq, hl, hp⟩

/-- An answer of the inverse of `adams_ws2` is on the sphere: `|lam| ≤ π`, `|phi| ≤ π / 2`. -/
theorem Adams.pb_ws2_inverse_range (x y lam phi : ℝ) (h : Adams.inverse ⟨.Ws2⟩ x y = .ok (lam, phi)) :
    |lam| ≤ π ∧ |phi| ≤ π / 2 := by
  have pp := pi_pos
  have ppi : |π| ≤ π := (abs_of_pos pp).le
  have ph : |π / 2| ≤ π / 2 := (abs_of_pos (by linarith)).le
  unfold Adams.inverse at h
  simp only [ite_true] at h
  unfold ws2_inverse INV_TOL at h
  simp only [cpp_max_eq, cpp_min_eq, num_abs, num_pi, fracPi2_real, show ∀ {β : Type} (a : β), (pure a : Except Gen.engine.TransformError β) = .ok a from fun _ => rfl,
    show ∀ {β : Type} (e : Gen.engine.TransformError), (throw e : Except Gen.engine.TransformError β) = .error e from fun _ => rfl] at h
  generalize hm : (forIn (Rs.rangeI 0 15) _ _ : Except Gen.engine.TransformError _) = m at h
  rcases m with e | s
  · cases h
  have none' : ∀ q' : ℝ × ℝ, (none : Option (ℝ × ℝ)) = some q' → OnSphere q'.1 q'.2 := by intro _ h; cases h
  have inv : Good s := by
    refine array_inv _ _ Good ?_ _ s ?_ hm
    · intro a s hs
      show Out _
      obtain ⟨-, hl, hp⟩ := hs
      generalize (if s.2.2.1 > 0.0 then (-1.0e-6 : ℝ) else 1.0e-6) = dl
      generalize (if s.2.1 > 0.0 then (-1.0e-6 : ℝ) else 1.0e-6) = dp
      have here : ∀ q' : ℝ × ℝ, some (s.2.2.1, s.2.1) = some q' → OnSphere q'.1 q'.2 := by
        intro _ h; cases h; exact ⟨hl, hp⟩
      have clamp (v c : ℝ) (h1 : ¬ v < -c) (h2 : ¬ v > c) : |v| ≤ c := abs_le.mpr ⟨not_lt.mp h1, not_lt.mp h2⟩
      have npi : |(-π)| ≤ π := by rwa [abs_neg]
      have nph : |(-(π / 2))| ≤ π / 2 := by rwa [abs_neg]
      rcases adams_forward Mode.Ws2 s.2.2.1 s.2.1 with _ | r
      · exact Out.err _
      rcases adams_forward Mode.Ws2 (s.2.2.1 + dl) s.2.1 with _ | u <;>
      rcases adams_forward Mode.Ws2 s.2.2.1 (s.2.1 + dp) with _ | v <;>
      simp only [bind, Except.bind] <;>
      repeat' first
        | exact Out.err _
        | exact Out.done _ _ _ _ _ here hl hp
        | refine Out.ite (fun _ => ?_) (fun _ => ?_)
        | (refine Out.yield _ _ _ _ _ none' ?_ ?_ <;> first | assumption | exact clamp _ _ ‹_› ‹_›)
    · refine ⟨none', ?_, ?_⟩
      · simp only [zero, one]
        split
        · rw [abs_zero]; linarith
        · exact unit_scaled _ pp.le
      · simp only [one]
        exact unit_scaled _ (by linarith)
  match s, inv with
  | (some q, _), inv => cases h; exact inv.1 _ rfl
  | (none, _), _ => cases h

end ProjModel.Gen.projections.adams

import ProjProofs.LemmasC
import ProjModel.Gen.geodesic.s00
import ProjModel.Gen.projections.aeqd.s01

/-! # `geodesic`: the direct problem answers the end of a true geodesic of the ellipsoid -/

set_option linter.unusedSimpArgs false

namespace ProjModel.X3Geodesic

noncomputable section

open Real LotC Gen.geodesic

/-! ## Angles in degrees -/

theorem x3_d_remainder_turn_spec (x : ℝ) : |remainder_turn x| ≤ 180 ∧ ∃ k : ℤ, remainder_turn x = x - 360 * k := by
  obtain ⟨⟨k, e⟩, b, -⟩ := rem_spec x (2 * 360) (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r, r = Num.rem x (2 * 360) := ⟨_, rfl⟩
  rw [← hr] at e b
  simp only [remainder_turn, TD, num_mul, num_abs, num_div, num_le, num_lt, num_sub, num_eq, num_copysign, show (2.0 : ℝ) = 2 by norm_num, zero_lit,
    show (360.0 : ℝ) = 360 by norm_num, show (3.0 : ℝ) = 3 by norm_num, one_lit, abs_zero, neg_zero, ite_self, ← hr]
  have hz (v : ℝ) : (if v = 0 then (0 : ℝ) else v) = v := by split_ifs with h <;> simp [h]
  rw [hz]
  rcases lt_or_ge r 0 with h | h
  · rw [abs_of_neg h] at b ⊢
    rw [ite_eq_left h]
    split_ifs with h1 h2 <;> norm_num at *
    · exact ⟨by rw [abs_of_neg h]; linarith, 2 * k, by rw [e]; push_cast; ring⟩
    · exact ⟨by rw [abs_le]; constructor <;> linarith, 2 * k - 1, by rw [e]; push_cast; ring⟩
    · exact ⟨by rw [abs_le]; constructor <;> linarith, 2 * k - 2, by rw [e]; push_cast; ring⟩
  · rw [abs_of_nonneg h] at b ⊢
    rw [ite_eq_right (not_lt.mpr h)]
    split_ifs with h1 h2 <;> norm_num at *
    · exact ⟨by rw [abs_of_nonneg h]; linarith, 2 * k, by rw [e]; push_cast; ring⟩
    · exact ⟨by rw [abs_le]; constructor <;> linarith, 2 * k + 1, by rw [e]; push_cast; ring⟩
    · exact ⟨by rw [abs_le]; constructor <;> linarith, 2 * k + 2, by rw [e]; push_cast; ring⟩

theorem x3_d_ang_normalize_spec (x : ℝ) : |ang_normalize x| ≤ 180 ∧ ∃ k : ℤ, ang_normalize x = x - 360 * k := by
  obtain ⟨h1, k, h2⟩ := x3_d_remainder_turn_spec x
  unfold ang_normalize
  simp only [num_abs, num_eq, HD, num_copysign, show (180.0 : ℝ) = 180 by norm_num]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 180)]
  split_ifs with a b
  · refine ⟨by norm_num, ?_⟩
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 180) |>.mp a with c | c
    · exact ⟨k + 1, by push_cast; linarith⟩
    · exact ⟨k, by linarith⟩
  · refine ⟨by norm_num, ?_⟩
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 180) |>.mp a with c | c
    · exact ⟨k, by linarith⟩
    · exact ⟨k - 1, by push_cast; linarith⟩
  · exact ⟨h1, k, h2⟩

theorem x3_d_ang_round_eq (x : ℝ) : ang_round x = x := by
  simp only [ang_round, id_run, id_pure, num_abs, num_sub, num_div, num_gt, num_copysign, zero_lit]
  have h (z : ℝ) : (if 0 < z - |x| then z - (z - |x|) else |x|) = |x| := by split_ifs <;> ring
  rw [h, abs_abs]
  split_ifs with c
  · rw [abs_of_neg c]; ring
  · exact abs_of_nonneg (not_lt.mp c)

theorem x3_d_remquo_quarter_spec (x : ℝ) : |(remquo_quarter x).1| ≤ 45 ∧
    ∃ k : ℤ, (remquo_quarter x).1 = x - 90 * k ∧ (remquo_quarter x).2 = k % 4 := by
  obtain ⟨⟨k, e⟩, b, -⟩ := rem_spec x 360 (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r, r = Num.rem x 360 := ⟨_, rfl⟩
  rw [← hr] at e b
  unfold remquo_quarter
  simp only [TD, QD, num_mul, num_abs, num_div, num_gt, num_add, num_sub, num_eq, num_copysign, num_ofInt, show (2.0 : ℝ) = 2 by norm_num, zero_lit,
    show (360.0 : ℝ) = 360 by norm_num, show (90.0 : ℝ) = 90 by norm_num, abs_zero, neg_zero, ite_self, id_bind, ← hr]
  generalize hs : Id.run (forIn (Rs.rangeI 0 4) _ _) = n
  have key : 0 ≤ n ∧ n ≤ 4 ∧ |(|r|) - 90 * n| ≤ 45 := by
    rw [← hs]
    refine range_inv 0 4 (by norm_num) _ _ (fun (k n : ℤ) => 0 ≤ n ∧ n ≤ k ∧ (0 < n → 90 * (n : ℝ) - 45 ≤ |r|) ∧ (n < k → |r| ≤ 90 * (n : ℝ) + 45))
      (fun n => 0 ≤ n ∧ n ≤ 4 ∧ |(|r|) - 90 * n| ≤ 45) ⟨le_refl _, le_refl _, by simp, by simp⟩ ?_ ?_
    · rintro n ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, abs_le.mpr ⟨?_, ?_⟩⟩
      · rcases h1.lt_or_eq with h | h
        · linarith [h3 h]
        · rw [← h]; have := abs_nonneg r; push_cast; linarith
      · rcases h2.lt_or_eq with h | h
        · linarith [h4 h]
        · rw [h]; push_cast; linarith
    · rintro k n h0 h1 ⟨a1, a2, a3, a4⟩
      right
      by_cases c : 90 / 2 + 90 * (k : ℝ) < |r| ∨ |r| = 90 / 2 + 90 * (k : ℝ) ∧ k.tmod 2 = 1
      · refine ⟨_, by simp only [c, ite_true]; rfl, by omega, by omega, fun _ => ?_, fun h => by omega⟩
        push_cast
        rcases c with c | c
        · linarith
        · linarith [c.1]
      · refine ⟨_, by simp only [c, ite_false]; rfl, a1, by omega, a3, fun h => ?_⟩
        have c1 : |r| ≤ 90 / 2 + 90 * (k : ℝ) := not_lt.mp (fun h => c (Or.inl h))
        rcases a2.lt_or_eq with h | h
        · exact a4 h
        · rw [h]; linarith
  obtain ⟨n0, n1, n2⟩ := key
  have hz (v : ℝ) : (if v = 0 then (0 : ℝ) else v) = v := by split_ifs with h <;> simp [h]
  have ab : |90 * (n : ℝ)| = 90 * n := abs_of_nonneg (by have : (0 : ℝ) ≤ n := by exact_mod_cast n0
                                                         linarith)
  simp only [id_run, id_pure, hz, ab]
  rcases lt_or_ge r 0 with h | h
  · rw [abs_of_neg h] at n2
    have sg : Num.isSignNegative r = true := by show decide (r < 0) = true; simpa using h
    rw [ite_eq_left h, ite_eq_left sg]
    refine ⟨by rw [abs_le] at n2 ⊢; constructor <;> linarith [n2.1, n2.2], 4 * k - n, by rw [e]; push_cast; ring, ?_⟩
    interval_cases n <;> simp
  · rw [abs_of_nonneg h] at n2
    have sg : ¬ Num.isSignNegative r = true := by show ¬ decide (r < 0) = true; simpa using h
    rw [ite_eq_right (not_lt.mpr h), ite_eq_right sg]
    refine ⟨n2, 4 * k + n, by rw [e]; push_cast; ring, ?_⟩
    interval_cases n <;> simp

theorem x3_d_sincos_quadrant_spec (r x : ℝ) (k : ℤ) :
    sincos_quadrant r (k % 4) x = (Real.sin ((r + 90 * k) * (Real.pi / 180)), Real.cos ((r + 90 * k) * (Real.pi / 180))) := by
  have e : (r + 90 * k) * (Real.pi / 180) = r * (Real.pi / 180) + (k % 4 : ℤ) * (Real.pi / 2) + (k / 4 : ℤ) * (2 * Real.pi) := by
    have : (k : ℝ) = 4 * ((k / 4 : ℤ) : ℝ) + ((k % 4 : ℤ) : ℝ) := by exact_mod_cast (Int.mul_ediv_add_emod k 4).symm
    rw [this]; ring
  rw [e, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  obtain ⟨q, hq⟩ : ∃ q, q = k % 4 := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by omega
  have q1 : q < 4 := by omega
  rw [← hq]
  have cs (a c : ℝ) : (if a = 0 then ((if x < 0 then -|a| else |a|), c) else (a, c)) = (a, c) := by split_ifs with h <;> simp [h]
  have p2 : ((2 : ℤ) : ℝ) * (Real.pi / 2) = Real.pi := by push_cast; ring
  have p3 (y : ℝ) : y + ((3 : ℤ) : ℝ) * (Real.pi / 2) = (y - Real.pi / 2) + 2 * Real.pi := by push_cast; ring
  interval_cases q <;> simp only [sincos_quadrant, DEGREE, HD, num_pi, num_div, num_mul, num_sin, num_cos, num_neg, num_add, num_eq, num_copysign, zero_lit,
    add_zero, id_run, id_pure, show (180.0 : ℝ) = 180 by norm_num]
  · simp only [show Rs.bitAnd 0 3 = 0 from rfl, cs]; simp
  · simp only [show Rs.bitAnd 1 3 = 1 from rfl, cs]; simp [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
  · simp only [show Rs.bitAnd 2 3 = 2 from rfl, cs, p2, Real.sin_add_pi, Real.cos_add_pi]
  · simp only [show Rs.bitAnd 3 3 = 3 from rfl, cs, p3, Real.sin_add_two_pi, Real.cos_add_two_pi, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]

theorem x3_d_sincosdx_eq (x : ℝ) : sincosdx x = (Real.sin (x * (Real.pi / 180)), Real.cos (x * (Real.pi / 180))) := by
  obtain ⟨-, k, h1, h2⟩ := x3_d_remquo_quarter_spec x
  unfold sincosdx
  simp only [h1, h2, x3_d_sincos_quadrant_spec, sub_add_cancel]

theorem x3_d_arg_polar (r t : ℝ) (hr : 0 < r) (h : t ∈ Set.Ioc (-Real.pi) Real.pi) : Complex.arg ⟨r * Real.cos t, r * Real.sin t⟩ = t := by
  have : (⟨r * Real.cos t, r * Real.sin t⟩ : ℂ) = r * (Complex.cos t + Complex.sin t * Complex.I) := by
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  rw [this, Complex.arg_mul_cos_add_sin_mul_I hr h]

theorem x3_d_atan2dx_eq (y x : ℝ) (h : x ≠ 0 ∨ y ≠ 0) : atan2dx y x = Complex.arg ⟨x, y⟩ / (Real.pi / 180) := by
  have hp := Real.pi_pos
  obtain ⟨T, hT⟩ : ∃ T, T = Complex.arg ⟨x, y⟩ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = ‖(⟨x, y⟩ : ℂ)‖ := ⟨_, rfl⟩
  have nz : (⟨x, y⟩ : ℂ) ≠ 0 := by
    intro e
    have a := congrArg Complex.re e
    have b := congrArg Complex.im e
    simp only [Complex.zero_re, Complex.zero_im] at a b
    rcases h with h | h
    · exact h a
    · exact h b
  have n0 : 0 < n := by rw [hn]; exact norm_pos_iff.mpr nz
  have hx : x = n * Real.cos T := by rw [hT, Complex.cos_arg nz, hn]; field_simp
  have hy : y = n * Real.sin T := by rw [hT, Complex.sin_arg, hn]; field_simp
  have t0 : -Real.pi < T := hT ▸ Complex.neg_pi_lt_arg _
  have t1 : T ≤ Real.pi := hT ▸ Complex.arg_le_pi _
  have tpos : 0 ≤ T ↔ 0 ≤ y := by rw [hT]; exact Complex.arg_nonneg_iff
  have ofcs (u v t : ℝ) (h0 : -Real.pi < t) (h1 : t ≤ Real.pi) (hu : u = n * Real.cos t) (hv : v = n * Real.sin t) :
      Complex.arg ⟨u, v⟩ = t := by rw [hu, hv]; exact x3_d_arg_polar n t n0 ⟨h0, h1⟩
  have sg (a : ℝ) : Num.isSignNegative a = true ↔ a < 0 := by show decide (a < 0) = true ↔ _; simp
  have half (v : ℝ) : (if v < 0 then -|(180 : ℝ)| else |180|) = if v < 0 then -180 else 180 := by norm_num
  rw [← hT]
  simp only [atan2dx, id_run, id_pure, num_abs, num_gt, sg, num_neg, num_atan2, num_div, num_mul, num_sub, num_add, num_copysign, DEGREE, HD, QD, num_pi,
    show (180.0 : ℝ) = 180 by norm_num, show (90.0 : ℝ) = 90 by norm_num, half]
  by_cases a : |x| < |y| <;> by_cases b : y < 0
  · have ty : ¬ 0 ≤ T := by rw [tpos]; exact not_le.mpr b
    simp only [a, b, ite_true, show (2 : ℤ) + 1 = 3 by norm_num]
    rw [ofcs (-y) x (T + Real.pi / 2) (by linarith) (by linarith [not_le.mp ty]) (by rw [Real.cos_add_pi_div_two, hy]; ring)
      (by rw [Real.sin_add_pi_div_two, hx])]
    field_simp; ring
  · have ty : 0 ≤ T := by rw [tpos]; exact not_lt.mp b
    simp only [a, b, ite_true, ite_false]
    rw [ofcs y x (Real.pi / 2 - T) (by linarith) (by linarith) (by rw [Real.cos_pi_div_two_sub, hy]) (by rw [Real.sin_pi_div_two_sub, hx])]
    field_simp; ring
  all_goals by_cases c : x < 0
  · have ty : ¬ 0 ≤ T := by rw [tpos]; exact not_le.mpr b
    simp only [a, b, c, ite_true, ite_false, show (0 : ℤ) + 1 = 1 by norm_num]
    rw [ofcs (-x) y (-Real.pi - T) (by linarith [not_le.mp ty]) (by linarith)
      (by rw [show -Real.pi - T = -(T + Real.pi) by ring, Real.cos_neg, Real.cos_add_pi, hx]; ring)
      (by rw [show -Real.pi - T = -(T + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi, hy]; ring)]
    field_simp; ring
  · simp only [a, c, ite_false, ← hT]
  · have ty : 0 ≤ T := by rw [tpos]; exact not_lt.mp b
    simp only [a, b, c, ite_true, ite_false, show (0 : ℤ) + 1 = 1 by norm_num]
    rw [ofcs (-x) y (Real.pi - T) (by linarith) (by linarith) (by rw [Real.cos_pi_sub, hx]; ring) (by rw [Real.sin_pi_sub, hy])]
    field_simp; ring
  · simp only [a, c, ite_false, ← hT]

/-! ## The line -/

/-- The cosine and the sine of the reduced latitude, for a latitude in degrees and `f1 = 1 - f`; `a` times the cosine is the
radius of the parallel. -/
def cosReduced (f1 lat : ℝ) : ℝ :=
  cos (lat * (π / 180)) / √(cos (lat * (π / 180)) ^ 2 + (f1 * sin (lat * (π / 180))) ^ 2)
def sinReduced (f1 lat : ℝ) : ℝ :=
  f1 * sin (lat * (π / 180)) / √(cos (lat * (π / 180)) ^ 2 + (f1 * sin (lat * (π / 180))) ^ 2)

theorem x3_d_lat_fix (x : ℝ) (h : |x| ≤ 90) : lat_fix x = x := by
  have q : (QD : ℝ) = 90 := by simp [QD]; norm_num
  simp only [lat_fix, q, num_abs, num_gt]
  exact ite_eq_right (not_lt.mpr h)

theorem x3_d_reduced_one {f1 lat : ℝ} (hf : f1 ≠ 0) : cosReduced f1 lat ^ 2 + sinReduced f1 lat ^ 2 = 1 := by
  unfold cosReduced sinReduced
  have pos : 0 < cos (lat * (π / 180)) ^ 2 + (f1 * sin (lat * (π / 180))) ^ 2 := by
    by_cases h : cos (lat * (π / 180)) = 0
    · have : sin (lat * (π / 180)) ^ 2 = 1 := by have := sin_sq_add_cos_sq (lat * (π / 180)); rw [h] at this; linarith
      rw [h, mul_pow, this]
      positivity
    · positivity
  rw [div_pow, div_pow, sq_sqrt pos.le, ← add_div, div_self pos.ne']

theorem x3_d_atan (y x : ℝ) (h : x ≠ 0 ∨ y ≠ 0) : cos (atan2dx y x * (π / 180)) = x / √(x ^ 2 + y ^ 2) ∧
    sin (atan2dx y x * (π / 180)) = y / √(x ^ 2 + y ^ 2) := by
  have hp : π / 180 ≠ 0 := by positivity
  have nz : (⟨x, y⟩ : ℂ) ≠ 0 := by
    intro e
    rcases h with h | h
    · exact h (congrArg Complex.re e)
    · exact h (congrArg Complex.im e)
  rw [x3_d_atan2dx_eq y x h, div_mul_cancel₀ _ hp, Complex.cos_arg nz, Complex.sin_arg, Complex.norm_eq_sqrt_sq_add_sq]
  exact ⟨rfl, rfl⟩

/-- `calp0 ssig1` and `calp0 csig1`, for the unit vector `(cb, sb)` of the start. -/
theorem x3_d_node {cb sb ca sa : ℝ} (hb : cb ^ 2 + sb ^ 2 = 1) (ha : sa ^ 2 + ca ^ 2 = 1) (c0 : 0 < cb) (cs : ℝ)
    (hcs : cs = if ¬ sb = 0 ∨ ¬ ca = 0 then cb * ca else 1) :
    √(ca ^ 2 + (sa * sb) ^ 2) * (norm2 sb cs).1 = sb ∧ √(ca ^ 2 + (sa * sb) ^ 2) * (norm2 sb cs).2 = cb * ca := by
  by_cases d : ¬ sb = 0 ∨ ¬ ca = 0
  · rw [ite_eq_left d] at hcs
    have key : ca ^ 2 + (sa * sb) ^ 2 = sb ^ 2 + cs ^ 2 := by
      rw [hcs]; linear_combination sb ^ 2 * ha - ca ^ 2 * hb
    have pos : 0 < sb ^ 2 + cs ^ 2 := by
      rcases d with d | d
      · positivity
      · have : cs ≠ 0 := by rw [hcs]; exact mul_ne_zero c0.ne' d
        positivity
    have r := sqrt_pos.mpr pos
    rw [key]
    simp only [norm2, id_run, id_pure, num_hypot, num_div]
    exact ⟨mul_div_cancel₀ _ r.ne', by rw [mul_div_cancel₀ _ r.ne', hcs]⟩
  · rw [not_or, not_not, not_not] at d
    rw [d.1, d.2]
    simp

/-! ## Polynomials in `e`, `c`, `n` with rational coefficients, computed by the kernel -/

abbrev Mono := ℚ × ℕ × ℕ × ℕ

def ev (e c n : ℝ) : List Mono → ℝ
  | [] => 0
  | (q, i, j, k) :: t => (q : ℝ) * e ^ i * c ^ j * n ^ k + ev e c n t

def merge : ℕ → List Mono → List Mono → List Mono
  | 0, A, B => A ++ B
  | _ + 1, [], B => B
  | _ + 1, A, [] => A
  | m + 1, (q, i, j, k) :: A, (r, u, v, w) :: B =>
    bif Nat.beq i u && Nat.beq j v && Nat.beq k w then (q + r, i, j, k) :: merge m A B
    else bif Nat.blt (4096 * i + 64 * j + k) (4096 * u + 64 * v + w) then (q, i, j, k) :: merge m A ((r, u, v, w) :: B)
    else (r, u, v, w) :: merge m ((q, i, j, k) :: A) B

def scale (q : ℚ) (i j k : ℕ) : List Mono → List Mono
  | [] => []
  | (r, u, v, w) :: B => (q * r, i + u, j + v, k + w) :: scale q i j k B

def times : List Mono → List Mono → List Mono
  | [], _ => []
  | (q, i, j, k) :: A, B => merge 5000 (scale q i j k B) (times A B)

def plus (A B : List Mono) : List Mono := merge 5000 A B

theorem x3_p_append (e c n : ℝ) (A B : List Mono) : ev e c n (A ++ B) = ev e c n A + ev e c n B := by
  induction A with
  | nil => simp [ev]
  | cons a A ih => obtain ⟨q, i, j, k⟩ := a; simp only [List.cons_append, ev, ih]; ring

theorem x3_p_merge (e c n : ℝ) : ∀ (m : ℕ) (A B : List Mono), ev e c n (merge m A B) = ev e c n A + ev e c n B
  | 0, A, B => by simp only [merge]; exact x3_p_append e c n A B
  | m + 1, [], B => by simp [merge, ev]
  | m + 1, a :: A, [] => by simp [merge, ev]
  | m + 1, (q, i, j, k) :: A, (r, u, v, w) :: B => by
    simp only [merge]
    cases h : (Nat.beq i u && Nat.beq j v && Nat.beq k w) with
    | true =>
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      subst h1 h2 h3
      simp only [Bool.cond_true, ev, x3_p_merge e c n m]; push_cast; ring
    | false =>
      cases Nat.blt (4096 * i + 64 * j + k) (4096 * u + 64 * v + w) with
      | true => simp only [Bool.cond_true, Bool.cond_false, ev, x3_p_merge e c n m]; ring
      | false => simp only [Bool.cond_false, ev, x3_p_merge e c n m]; ring

theorem x3_p_scale (e c n : ℝ) (q : ℚ) (i j k : ℕ) (B : List Mono) :
    ev e c n (scale q i j k B) = q * e ^ i * c ^ j * n ^ k * ev e c n B := by
  induction B with
  | nil => simp [scale, ev]
  | cons b B ih => obtain ⟨r, u, v, w⟩ := b; simp only [scale, ev, ih]; push_cast; ring

theorem x3_p_times (e c n : ℝ) (A B : List Mono) : ev e c n (times A B) = ev e c n A * ev e c n B := by
  induction A with
  | nil => simp [times, ev]
  | cons a A ih => obtain ⟨q, i, j, k⟩ := a; simp only [times, ev, x3_p_merge, x3_p_scale, ih]; ring

theorem x3_p_plus (e c n : ℝ) (A B : List Mono) : ev e c n (plus A B) = ev e c n A + ev e c n B := x3_p_merge e c n _ A B

/-- Every term has the order `m` or more in `e` and `n`, and the sum of the sizes at `1/100` is at most `K`. -/
def small (m : ℕ) (K : ℚ) (A : List Mono) : Bool :=
  A.all (fun a => Nat.ble m (a.2.1 + a.2.2.2) || decide (a.1 = 0)) &&
    decide (A.foldr (fun a s => |a.1| * (1 / 100) ^ (a.2.1 + a.2.2.2 - m) + s) 0 ≤ K)

theorem x3_p_small {e c n x : ℝ} (he : |e| ≤ x) (hn : |n| ≤ x) (hx : x ≤ 1 / 100) (hc : |c| ≤ 1) (m : ℕ) (K : ℚ) (A : List Mono)
    (h : small m K A = true) : |ev e c n A| ≤ K * x ^ m := by
  have x0 : 0 ≤ x := (abs_nonneg e).trans he
  simp only [small, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have key : |ev e c n A| ≤ ((A.foldr (fun a s => |a.1| * (1 / 100) ^ (a.2.1 + a.2.2.2 - m) + s) 0 : ℚ) : ℝ) * x ^ m := by
    clear h2
    induction A with
    | nil => simp [ev]
    | cons a A ih =>
      obtain ⟨q, i, j, k⟩ := a
      have rest := ih (fun a ha => h1 a (by simp [ha]))
      simp only [ev, List.foldr_cons]
      push_cast at rest ⊢
      have t : |(q : ℝ) * e ^ i * c ^ j * n ^ k| ≤ |(q : ℝ)| * (1 / 100) ^ (i + k - m) * x ^ m := by
        have low := h1 (q, i, j, k) (by simp)
        rw [Bool.or_eq_true, decide_eq_true_eq] at low
        rcases low with low | low
        swap
        · simp only at low; rw [low]; simp
        replace low : m ≤ i + k := Nat.le_of_ble_eq_true low
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
        calc |(q : ℝ)| * |e| ^ i * |c| ^ j * |n| ^ k ≤ |(q : ℝ)| * x ^ i * 1 ^ j * x ^ k := by gcongr
          _ = |(q : ℝ)| * (x ^ (i + k - m) * x ^ m) := by
            rw [← pow_add, Nat.sub_add_cancel low, one_pow, pow_add]; ring
          _ ≤ |(q : ℝ)| * ((1 / 100) ^ (i + k - m) * x ^ m) := by gcongr
          _ = _ := by ring
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add t rest
        _ = _ := by ring
  exact key.trans (by gcongr)

/-! ## The series of the program as such polynomials -/

def one : List Mono := [(1, 0, 0, 0)]
def chebT : ℕ → List Mono
  | 0 => one
  | 1 => [(1, 0, 1, 0)]
  | l + 2 => plus (scale 2 0 1 0 (chebT (l + 1))) (scale (-1) 0 0 0 (chebT l))
def chebU : ℕ → List Mono
  | 0 => one
  | 1 => [(2, 0, 1, 0)]
  | l + 2 => plus (scale 2 0 1 0 (chebU (l + 1))) (scale (-1) 0 0 0 (chebU l))
def c1 : ℕ → List Mono
  | 1 => [(-1 / 2, 1, 0, 0), (3 / 16, 3, 0, 0), (-1 / 32, 5, 0, 0)]
  | 2 => [(-1 / 16, 2, 0, 0), (1 / 32, 4, 0, 0), (-9 / 2048, 6, 0, 0)]
  | 3 => [(-1 / 48, 3, 0, 0), (3 / 256, 5, 0, 0)]
  | 4 => [(-5 / 512, 4, 0, 0), (3 / 512, 6, 0, 0)]
  | 5 => [(-7 / 1280, 5, 0, 0)]
  | 6 => [(-7 / 2048, 6, 0, 0)]
  | _ => []
def c1p : ℕ → List Mono
  | 1 => [(1 / 2, 1, 0, 0), (-9 / 32, 3, 0, 0), (205 / 1536, 5, 0, 0)]
  | 2 => [(5 / 16, 2, 0, 0), (-37 / 96, 4, 0, 0), (1335 / 4096, 6, 0, 0)]
  | 3 => [(29 / 96, 3, 0, 0), (-75 / 128, 5, 0, 0)]
  | 4 => [(539 / 1536, 4, 0, 0), (-2391 / 2560, 6, 0, 0)]
  | 5 => [(3467 / 7680, 5, 0, 0)]
  | 6 => [(38081 / 61440, 6, 0, 0)]
  | _ => []
def a1p : List Mono := [(1, 0, 0, 0), (1 / 4, 2, 0, 0), (1 / 64, 4, 0, 0), (1 / 256, 6, 0, 0)]

/-- `(1 - e) A1 (1 + 2 C11 cos x + 4 C12 cos 2x + ..)`. -/
def speedP : List Mono := times a1p (plus one ((List.range 6).foldr (fun l A => plus (scale (2 * ((l + 1 : ℕ) : ℚ)) 0 0 0
  (times (c1 (l + 1)) (chebT (l + 1)))) A) []))
/-- Its square, less `1 - 2 e cos x + e^2`. -/
def speedGap : List Mono := plus (times speedP speedP) [(-1, 0, 0, 0), (2, 1, 1, 0), (-1, 2, 0, 0)]

theorem x3_p_speed : small 7 19 speedGap = true := by decide +kernel

/-- The reverted series, divided by `sin x / 2`. -/
def back : List Mono := (List.range 6).foldr (fun l A => plus (scale 2 0 0 0 (times (c1p (l + 1)) (chebU l))) A) []
def sin2 : List Mono := [(1, 0, 0, 0), (-1, 0, 2, 0)]
def power (A : List Mono) : ℕ → List Mono
  | 0 => one
  | m + 1 => times A (power A m)
def taylorCos (l : ℕ) : ℕ → List Mono
  | 0 => []
  | m + 1 => bif Nat.beq (m % 2) 0 then
      plus (scale ((-1) ^ (m / 2) * l ^ m / m.factorial) 0 0 0 (times (power sin2 (m / 2)) (power back m))) (taylorCos l m)
    else taylorCos l m
def taylorSin (l : ℕ) : ℕ → List Mono
  | 0 => []
  | m + 1 => bif Nat.beq (m % 2) 1 then
      plus (scale ((-1) ^ (m / 2) * l ^ m / m.factorial) 0 0 0 (times (power sin2 (m / 2)) (power back m))) (taylorSin l m)
    else taylorSin l m
def backGap : List Mono := plus (scale (1 / 2) 0 0 0 back) ((List.range 6).foldr (fun l A => plus (times (c1 (l + 1))
  (plus (times (chebU l) (taylorCos (l + 1) (6 - l))) (times (chebT (l + 1)) (taylorSin (l + 1) (6 - l))))) A) [])

theorem x3_p_back : small 7 198 backGap = true := by decide +kernel
theorem x3_p_back_size : small 1 (102 / 100) back = true := by decide +kernel

theorem x3_p_centre : small 1 (102 / 100) (plus speedP [(-1, 0, 0, 0)]) = true := by decide +kernel

theorem x3_p_cheb (e n x : ℝ) : ∀ l : ℕ, ev e (cos x) n (chebT l) = cos (l * x) ∧ ev e (cos x) n (chebT (l + 1)) = cos ((l + 1 : ℕ) * x) ∧
    sin x * ev e (cos x) n (chebU l) = sin ((l + 1 : ℕ) * x) ∧ sin x * ev e (cos x) n (chebU (l + 1)) = sin ((l + 2 : ℕ) * x)
  | 0 => by
    simp only [chebT, chebU, one, ev]
    push_cast
    refine ⟨by simp, by simp, by simp, ?_⟩
    norm_num [sin_two_mul]; ring
  | l + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := x3_p_cheb e n x l
    refine ⟨h2, ?_, h4, ?_⟩
    · simp only [chebT, x3_p_plus, x3_p_scale, h1, h2]
      push_cast
      rw [show ((l : ℝ) + 1 + 1) * x = (l + 1) * x + x by ring, show (l : ℝ) * x = (l + 1) * x - x by ring, cos_add, cos_sub]
      ring
    · simp only [chebU, x3_p_plus, x3_p_scale]
      push_cast at h3 h4 ⊢
      rw [show ((l : ℝ) + 1 + 2) * x = (l + 2) * x + x by ring, sin_add]
      rw [show ((l : ℝ) + 1) * x = (l + 2) * x - x by ring, sin_sub] at h3
      linear_combination 2 * cos x * h4 - h3

theorem x3_p_T (e n x : ℝ) (l : ℕ) : ev e (cos x) n (chebT l) = cos (l * x) := (x3_p_cheb e n x l).1
theorem x3_p_U (e n x : ℝ) (l : ℕ) : sin x * ev e (cos x) n (chebU l) = sin ((l + 1 : ℕ) * x) := (x3_p_cheb e n x l).2.2.1

/-- The coefficients of the program. -/
def C1 (e : ℝ) (l : ℕ) : ℝ := ev e 0 0 (c1 l)
def C1p (e : ℝ) (l : ℕ) : ℝ := ev e 0 0 (c1p l)
def A1 (e : ℝ) : ℝ := (1 + e ^ 2 / 4 + e ^ 4 / 64 + e ^ 6 / 256) / (1 - e)

theorem x3_s_c1 (e c n : ℝ) (l : ℕ) : ev e c n (c1 l) = C1 e l ∧ ev e c n (c1p l) = C1p e l := by
  unfold C1 C1p
  rcases l with _ | _ | _ | _ | _ | _ | _ | l <;> simp [c1, c1p, ev]

/-- The sum of a series of sines, as `sin_series` does it. -/
def series (C : ℕ → ℝ) (t : ℝ) : ℝ := ∑ l ∈ Finset.range 6, C (l + 1) * sin (((l + 1 : ℕ) : ℝ) * (2 * t))

theorem x3_s_series_slope (C : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (series C) (∑ l ∈ Finset.range 6, C (l + 1) * (cos (((l + 1 : ℕ) : ℝ) * (2 * t)) * (((l + 1 : ℕ) : ℝ) * 2))) t := by
  unfold series
  refine HasDerivAt.fun_sum fun l _ => ?_
  have h := ((hasDerivAt_id t).const_mul 2).const_mul (((l + 1 : ℕ) : ℝ))
  simp only [id, mul_one] at h
  exact h.sin.const_mul (C (l + 1))

theorem x3_s_speed (e t : ℝ) : ev e (cos (2 * t)) 0 speedP =
    (1 + e ^ 2 / 4 + e ^ 4 / 64 + e ^ 6 / 256) *
      (1 + ∑ l ∈ Finset.range 6, C1 e (l + 1) * (cos (((l + 1 : ℕ) : ℝ) * (2 * t)) * (((l + 1 : ℕ) : ℝ) * 2))) := by
  simp only [speedP, List.range, List.range.loop, List.foldr, x3_p_times, x3_p_plus, x3_p_scale, x3_p_T, (x3_s_c1 _ _ _ _).1,
    Finset.sum_range_succ, Finset.sum_range_zero, a1p, one, ev]
  push_cast
  ring

/-- `1 - 2 e cos 2t + e^2`, the square of the true speed times `1 - e`. -/
def trueSq (e t : ℝ) : ℝ := 1 - 2 * e * cos (2 * t) + e ^ 2

theorem x3_s_rate {e x : ℝ} (he : |e| ≤ x) (hx : x ≤ 1 / 100) (t : ℝ) :
    |ev e (cos (2 * t)) 0 speedP - √(trueSq e t)| ≤ 10 * x ^ 7 := by
  have x0 : 0 ≤ x := (abs_nonneg e).trans he
  have z : |(0 : ℝ)| ≤ x := by simpa using x0
  have c := abs_cos_le_one (2 * t)
  have h1 := x3_p_small (n := 0) he z hx c 7 _ _ x3_p_speed
  have h2 := x3_p_small (n := 0) he z hx c 1 _ _ x3_p_centre
  simp only [speedGap, x3_p_plus, x3_p_times] at h1 h2
  simp only [ev] at h1 h2
  push_cast at h1 h2
  obtain ⟨p, hp⟩ : ∃ p, p = ev e (cos (2 * t)) 0 speedP := ⟨_, rfl⟩
  rw [← hp] at h1 h2 ⊢
  have p1 : 98 / 100 ≤ p := by have := (abs_le.mp h2).1; norm_num at this; linarith
  have q0 : 0 ≤ trueSq e t := by
    unfold trueSq
    have a := abs_le.mp he
    have b := abs_le.mp c
    nlinarith [abs_le.mp (show |e * cos (2 * t)| ≤ 1 / 100 by
      rw [abs_mul]; calc _ ≤ (1 / 100 : ℝ) * 1 := by gcongr; linarith
                         _ = _ := by ring)]
  have hq : √(trueSq e t) ^ 2 = trueSq e t := sq_sqrt q0
  have r0 := sqrt_nonneg (trueSq e t)
  have f : p * p + (-1 * e ^ 0 * cos (2 * t) ^ 0 * 0 ^ 0 + (2 * e ^ 1 * cos (2 * t) ^ 1 * 0 ^ 0 + (-1 * e ^ 2 * cos (2 * t) ^ 0 * 0 ^ 0 + 0))) =
      (p - √(trueSq e t)) * (p + √(trueSq e t)) := by
    rw [show (p - √(trueSq e t)) * (p + √(trueSq e t)) = p ^ 2 - √(trueSq e t) ^ 2 by ring, hq, trueSq]; ring
  rw [f] at h1
  have r1 : 98 / 100 ≤ √(trueSq e t) := by
    refine le_sqrt_of_sq_le ?_
    unfold trueSq
    have := abs_le.mp (show |e * cos (2 * t)| ≤ 1 / 100 by
      rw [abs_mul]; calc _ ≤ (1 / 100 : ℝ) * 1 := by gcongr; linarith
                         _ = _ := by ring)
    nlinarith [sq_nonneg e]
  have x7 : 0 ≤ x ^ 7 := by positivity
  rw [abs_mul, abs_of_pos (show 0 < p + √(trueSq e t) by linarith)] at h1
  have := mul_le_mul_of_nonneg_left (show 1.96 ≤ p + √(trueSq e t) by norm_num; linarith) (abs_nonneg (p - √(trueSq e t)))
  linarith

/-! ## The length -/

def third (k2 : ℝ) : ℝ := k2 / (2 * (1 + √(1 + k2)) + k2)

theorem x3_s_third {k2 : ℝ} (h : -1 < k2) (t : ℝ) : 0 < 1 - third k2 ∧
    √(1 + k2 * sin t ^ 2) = √(trueSq (third k2) t) / (1 - third k2) := by
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 + k2) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.mpr (by linarith)
  have r2 : r ^ 2 = 1 + k2 := by rw [hr]; exact sq_sqrt (by linarith)
  have k : k2 = r ^ 2 - 1 := by linarith
  have e : third k2 = (r - 1) / (r + 1) := by
    unfold third
    rw [← hr, k, show 2 * (1 + r) + (r ^ 2 - 1) = (r + 1) * (r + 1) by ring, show r ^ 2 - 1 = (r - 1) * (r + 1) by ring,
      mul_div_mul_right _ _ (by positivity)]
  have w : 1 - third k2 = 2 / (r + 1) := by rw [e]; field_simp; ring
  have pos : 0 < 1 - third k2 := by rw [w]; positivity
  refine ⟨pos, ?_⟩
  rw [show √(trueSq (third k2) t) / (1 - third k2) = √(trueSq (third k2) t / (1 - third k2) ^ 2) by
    rw [sqrt_div' _ (sq_nonneg _), sqrt_sq pos.le]]
  congr 1
  rw [eq_div_iff (pow_pos pos 2).ne', trueSq, cos_two_mul, cos_sq', w, e, k]
  field_simp
  ring

def seriesLength (e t : ℝ) : ℝ := A1 e * (t + series (C1 e) t)

theorem x3_s_length_slope (e t : ℝ) :
    HasDerivAt (seriesLength e) (ev e (cos (2 * t)) 0 speedP / (1 - e)) t := by
  have d := ((hasDerivAt_id t).fun_add (x3_s_series_slope (C1 e) t)).const_mul (A1 e)
  rw [x3_s_speed]
  refine d.congr_deriv ?_
  unfold A1
  ring

/-- The series of the program is the integral of `√(1 + k² sin²)`, the length counted in polar half-axes. -/
theorem x3_s_length {k2 x : ℝ} (h : -1 < k2) (he : |third k2| ≤ x) (hx : x ≤ 1 / 100) (t t' : ℝ) :
    |seriesLength (third k2) t' - seriesLength (third k2) t - ∫ u in t..t', √(1 + k2 * sin u ^ 2)| ≤ 11 * x ^ 7 * |t' - t| := by
  have cont : Continuous fun u => √(1 + k2 * sin u ^ 2) := by fun_prop
  have pos := (x3_s_third h 0).1
  have x0 : 0 ≤ x := (abs_nonneg _).trans he
  have d (u : ℝ) : HasDerivAt (fun u => seriesLength (third k2) u - ∫ w in t..u, √(1 + k2 * sin w ^ 2))
      (ev (third k2) (cos (2 * u)) 0 speedP / (1 - third k2) - √(1 + k2 * sin u ^ 2)) u :=
    (x3_s_length_slope _ u).fun_sub (cont.integral_hasStrictDerivAt t u).hasDerivAt
  have b (u : ℝ) : ‖ev (third k2) (cos (2 * u)) 0 speedP / (1 - third k2) - √(1 + k2 * sin u ^ 2)‖ ≤ 11 * x ^ 7 := by
    rw [(x3_s_third h u).2, ← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos pos, div_le_iff₀ pos]
    have := x3_s_rate he hx u
    have := (abs_le.mp he).2
    have x7 : 0 ≤ x ^ 7 := by positivity
    nlinarith
  have key := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (d u).hasDerivWithinAt) (fun u _ => b u) (Set.mem_univ t) (Set.mem_univ t')
  simp only [intervalIntegral.integral_same, sub_zero, Real.norm_eq_abs] at key
  rwa [show seriesLength (third k2) t' - seriesLength (third k2) t - ∫ u in t..t', √(1 + k2 * sin u ^ 2) =
    seriesLength (third k2) t' - (∫ u in t..t', √(1 + k2 * sin u ^ 2)) - seriesLength (third k2) t by ring]

/-! ## The reverted series -/

def taylorC (u : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (if m % 2 = 0 then (-1) ^ (m / 2) * u ^ m / m.factorial else 0) + taylorC u m
def taylorS (u : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (if m % 2 = 1 then (-1) ^ (m / 2) * u ^ m / m.factorial else 0) + taylorS u m

theorem x3_s_taylor_sum (u : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, (u * Complex.I) ^ j / (j.factorial : ℂ) = taylorC u m + taylorS u m * Complex.I := by
  induction m with
  | zero => simp [taylorC, taylorS]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [taylorC, taylorS]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
      rw [mul_pow, pow_mul Complex.I, Complex.I_sq]
      simp [h]; ring
    · obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
      rw [mul_pow, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq]
      simp [h, show (2 * j + 1) / 2 = j by omega]; ring

theorem x3_s_taylor {u : ℝ} (hu : |u| ≤ 1) {m : ℕ} (hm : 0 < m) : |cos u - taylorC u m| ≤ 2 * |u| ^ m ∧ |sin u - taylorS u m| ≤ 2 * |u| ^ m := by
  have nu : ‖(u : ℂ) * Complex.I‖ = |u| := by simp
  have b := Complex.exp_bound (x := u * Complex.I) (by rw [nu]; exact hu) hm
  rw [x3_s_taylor_sum, nu] at b
  have k : ((m.succ : ℝ) * ((m.factorial : ℝ) * m)⁻¹) ≤ 2 := by
    have f1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  have b' := b.trans (mul_le_mul_of_nonneg_left k (by positivity))
  rw [mul_comm _ (2 : ℝ)] at b'
  have re := (Complex.abs_re_le_norm _).trans b'
  have im := (Complex.abs_im_le_norm _).trans b'
  simp [Complex.exp_re, Complex.exp_im] at re im
  exact ⟨re, im⟩

theorem x3_s_power (e c n : ℝ) (A : List Mono) (m : ℕ) : ev e c n (power A m) = ev e c n A ^ m := by
  induction m with
  | zero => simp [power, one, ev]
  | succ m ih => rw [power, x3_p_times, ih, pow_succ]; ring

theorem x3_s_taylor_list (e n X : ℝ) (l m : ℕ) :
    ev e (cos X) n (taylorCos l m) = taylorC (l * (sin X * ev e (cos X) n back)) m ∧
      sin X * ev e (cos X) n (taylorSin l m) = taylorS (l * (sin X * ev e (cos X) n back)) m := by
  have s2 : ev e (cos X) n sin2 = sin X ^ 2 := by
    rw [sin_sq]; simp only [sin2, ev]; push_cast; ring
  induction m with
  | zero => simp [taylorCos, taylorSin, taylorC, taylorS, ev]
  | succ m ih =>
    obtain ⟨i1, i2⟩ := ih
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · obtain ⟨j, hj⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
      have b0 : Nat.beq (m % 2) 0 = true := by rw [h]; rfl
      have b1 : Nat.beq (m % 2) 1 = false := by rw [h]; rfl
      have p : sin X ^ m = (sin X ^ 2) ^ j := by rw [hj, pow_mul]
      have r1 : ¬ m % 2 = 1 := by omega
      simp only [taylorCos, taylorSin, taylorC, taylorS, b0, b1, Bool.cond_true, Bool.cond_false, i1, i2, x3_p_plus, x3_p_scale,
        x3_p_times, x3_s_power, s2, ite_eq_left h, ite_eq_right r1, zero_add, and_true, show m / 2 = j by omega, mul_pow, p]
      push_cast
      ring
    · obtain ⟨j, hj⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
      have b0 : Nat.beq (m % 2) 0 = false := by rw [h]; rfl
      have b1 : Nat.beq (m % 2) 1 = true := by rw [h]; rfl
      have p : sin X ^ m = (sin X ^ 2) ^ j * sin X := by rw [hj, pow_succ, pow_mul]
      have r0 : ¬ m % 2 = 0 := by omega
      simp only [taylorCos, taylorSin, taylorC, taylorS, b0, b1, Bool.cond_true, Bool.cond_false, i1, x3_p_plus, x3_p_scale,
        x3_p_times, x3_s_power, s2, ite_eq_left h, ite_eq_right r0, zero_add, true_and, show m / 2 = j by omega,
        mul_add, i2, mul_pow, p]
      push_cast
      ring

theorem x3_p_c1 : small 1 (51 / 100) (c1 1) = true ∧ small 2 (7 / 100) (c1 2) = true ∧ small 3 (3 / 100) (c1 3) = true ∧
    small 4 (1 / 100) (c1 4) = true ∧ small 5 (1 / 100) (c1 5) = true ∧ small 6 (1 / 100) (c1 6) = true := by decide +kernel

theorem x3_s_back_eq (e t : ℝ) : 2 * series (C1p e) t = sin (2 * t) * ev e (cos (2 * t)) 0 back := by
  simp only [back, List.range, List.range.loop, List.foldr, x3_p_times, x3_p_plus, x3_p_scale, (x3_s_c1 _ _ _ _).2, series,
    Finset.sum_range_succ, Finset.sum_range_zero, ev, ← x3_p_U e 0 (2 * t)]
  push_cast
  ring

/-- The two series of the program undo each other, to the seventh order. -/
theorem x3_s_back {e x : ℝ} (he : |e| ≤ x) (hx : x ≤ 1 / 100) (t : ℝ) :
    |t + series (C1p e) t + series (C1 e) (t + series (C1p e) t) - t| ≤ 230 * x ^ 7 := by
  have x0 : 0 ≤ x := (abs_nonneg e).trans he
  have z : |(0 : ℝ)| ≤ x := by simpa using x0
  have c := abs_cos_le_one (2 * t)
  have h1 := x3_p_small (n := 0) he z hx c 7 _ _ x3_p_back
  have h2 := x3_p_small (n := 0) he z hx c 1 _ _ x3_p_back_size
  have hb := x3_s_back_eq e t
  obtain ⟨X, hX⟩ : ∃ X, X = 2 * t := ⟨_, rfl⟩
  rw [← hX] at h1 h2 hb c
  obtain ⟨d, hd⟩ : ∃ d, d = sin X * ev e (cos X) 0 back := ⟨_, rfl⟩
  have d1 : |d| ≤ 102 / 100 * x := by
    rw [hd, abs_mul]
    push_cast at h2
    calc _ ≤ 1 * (102 / 100 * x ^ 1) := by gcongr; exact abs_sin_le_one X
      _ = _ := by ring
  have arg : 2 * (t + series (C1p e) t) = X + d := by rw [mul_add, hb, ← hX, hd]
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun l => C1 e (l + 1) *
        (sin ((l + 1 : ℕ) * X) * (cos ((l + 1 : ℕ) * d) - taylorC ((l + 1 : ℕ) * d) (6 - l)) +
          cos ((l + 1 : ℕ) * X) * (sin ((l + 1 : ℕ) * d) - taylorS ((l + 1 : ℕ) * d) (6 - l))) := ⟨_, rfl⟩
  have main : t + series (C1p e) t + series (C1 e) (t + series (C1p e) t) - t =
      sin X * ev e (cos X) 0 backGap + ∑ l ∈ Finset.range 6, g l := by
    rw [hg]
    have tl := fun l m => x3_s_taylor_list e 0 X l m
    simp only [← hd] at tl
    have g' : sin X * ev e (cos X) 0 backGap = d / 2 + ∑ l ∈ Finset.range 6, C1 e (l + 1) *
        (sin ((l + 1 : ℕ) * X) * taylorC ((l + 1 : ℕ) * d) (6 - l) + cos ((l + 1 : ℕ) * X) * taylorS ((l + 1 : ℕ) * d) (6 - l)) := by
      have one (l : ℕ) : sin X * ev e (cos X) 0 (times (c1 (l + 1)) (plus (times (chebU l) (taylorCos (l + 1) (6 - l)))
          (times (chebT (l + 1)) (taylorSin (l + 1) (6 - l))))) = C1 e (l + 1) *
          (sin ((l + 1 : ℕ) * X) * taylorC ((l + 1 : ℕ) * d) (6 - l) + cos ((l + 1 : ℕ) * X) * taylorS ((l + 1 : ℕ) * d) (6 - l)) := by
        rw [x3_p_times, x3_p_plus, x3_p_times, x3_p_times, (x3_s_c1 _ _ _ _).1, ← x3_p_U e 0 X, ← x3_p_T e 0 X, ← (tl _ _).1,
          ← (tl _ _).2]
        ring
      have sum (L : List ℕ) (A : ℕ → List Mono) : sin X * ev e (cos X) 0 (L.foldr (fun l B => plus (A l) B) []) =
          (L.map fun l => sin X * ev e (cos X) 0 (A l)).sum := by
        induction L with
        | nil => simp [ev]
        | cons a L ih => rw [List.foldr_cons, x3_p_plus, mul_add, ih, List.map_cons, List.sum_cons]
      rw [backGap, x3_p_plus, mul_add, sum, x3_p_scale]
      simp only [one]
      rw [Finset.sum_range]
      rw [show d / 2 = sin X * (((1 / 2 : ℚ) : ℝ) * e ^ 0 * cos X ^ 0 * 0 ^ 0 * ev e (cos X) 0 back) by rw [hd]; push_cast; ring]
      congr 1
    rw [g', add_assoc (d / 2), ← Finset.sum_add_distrib, show series (C1 e) (t + series (C1p e) t) = ∑ l ∈ Finset.range 6, C1 e (l + 1) *
      sin (((l + 1 : ℕ) : ℝ) * (X + d)) by rw [← arg]; rfl]
    have : series (C1p e) t = d / 2 := by linarith
    rw [this, show t + d / 2 + (∑ l ∈ Finset.range 6, C1 e (l + 1) * sin (((l + 1 : ℕ) : ℝ) * (X + d))) - t =
      d / 2 + ∑ l ∈ Finset.range 6, C1 e (l + 1) * sin (((l + 1 : ℕ) : ℝ) * (X + d)) by ring]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_add _ X d, sin_add]
    ring
  have term (l : ℕ) (hl : l < 6) (K : ℚ) (h : small (l + 1) K (c1 (l + 1)) = true) (D : ℝ)
      (hD : (K : ℝ) * (4 * (((l + 1 : ℕ) : ℝ) * (102 / 100)) ^ (6 - l)) ≤ D) :
      |g l| ≤ D * x ^ 7 := by
    simp only [hg]
    have a := x3_p_small (c := 0) (n := 0) he z hx (by simp) _ _ _ h
    change |C1 e (l + 1)| ≤ _ at a
    have l6 : ((l + 1 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast hl
    have u : |((l + 1 : ℕ) : ℝ) * d| ≤ ((l + 1 : ℕ) : ℝ) * (102 / 100) * x := by
      rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc]; gcongr
    have u1 : |((l + 1 : ℕ) : ℝ) * d| ≤ 1 := by
      refine u.trans ?_
      calc _ ≤ 6 * (102 / 100) * (1 / 100 : ℝ) := by gcongr
        _ ≤ 1 := by norm_num
    obtain ⟨t1, t2⟩ := x3_s_taylor u1 (m := 6 - l) (by omega)
    have p : |((l + 1 : ℕ) : ℝ) * d| ^ (6 - l) ≤ (((l + 1 : ℕ) : ℝ) * (102 / 100) * x) ^ (6 - l) := by gcongr
    have K0 : (0 : ℝ) ≤ K * x ^ (l + 1) := (abs_nonneg _).trans a
    rw [abs_mul]
    calc _ ≤ (K * x ^ (l + 1)) * (1 * (2 * |((l + 1 : ℕ) : ℝ) * d| ^ (6 - l)) + 1 * (2 * |((l + 1 : ℕ) : ℝ) * d| ^ (6 - l))) := by
          refine mul_le_mul a ((abs_add_le _ _).trans ?_) (abs_nonneg _) K0
          rw [abs_mul, abs_mul]
          gcongr
          · exact abs_sin_le_one _
          · exact abs_cos_le_one _
      _ ≤ (K * x ^ (l + 1)) * (4 * (((l + 1 : ℕ) : ℝ) * (102 / 100) * x) ^ (6 - l)) := by
          refine mul_le_mul_of_nonneg_left ?_ K0; linarith
      _ = (K : ℝ) * (4 * (((l + 1 : ℕ) : ℝ) * (102 / 100)) ^ (6 - l)) * (x ^ (l + 1) * x ^ (6 - l)) := by rw [mul_pow _ x]; ring
      _ = (K : ℝ) * (4 * (((l + 1 : ℕ) : ℝ) * (102 / 100)) ^ (6 - l)) * x ^ 7 := by
          rw [← pow_add, show l + 1 + (6 - l) = 7 by omega]
      _ ≤ _ := by gcongr
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := x3_p_c1
  have t1 := term 0 (by norm_num) _ k1 2.4 (by norm_num)
  have t2 := term 1 (by norm_num) _ k2 10 (by norm_num)
  have t3 := term 2 (by norm_num) _ k3 10.6 (by norm_num)
  have t4 := term 3 (by norm_num) _ k4 2.8 (by norm_num)
  have t5 := term 4 (by norm_num) _ k5 1.1 (by norm_num)
  have t6 := term 5 (by norm_num) _ k6 0.3 (by norm_num)
  have t0 : |sin X * ev e (cos X) 0 backGap| ≤ 198 * x ^ 7 := by
    rw [abs_mul]
    push_cast at h1
    calc _ ≤ 1 * (198 * x ^ 7) := by gcongr; exact abs_sin_le_one X
      _ = _ := by ring
  have x7 : 0 ≤ x ^ 7 := by positivity
  rw [main]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [abs_le] at t0 t1 t2 t3 t4 t5 t6 ⊢
  norm_num at t1 t2 t3 t4 t5 t6
  constructor <;> linarith [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2]

/-! ## The program's coefficients -/

/-- The state of `sin_series` and `cos_series`: what is summed so far, folded in two terms. -/
def x3_r_Folded (c : Array ℝ) (f : ℤ → ℝ) (total : ℝ) (o : ℤ) (index : ℤ) (y0 y1 : ℝ) : Prop :=
  total = (∑ i ∈ Finset.range (index - o).toNat, Rs.idx c (i + o) * f (i + o)) + y0 * f index - y1 * f (index - 1)

theorem x3_r_Folded.step {c : Array ℝ} {f : ℤ → ℝ} {total : ℝ} {o index : ℤ} {y0 y1 ar : ℝ} (h : x3_r_Folded c f total o index y0 y1) (hi : o < index)
    (hrec : ∀ i, f i = ar * f (i - 1) - f (i - 2)) : x3_r_Folded c f total o (index - 1) (ar * y0 - y1 + Rs.idx c (index - 1)) y0 := by
  unfold x3_r_Folded at *
  have e : (index - o).toNat = (index - 1 - o).toNat + 1 := by omega
  rw [h, e, Finset.sum_range_succ, show (((index - 1 - o).toNat : ℕ) : ℤ) + o = index - 1 by omega, hrec index,
    show index - 1 - 1 = index - 2 by ring]
  ring

theorem x3_r_Folded.loop {c : Array ℝ} {f : ℤ → ℝ} {total : ℝ} {o index : ℤ} {y0 y1 ar : ℝ} (h : x3_r_Folded c f total o index y0 y1) (m : ℤ)
    (hm : 0 ≤ m) (hi : index = o + 2 * m) (hrec : ∀ i, f i = ar * f (i - 1) - f (i - 2)) :
    ∀ s, Id.run (forIn (Rs.rangeI 0 m) (index, y0, y1) fun _ s => (pure (ForInStep.yield
      (s.1 - 1 - 1, ar * (ar * s.2.1 - s.2.2 + Rs.idx c (s.1 - 1)) - s.2.1 + Rs.idx c (s.1 - 1 - 1), ar * s.2.1 - s.2.2 + Rs.idx c (s.1 - 1))) :
        Id (ForInStep (ℤ × ℝ × ℝ)))) = s → s.2.1 * f o - s.2.2 * f (o - 1) = total := by
  rintro s hs
  obtain ⟨g, hg⟩ : ∃ g : ℤ → (ℤ × ℝ × ℝ) → Id (ForInStep (ℤ × ℝ × ℝ)), g = fun _ s => (pure (ForInStep.yield
      (s.1 - 1 - 1, ar * (ar * s.2.1 - s.2.2 + Rs.idx c (s.1 - 1)) - s.2.1 + Rs.idx c (s.1 - 1 - 1), ar * s.2.1 - s.2.2 + Rs.idx c (s.1 - 1)))) := ⟨_, rfl⟩
  rw [← hg] at hs
  obtain ⟨P, hP⟩ : ∃ P : ℤ → (ℤ × ℝ × ℝ) → Prop, ∀ k i a b, P k (i, a, b) ↔ i = o + 2 * (m - k) ∧ x3_r_Folded c f total o i a b :=
    ⟨fun k s => s.1 = o + 2 * (m - k) ∧ x3_r_Folded c f total o s.1 s.2.1 s.2.2, fun _ _ _ _ => Iff.rfl⟩
  have key := range_inv 0 m hm (index, y0, y1) g P (P m) ((hP _ _ _ _).mpr ⟨by omega, h⟩) (fun _ h => h) (by
    rintro k ⟨i, a, b⟩ k0 k1 hs
    obtain ⟨h1, h2⟩ := (hP _ _ _ _).mp hs
    refine Or.inr ⟨_, by rw [hg]; rfl, (hP _ _ _ _).mpr ⟨by omega, ?_⟩⟩
    exact (h2.step (ar := ar) (by omega) hrec).step (by omega) hrec)
  rw [hs] at key
  obtain ⟨i, a, b⟩ := s
  obtain ⟨h1, h2⟩ := (hP _ _ _ _).mp key
  rw [sub_self, mul_zero, add_zero] at h1
  subst h1
  unfold x3_r_Folded at h2
  rw [sub_self] at h2
  simp only [Int.toNat_zero, Finset.range_zero, Finset.sum_empty, zero_add] at h2
  exact h2.symm

theorem x3_r_odd_bit (n : ℕ) : Rs.bitAnd (n : ℤ) 1 = ((n % 2 : ℕ) : ℤ) := by
  have := Nat.and_two_pow_sub_one_eq_mod n 1
  unfold Rs.bitAnd
  norm_num at this ⊢

/-- `sin_series` is `∑ cᵢ sin(2iθ)` for `i` from 1 to `n`. -/
theorem x3_r_sin_series_eq (θ : ℝ) (c : Array ℝ) (n : ℕ) :
    sin_series (Real.sin θ) (Real.cos θ) c n = ∑ i ∈ Finset.range n, Rs.idx c ((i : ℤ) + 1) * Real.sin (2 * (((i : ℤ) + 1 : ℤ) : ℝ) * θ) := by
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℝ, f = fun i : ℤ => Real.sin (2 * (i : ℝ) * θ) := ⟨_, rfl⟩
  obtain ⟨ar, har⟩ : ∃ ar, ar = 2 * (Real.cos θ - Real.sin θ) * (Real.cos θ + Real.sin θ) := ⟨_, rfl⟩
  have hrec : ∀ i, f i = ar * f (i - 1) - f (i - 2) := by
    intro i
    have a2 : ar = 2 * Real.cos (2 * θ) := by rw [har, Real.cos_two_mul']; ring
    simp only [hf, a2]
    obtain ⟨g, hg⟩ : ∃ g, g = 2 * ((i : ℝ) - 1) * θ := ⟨_, rfl⟩
    push_cast
    rw [show 2 * (i : ℝ) * θ = g + 2 * θ by rw [hg]; ring, show 2 * ((i : ℝ) - 2) * θ = g - 2 * θ by rw [hg]; ring, ← hg,
      Real.sin_add, Real.sin_sub]
    ring
  obtain ⟨total, ht⟩ : ∃ t, t = ∑ i ∈ Finset.range n, Rs.idx c ((i : ℤ) + 1) * f ((i : ℤ) + 1) := ⟨_, rfl⟩
  have start : x3_r_Folded c f total 1 (n + 1) 0 0 := by unfold x3_r_Folded; simp [ht]
  have fin (a b : ℝ) (h : a * f 1 - b * f (1 - 1) = total) : 2 * Real.sin θ * Real.cos θ * a = total := by
    rw [← h]; simp only [hf]; push_cast; rw [show 2 * 1 * θ = 2 * θ by ring, Real.sin_two_mul]; simp; ring
  have goal : total = ∑ i ∈ Finset.range n, Rs.idx c ((i : ℤ) + 1) * Real.sin (2 * (((i : ℤ) + 1 : ℤ) : ℝ) * θ) := by rw [ht, hf]
  rw [← goal]
  unfold sin_series
  simp only [num_add, num_sub, num_mul, show (2.0 : ℝ) = 2 by norm_num, zero_lit, id_bind, x3_r_odd_bit, ← har]
  have d : Int.tdiv (n : ℤ) 2 = ((n / 2 : ℕ) : ℤ) := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl
  split_ifs with h
  · have st := start.step (ar := ar) (by omega) hrec
    simp only [mul_zero, sub_zero, zero_add] at st
    exact fin _ _ (st.loop _ (by omega) (by omega) hrec _ rfl)
  · exact fin _ _ (start.loop _ (by omega) (by omega) hrec _ rfl)

theorem x3_r_geod_sq' (x : ℝ) : Gen.geodesic.sq x = x ^ 2 := by simp [Gen.geodesic.sq]; ring

/-- `p₀ xⁿ + p₁ xⁿ⁻¹ + .. + pₙ`. -/
def x3_r_hornerSum (p : Array ℝ) (x : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), Rs.idx p i * x ^ (n - i)

theorem x3_r_hornerSum_zero (p : Array ℝ) (x : ℝ) : x3_r_hornerSum p x 0 = Rs.idx p 0 := by simp [x3_r_hornerSum]

theorem x3_r_hornerSum_succ (p : Array ℝ) (x : ℝ) (n : ℕ) : x3_r_hornerSum p x (n + 1) = x3_r_hornerSum p x n * x + Rs.idx p (n + 1 : ℕ) := by
  unfold x3_r_hornerSum
  rw [Finset.sum_range_succ, Finset.sum_mul, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ, mul_assoc]

/-- `polyvalx` is the polynomial with the first `n + 1` entries as coefficients, highest degree first: the loop
ends before its fuel for any degree under it. -/
theorem x3_r_polyvalx_eq (n : ℕ) (hn : n + 1 < Rs.loopFuel) (p : Array ℝ) (x : ℝ) : polyvalx (n : ℤ) p x = x3_r_hornerSum p x n := by
  unfold polyvalx
  have h0 : ¬ (n : ℤ) < 0 := by omega
  simp only [h0, ite_false, id_run, id_pure, id_bind]
  refine while_inv Rs.loopFuel _ _ (fun s => ∃ k : ℕ, k ≤ n ∧ s = (((k : ℤ) + 1), x3_r_hornerSum p x k, (n : ℤ) - k))
    (fun s => s.2.1 = x3_r_hornerSum p x n) (fun s => (s.2.2 + 1).toNat) ⟨0, by omega, by simp [x3_r_hornerSum_zero]⟩ (by show ((n : ℤ) + 1).toNat < Rs.loopFuel; omega) ?_
  rintro _ s ⟨k, hk, rfl⟩
  dsimp only
  by_cases h : (n : ℤ) - k - 1 < 0
  · refine Or.inl ⟨_, ite_eq_left h, ?_⟩
    have : k = n := by omega
    simp [this]
  · refine Or.inr ⟨_, ite_eq_right h, ⟨k + 1, by omega, ?_⟩, by dsimp only; omega⟩
    have e : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    refine Prod.ext (by push_cast; ring) (Prod.ext ?_ (by push_cast; ring))
    dsimp only
    rw [x3_r_hornerSum_succ, ← e]

theorem x3_r_polyvalx0 (p : Array ℝ) (x : ℝ) : polyvalx 0 p x = Rs.idx p 0 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, x3_r_polyvalx_eq 0 (by simp [Rs.loopFuel]), x3_r_hornerSum_zero]; rfl

theorem x3_r_polyvalx1 (p : Array ℝ) (x : ℝ) : polyvalx 1 p x = Rs.idx p 0 * x + Rs.idx p 1 := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, x3_r_polyvalx_eq 1 (by simp [Rs.loopFuel]), x3_r_hornerSum_succ, x3_r_hornerSum_zero]

theorem x3_r_polyvalx2 (p : Array ℝ) (x : ℝ) : polyvalx 2 p x = (Rs.idx p 0 * x + Rs.idx p 1) * x + Rs.idx p 2 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, x3_r_polyvalx_eq 2 (by simp [Rs.loopFuel]), x3_r_hornerSum_succ, x3_r_hornerSum_succ,
    x3_r_hornerSum_zero]; rfl

theorem x3_r_polyvalx3 (p : Array ℝ) (x : ℝ) : polyvalx 3 p x = ((Rs.idx p 0 * x + Rs.idx p 1) * x + Rs.idx p 2) * x + Rs.idx p 3 := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, x3_r_polyvalx_eq 3 (by simp [Rs.loopFuel]), x3_r_hornerSum_succ, x3_r_hornerSum_succ,
    x3_r_hornerSum_succ, x3_r_hornerSum_zero]; rfl

/-- `A1 - 1` of Karney's eq. 17, truncated after `eps⁶`. -/
theorem x3_r_a1m1f_eq (e : ℝ) : a1m1f e = ((e ^ 6 + 4 * e ^ 4 + 64 * e ^ 2) / 256 + e) / (1 - e) := by
  have m : Int.tdiv (N_SERIES (α := ℝ)) 2 = 3 := by simp [N_SERIES]
  have r : (-(2 ^ 31) : ℤ) ≤ 3 ∧ (3 : ℤ) ≤ 2 ^ 31 - 1 := by norm_num
  have i (a b c d f : ℝ) : Rs.idx #[a, b, c, d, f] 4 = f := rfl
  simp only [a1m1f, m, r, and_self, ite_true, Except.toOption, Option.getD_some, x3_r_polyvalx3, show (3 : ℤ) + 1 = 4 from rfl, i, idx0,
    idx1, idx2, idx3, x3_r_geod_sq', num_add, num_sub, num_div]
  norm_num
  ring

/-- `fourier` writes `c[l] = eps^l P_l(eps²) / d_l` in entries 1 to 6 and leaves entry 0: the degrees are 2, 2, 1,
1, 0, 0 and the 18 numbers of the table are each read once, in order. -/
theorem x3_r_fourier_eq (e k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 k16 k17 c0 c1 c2 c3 c4 c5 c6 : ℝ) :
    Gen.geodesic.fourier e #[k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17] #[c0, c1, c2, c3, c4, c5, c6] =
      #[c0, e ^ 1 * ((k0 * e ^ 2 + k1) * e ^ 2 + k2) / k3, e ^ 2 * ((k4 * e ^ 2 + k5) * e ^ 2 + k6) / k7, e ^ 3 * (k8 * e ^ 2 + k9) / k10, e ^ 4 * (k11 * e ^ 2 + k12) / k13, e ^ 5 * k14 / k15, e ^ 6 * k16 / k17] := by
  have r : Rs.rangeI 1 (N_SERIES (α := ℝ) + 1) = #[1, 2, 3, 4, 5, 6] := by
    apply Array.ext'; simp [N_SERIES, Rs.rangeI, List.range_succ]
  have n : (N_SERIES (α := ℝ)) = 6 := rfl
  unfold Gen.geodesic.fourier
  rw [r]
  simp [n, Rs.slice, Rs.idx, Rs.setIdx, x3_r_polyvalx0, x3_r_polyvalx1, x3_r_polyvalx2, x3_r_geod_sq', id_bind, Except.toOption]
  repeat' apply And.intro
  all_goals ring

/-- The coefficients `c1f` writes, as polynomials in `eps`, through order 6. -/
theorem x3_r_c1f_eq (e c0 c1 c2 c3 c4 c5 c6 : ℝ) : c1f e #[c0, c1, c2, c3, c4, c5, c6] =
    #[c0, ((-1) * e ^ 5 + (6) * e ^ 3 + (-16) * e ^ 1) / 32,
      ((-9) * e ^ 6 + (64) * e ^ 4 + (-128) * e ^ 2) / 2048,
      ((9) * e ^ 5 + (-16) * e ^ 3) / 768,
      ((3) * e ^ 6 + (-5) * e ^ 4) / 512,
      ((-7) * e ^ 5) / 1280,
      ((-7) * e ^ 6) / 2048] := by
  simp only [c1f, id_run, id_pure, x3_r_fourier_eq]
  norm_num
  repeat' apply And.intro
  all_goals ring

/-- The coefficients `c1pf` writes, as polynomials in `eps`, through order 6. -/
theorem x3_r_c1pf_eq (e c0 c1 c2 c3 c4 c5 c6 : ℝ) : c1pf e #[c0, c1, c2, c3, c4, c5, c6] =
    #[c0, ((205) * e ^ 5 + (-432) * e ^ 3 + (768) * e ^ 1) / 1536,
      ((4005) * e ^ 6 + (-4736) * e ^ 4 + (3840) * e ^ 2) / 12288,
      ((-225) * e ^ 5 + (116) * e ^ 3) / 384,
      ((-7173) * e ^ 6 + (2695) * e ^ 4) / 7680,
      ((3467) * e ^ 5) / 7680,
      ((38081) * e ^ 6) / 61440] := by
  simp only [c1pf, id_run, id_pure, x3_r_fourier_eq]
  norm_num
  repeat' apply And.intro
  all_goals ring

theorem x3_r_series (t : ℝ) (C : ℕ → ℝ) (c0 : ℝ) : sin_series (sin t) (cos t) #[c0, C 1, C 2, C 3, C 4, C 5, C 6]
    (N_SERIES (α := ℝ)) = series C t := by
  rw [show (N_SERIES (α := ℝ)) = ((6 : ℕ) : ℤ) from rfl, x3_r_sin_series_eq]
  unfold series
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  congr 1
  · interval_cases l <;> rfl
  · push_cast; congr 1; ring

theorem x3_r_c1f (e : ℝ) : c1f e (Array.replicate (Int.toNat (NC (α := ℝ))) (0.0 : ℝ)) =
    #[0, C1 e 1, C1 e 2, C1 e 3, C1 e 4, C1 e 5, C1 e 6] ∧
    c1pf e (Array.replicate (Int.toNat (NC (α := ℝ))) (0.0 : ℝ)) = #[0, C1p e 1, C1p e 2, C1p e 3, C1p e 4, C1p e 5, C1p e 6] ∧
    1 + a1m1f e = A1 e ∨ 1 - e = 0 := by
  by_cases h : 1 - e = 0
  · exact Or.inr h
  left
  have r : Array.replicate (Int.toNat (NC (α := ℝ))) (0.0 : ℝ) = #[0, 0, 0, 0, 0, 0, 0] := by rw [zero_lit]; rfl
  rw [r, x3_r_c1f_eq, x3_r_c1pf_eq, x3_r_a1m1f_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [C1, c1, ev]; norm_num; repeat' apply And.intro
    all_goals ring1
  · simp only [C1p, c1p, ev]; norm_num; repeat' apply And.intro
    all_goals ring1
  · unfold A1; field_simp; ring

/-! ## Geodesics of the ellipsoid -/

abbrev V := ℝ × ℝ × ℝ

def dot (u v : V) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- The point of the ellipsoid of half-axis `a` and flattening `f` at a longitude and a latitude in degrees, and the three
directions there: up along the normal, east and north. -/
def onEarth (a f lon lat : ℝ) : V :=
  (a / √(1 - f * (2 - f) * sin (lat * (π / 180)) ^ 2) * cos (lat * (π / 180)) * cos (lon * (π / 180)),
    a / √(1 - f * (2 - f) * sin (lat * (π / 180)) ^ 2) * cos (lat * (π / 180)) * sin (lon * (π / 180)),
    a / √(1 - f * (2 - f) * sin (lat * (π / 180)) ^ 2) * (1 - f) ^ 2 * sin (lat * (π / 180)))
def up (lon lat : ℝ) : V := (cos (lat * (π / 180)) * cos (lon * (π / 180)), cos (lat * (π / 180)) * sin (lon * (π / 180)), sin (lat * (π / 180)))
def east (lon : ℝ) : V := (-sin (lon * (π / 180)), cos (lon * (π / 180)), 0)
def north (lon lat : ℝ) : V := (-sin (lat * (π / 180)) * cos (lon * (π / 180)), -sin (lat * (π / 180)) * sin (lon * (π / 180)), cos (lat * (π / 180)))

/-- `P` is a geodesic of the ellipsoid, travelled at the speed `v` in the direction `T`: it stays on the ellipsoid, and its
direction only turns along the normal, neither to the left nor to the right. -/
structure IsGeodesic (a f : ℝ) (P T : ℝ → V) (v : ℝ → ℝ) : Prop where
  speed : ∀ t, 0 < v t
  moves : ∀ t, HasDerivAt P (v t • T t) t
  unit : ∀ t, dot (T t) (T t) = 1
  straight : ∀ t, ∃ lon lat κ : ℝ, P t = onEarth a f lon lat ∧ HasDerivAt T (κ • up lon lat) t

/-- The numbers of a geodesic: `g = 1 - f`, the sine and the cosine of its azimuth on the equator. -/
structure Arc (g ep sa ca : ℝ) : Prop where
  g0 : 0 < g
  ep : g ^ 2 * (1 + ep) = 1
  one : sa ^ 2 + ca ^ 2 = 1

/-- The same, away from the meridians. -/
structure Numbers (g ep sa ca : ℝ) : Prop extends Arc g ep sa ca where
  sa0 : sa ≠ 0

variable {g ep sa ca : ℝ}

def cosB (sa ca t : ℝ) : ℝ := √(sa ^ 2 + (ca * cos t) ^ 2)
def speedB (ep ca t : ℝ) : ℝ := √(1 + ca ^ 2 * ep * sin t ^ 2)

theorem Numbers.x3_cosB (h : Numbers g ep sa ca) (t : ℝ) : 0 < cosB sa ca t ∧ cosB sa ca t ^ 2 = sa ^ 2 + (ca * cos t) ^ 2 := by
  have : 0 < sa ^ 2 + (ca * cos t) ^ 2 := by have := h.sa0; positivity
  exact ⟨sqrt_pos.mpr this, sq_sqrt this.le⟩

theorem Arc.x3_speedB (h : Arc g ep sa ca) (t : ℝ) : 0 < speedB ep ca t ∧ speedB ep ca t ^ 2 = 1 + ca ^ 2 * ep * sin t ^ 2 := by
  have e : 0 < 1 + ep := by
    by_contra n
    have := h.ep; have := h.g0
    nlinarith [mul_nonneg (sq_nonneg g) (show 0 ≤ -(1 + ep) by linarith)]
  have c : ca ^ 2 * sin t ^ 2 ≤ 1 := by
    have a : ca ^ 2 ≤ 1 := by nlinarith [h.one, sq_nonneg sa]
    have b := sin_sq_le_one t
    nlinarith [sq_nonneg ca, sq_nonneg (sin t)]
  have : 0 < 1 + ca ^ 2 * ep * sin t ^ 2 := by
    have q : 0 ≤ ca ^ 2 * sin t ^ 2 := by positivity
    rcases le_or_gt 0 ep with z | z <;> nlinarith
  exact ⟨sqrt_pos.mpr this, sq_sqrt this.le⟩

theorem Numbers.x3_slopes (h : Numbers g ep sa ca) (t : ℝ) :
    HasDerivAt (cosB sa ca) (-(ca ^ 2 * sin t * cos t) / cosB sa ca t) t ∧
      HasDerivAt (speedB ep ca) (ca ^ 2 * ep * sin t * cos t / speedB ep ca t) t := by
  obtain ⟨c0, c2⟩ := h.x3_cosB t
  obtain ⟨w0, w2⟩ := h.x3_speedB t
  constructor
  · have d := (((hasDerivAt_cos t).const_mul ca).fun_pow 2).const_add (sa ^ 2)
    refine (d.sqrt (by rw [← c2]; positivity)).congr_deriv ?_
    change _ / (2 * cosB sa ca t) = _
    field_simp
    push_cast; ring
  · have d := (((hasDerivAt_sin t).fun_pow 2).const_mul (ca ^ 2 * ep)).const_add 1
    refine (d.sqrt (by rw [← w2]; positivity)).congr_deriv ?_
    change _ / (2 * speedB ep ca t) = _
    field_simp
    push_cast; ring

/-- The longitude along the geodesic, in radians, from the longitude `l0` at `t0`. -/
def lonAt (g ep sa ca l0 t0 t : ℝ) : ℝ := l0 + ∫ u in t0..t, g * sa * speedB ep ca u / cosB sa ca u ^ 2

theorem Numbers.x3_lon_slope (h : Numbers g ep sa ca) (l0 t0 t : ℝ) :
    HasDerivAt (lonAt g ep sa ca l0 t0) (g * sa * speedB ep ca t / cosB sa ca t ^ 2) t := by
  have c : Continuous fun u => g * sa * speedB ep ca u / cosB sa ca u ^ 2 := by
    refine Continuous.div ?_ ?_ fun u => (pow_pos (h.x3_cosB u).1 2).ne'
    · unfold speedB; fun_prop
    · unfold cosB; fun_prop
  exact (c.integral_hasStrictDerivAt t0 t).hasDerivAt.const_add l0

def pathP (a g ep sa ca l0 t0 t : ℝ) : V :=
  (a * cosB sa ca t * cos (lonAt g ep sa ca l0 t0 t), a * cosB sa ca t * sin (lonAt g ep sa ca l0 t0 t), a * g * (ca * sin t))
def turnR (g ep sa ca t : ℝ) : ℝ := -(ca ^ 2 * sin t * cos t) / (g * cosB sa ca t * speedB ep ca t)
def pathT (g ep sa ca l0 t0 t : ℝ) : V :=
  (turnR g ep sa ca t * cos (lonAt g ep sa ca l0 t0 t) - sa / cosB sa ca t * sin (lonAt g ep sa ca l0 t0 t),
    turnR g ep sa ca t * sin (lonAt g ep sa ca l0 t0 t) + sa / cosB sa ca t * cos (lonAt g ep sa ca l0 t0 t),
    ca * cos t / speedB ep ca t)

theorem Numbers.x3_turnR (h : Numbers g ep sa ca) (t : ℝ) : HasDerivAt (turnR g ep sa ca)
    (sa / cosB sa ca t * (g * sa * speedB ep ca t / cosB sa ca t ^ 2) -
      g * cosB sa ca t * (1 + ca ^ 2 * ep) / speedB ep ca t ^ 3) t := by
  obtain ⟨c0, c2⟩ := h.x3_cosB t
  obtain ⟨w0, w2⟩ := h.x3_speedB t
  obtain ⟨dc, dw⟩ := h.x3_slopes t
  have g0 := h.g0
  have d := ((((hasDerivAt_sin t).const_mul (ca ^ 2)).fun_mul (hasDerivAt_cos t)).fun_neg).fun_div
    ((dc.const_mul g).fun_mul dw) (by positivity)
  refine d.congr_deriv ?_
  have one := h.one
  have hg := h.ep
  obtain ⟨S, hS⟩ : ∃ S, S = sin t := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = cos t := ⟨_, rfl⟩
  have q2 : Q ^ 2 = 1 - S ^ 2 := by rw [hS, hQ]; exact cos_sq' t
  have s2 : sa ^ 2 = 1 - ca ^ 2 := by linarith
  simp only [← hS, ← hQ] at c2 w2 ⊢
  obtain ⟨C, hC⟩ : ∃ C, C = cosB sa ca t := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = speedB ep ca t := ⟨_, rfl⟩
  rw [← hC] at c0 c2 ⊢
  rw [← hW] at w0 w2 ⊢
  have c2' : C ^ 2 = 1 - ca ^ 2 * S ^ 2 := by rw [c2, mul_pow, q2, s2]; ring
  have key : (-ca ^ 2 * (Q ^ 2 - S ^ 2) * C ^ 2 * W ^ 2 + ca ^ 4 * S ^ 2 * Q ^ 2 * (ep * C ^ 2 - W ^ 2)) * (1 + ep) =
      sa ^ 2 * (W ^ 2) ^ 2 - (C ^ 2) ^ 2 * (1 + ca ^ 2 * ep) := by
    rw [q2, s2, c2', w2]; ring
  have e1 : (-(ca ^ 2 * Q * Q + ca ^ 2 * S * -S) * (g * C * W) - -(ca ^ 2 * S * Q) *
      (g * (-(ca ^ 2 * S * Q) / C) * W + g * C * (ca ^ 2 * ep * S * Q / W))) / (g * C * W) ^ 2 =
      (-ca ^ 2 * (Q ^ 2 - S ^ 2) * C ^ 2 * W ^ 2 + ca ^ 4 * S ^ 2 * Q ^ 2 * (ep * C ^ 2 - W ^ 2)) / (g * C ^ 3 * W ^ 3) := by
    field_simp; ring
  have e2 : sa / C * (g * sa * W / C ^ 2) - g * C * (1 + ca ^ 2 * ep) / W ^ 3 =
      g ^ 2 * (sa ^ 2 * (W ^ 2) ^ 2 - (C ^ 2) ^ 2 * (1 + ca ^ 2 * ep)) / (g * C ^ 3 * W ^ 3) := by
    field_simp
  rw [e1, e2, ← key]
  congr 1
  linear_combination -(-ca ^ 2 * (Q ^ 2 - S ^ 2) * C ^ 2 * W ^ 2 + ca ^ 4 * S ^ 2 * Q ^ 2 * (ep * C ^ 2 - W ^ 2)) * hg

theorem Numbers.x3_path (h : Numbers g ep sa ca) {a : ℝ} (ha : 0 < a) (l0 t0 t : ℝ) :
    HasDerivAt (pathP a g ep sa ca l0 t0) ((a * g * speedB ep ca t) • pathT g ep sa ca l0 t0 t) t ∧
      dot (pathT g ep sa ca l0 t0 t) (pathT g ep sa ca l0 t0 t) = 1 ∧
      HasDerivAt (pathT g ep sa ca l0 t0) (-((1 + ca ^ 2 * ep) / speedB ep ca t ^ 3) •
        ((g * cosB sa ca t * cos (lonAt g ep sa ca l0 t0 t), g * cosB sa ca t * sin (lonAt g ep sa ca l0 t0 t), ca * sin t) : V)) t := by
  obtain ⟨c0, c2⟩ := h.x3_cosB t
  obtain ⟨w0, w2⟩ := h.x3_speedB t
  obtain ⟨dc, dw⟩ := h.x3_slopes t
  have g0 := h.g0
  have dl := h.x3_lon_slope l0 t0 t
  have dr := h.x3_turnR t
  have dq := (hasDerivAt_const t sa).fun_div dc c0.ne'
  have trig := sin_sq_add_cos_sq (lonAt g ep sa ca l0 t0 t)
  have trigt := sin_sq_add_cos_sq t
  refine ⟨?_, ?_, ?_⟩
  · refine ((((dc.const_mul a).fun_mul dl.cos)).prodMk (((dc.const_mul a).fun_mul dl.sin).prodMk
      (((hasDerivAt_sin t).const_mul ca).const_mul (a * g)))).congr_deriv ?_
    simp only [pathT, turnR, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  · simp only [dot, pathT]
    have : turnR g ep sa ca t ^ 2 + (sa / cosB sa ca t) ^ 2 + (ca * cos t / speedB ep ca t) ^ 2 = 1 := by
      have q2 := cos_sq' t
      have s2 : sa ^ 2 = 1 - ca ^ 2 := by linarith [h.one]
      have c2' : cosB sa ca t ^ 2 = 1 - ca ^ 2 * sin t ^ 2 := by rw [c2, mul_pow, q2, s2]; ring
      have e : turnR g ep sa ca t ^ 2 + (sa / cosB sa ca t) ^ 2 + (ca * cos t / speedB ep ca t) ^ 2 =
          (ca ^ 4 * sin t ^ 2 * cos t ^ 2 + g ^ 2 * (sa ^ 2 * speedB ep ca t ^ 2 + ca ^ 2 * cos t ^ 2 * cosB sa ca t ^ 2)) /
            (g ^ 2 * cosB sa ca t ^ 2 * speedB ep ca t ^ 2) := by
        unfold turnR; field_simp; ring
      rw [e, div_eq_one_iff_eq (by positivity), c2', w2, q2, s2]
      linear_combination -(ca ^ 4 * sin t ^ 2 * (1 - sin t ^ 2)) * h.ep
    linear_combination (turnR g ep sa ca t ^ 2 + (sa / cosB sa ca t) ^ 2) * trig + this
  · refine ((dr.fun_mul dl.cos).fun_sub (dq.fun_mul dl.sin)).prodMk (((dr.fun_mul dl.sin).fun_add (dq.fun_mul dl.cos)).prodMk
      (((hasDerivAt_cos t).const_mul ca).fun_div dw w0.ne')) |>.congr_deriv ?_
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · unfold turnR; field_simp; ring
    · unfold turnR; field_simp; ring
    · have e : (ca * -sin t * speedB ep ca t - ca * cos t * (ca ^ 2 * ep * sin t * cos t / speedB ep ca t)) / speedB ep ca t ^ 2 =
          -(ca * sin t) * (speedB ep ca t ^ 2 + ca ^ 2 * ep * cos t ^ 2) / speedB ep ca t ^ 3 := by field_simp; ring
      rw [e, w2, show 1 + ca ^ 2 * ep * sin t ^ 2 + ca ^ 2 * ep * cos t ^ 2 = 1 + ca ^ 2 * ep by linear_combination ca ^ 2 * ep * trigt]
      ring

/-- A place and a direction given by a latitude and an azimuth are those of the path when Clairaut's relation holds. -/
theorem Numbers.x3_arrive (h : Numbers g ep sa ca) {a f : ℝ} (hg : g = 1 - f) (l0 t0 t lon lat azi : ℝ)
    (hl : cos (lonAt g ep sa ca l0 t0 t) = cos (lon * (π / 180)) ∧ sin (lonAt g ep sa ca l0 t0 t) = sin (lon * (π / 180)))
    (h1 : cosReduced g lat * sin (azi * (π / 180)) = sa) (h2 : cosReduced g lat * cos (azi * (π / 180)) = ca * cos t)
    (h3 : sinReduced g lat = ca * sin t) (h0 : 0 < cosReduced g lat) :
    pathP a g ep sa ca l0 t0 t = onEarth a f lon lat ∧
      pathT g ep sa ca l0 t0 t = cos (azi * (π / 180)) • north lon lat + sin (azi * (π / 180)) • east lon := by
  obtain ⟨c0, c2⟩ := h.x3_cosB t
  obtain ⟨w0, w2⟩ := h.x3_speedB t
  have g0 := h.g0
  obtain ⟨S, hS⟩ : ∃ S, S = sin (lat * (π / 180)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = cos (lat * (π / 180)) := ⟨_, rfl⟩
  have one : S ^ 2 + Q ^ 2 = 1 := by rw [hS, hQ]; exact sin_sq_add_cos_sq _
  have aone := sin_sq_add_cos_sq (azi * (π / 180))
  obtain ⟨R, hR⟩ : ∃ R, R = √(Q ^ 2 + (g * S) ^ 2) := ⟨_, rfl⟩
  have pos : 0 < Q ^ 2 + (g * S) ^ 2 := by
    by_cases z : Q = 0
    · have : S ^ 2 = 1 := by rw [z] at one; linarith
      rw [mul_pow, this]; positivity
    · positivity
  have R0 : 0 < R := by rw [hR]; exact sqrt_pos.mpr pos
  have R2 : R ^ 2 = Q ^ 2 + (g * S) ^ 2 := by rw [hR]; exact sq_sqrt pos.le
  have eN : √(1 - f * (2 - f) * S ^ 2) = R := by
    rw [hR]; congr 1; rw [hg]; linear_combination -one
  unfold cosReduced at h0 h1 h2
  unfold sinReduced at h3
  rw [← hS, ← hQ, ← hR] at h0 h1 h2 h3
  have C : cosB sa ca t = Q / R := by
    refine (sq_eq_sq₀ c0.le h0.le).mp ?_
    rw [c2, ← h1, ← h2]; linear_combination (Q / R) ^ 2 * aone
  have W : speedB ep ca t = 1 / R := by
    refine (sq_eq_sq₀ w0.le (by positivity)).mp ?_
    rw [w2, show ca ^ 2 * ep * sin t ^ 2 = ep * (ca * sin t) ^ 2 by ring, ← h3]
    field_simp
    rw [R2]
    linear_combination S ^ 2 * h.ep + one
  have Q0 : 0 < Q := by have := mul_pos h0 R0; rwa [div_mul_cancel₀ _ R0.ne'] at this
  constructor
  · simp only [pathP, onEarth, ← hS, ← hQ, eN, C, hl.1, hl.2, ← h3, Prod.mk.injEq]
    refine ⟨by ring, by ring, ?_⟩
    rw [← hg]; ring
  · have T : turnR g ep sa ca t = -S * cos (azi * (π / 180)) := by
      unfold turnR
      rw [C, W, show ca ^ 2 * sin t * cos t = (ca * sin t) * (ca * cos t) by ring, ← h3, ← h2]
      field_simp
    unfold pathT
    rw [hl.1, hl.2, T, C, W, ← h2, ← h1]
    simp only [north, east, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, ← hS, ← hQ, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-! ## The series of the longitude -/

def a3 : List Mono := [(1, 0, 0, 0), (-1 / 2, 1, 0, 0), (1 / 2, 1, 0, 1), (-1 / 4, 2, 0, 0), (-1 / 8, 2, 0, 1), (3 / 8, 2, 0, 2),
  (-1 / 16, 3, 0, 0), (-3 / 16, 3, 0, 1), (-1 / 16, 3, 0, 2), (-3 / 64, 4, 0, 0), (-1 / 32, 4, 0, 1), (-3 / 128, 5, 0, 0)]
def c3 : ℕ → List Mono
  | 1 => [(1 / 4, 1, 0, 0), (-1 / 4, 1, 0, 1), (1 / 8, 2, 0, 0), (-1 / 8, 2, 0, 2), (3 / 64, 3, 0, 0), (3 / 64, 3, 0, 1),
      (-1 / 64, 3, 0, 2), (5 / 128, 4, 0, 0), (1 / 64, 4, 0, 1), (3 / 128, 5, 0, 0)]
  | 2 => [(1 / 16, 2, 0, 0), (-3 / 32, 2, 0, 1), (1 / 32, 2, 0, 2), (3 / 64, 3, 0, 0), (-1 / 32, 3, 0, 1), (-3 / 64, 3, 0, 2),
      (3 / 128, 4, 0, 0), (1 / 128, 4, 0, 1), (5 / 256, 5, 0, 0)]
  | 3 => [(5 / 192, 3, 0, 0), (-3 / 64, 3, 0, 1), (5 / 192, 3, 0, 2), (3 / 128, 4, 0, 0), (-5 / 192, 4, 0, 1), (7 / 512, 5, 0, 0)]
  | 4 => [(7 / 512, 4, 0, 0), (-7 / 256, 4, 0, 1), (7 / 512, 5, 0, 0)]
  | 5 => [(21 / 2560, 5, 0, 0)]
  | _ => []

/-- `A3 (1 + 2 C31 cos x + 4 C32 cos 2x + ..)`. -/
def lonP : List Mono := times a3 (plus one ((List.range 5).foldr (fun l A => plus (scale (2 * ((l + 1 : ℕ) : ℚ)) 0 0 0
  (times (c3 (l + 1)) (chebT (l + 1)))) A) []))
def low (A : List Mono) : List Mono := A.filter fun a => Nat.ble (a.2.1 + a.2.2.2) 5
def high (A : List Mono) : List Mono := A.filter fun a => !Nat.ble (a.2.1 + a.2.2.2) 5

theorem x3_p_cut (e c n : ℝ) (A : List Mono) : ev e c n A = ev e c n (low A) + ev e c n (high A) := by
  induction A with
  | nil => simp [low, high, ev]
  | cons a A ih =>
    obtain ⟨q, i, j, k⟩ := a
    unfold low high at *
    cases h : Nat.ble (i + k) 5 <;> simp only [List.filter_cons, h, ev, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true, ih] <;> ring

def lonGap : List Mono := plus (times (plus [(1, 0, 0, 0), (1, 0, 0, 1), (-1, 1, 0, 0), (-1, 1, 0, 1)]
  (times [(1, 0, 0, 0), (-1, 0, 0, 1)] (low speedP))) (low lonP)) [(-2, 0, 0, 0), (2, 1, 0, 0)]

theorem x3_p_lon : small 6 43 lonGap = true ∧ small 6 10 (high lonP) = true ∧ small 6 5 (high speedP) = true ∧
    small 0 (102 / 100) lonP = true ∧ small 0 (102 / 100) (low lonP) = true := by decide +kernel

def A3 (e n : ℝ) : ℝ := ev e 0 n a3
def C3 (e n : ℝ) (l : ℕ) : ℝ := ev e 0 n (c3 l)
def series5 (C : ℕ → ℝ) (t : ℝ) : ℝ := ∑ l ∈ Finset.range 5, C (l + 1) * sin (((l + 1 : ℕ) : ℝ) * (2 * t))

theorem x3_s_c3 (e c n : ℝ) (l : ℕ) : ev e c n (c3 l) = C3 e n l ∧ ev e c n a3 = A3 e n := by
  unfold C3 A3
  constructor
  · rcases l with _ | _ | _ | _ | _ | _ | l <;> simp [c3, ev]
  · simp [a3, ev]

def seriesLon (e n t : ℝ) : ℝ := A3 e n * (t + series5 (C3 e n) t)

theorem x3_s_lon_slope (e n t : ℝ) : HasDerivAt (seriesLon e n) (ev e (cos (2 * t)) n lonP) t := by
  have s : HasDerivAt (series5 (C3 e n)) (∑ l ∈ Finset.range 5, C3 e n (l + 1) *
      (cos (((l + 1 : ℕ) : ℝ) * (2 * t)) * (((l + 1 : ℕ) : ℝ) * 2))) t := by
    unfold series5
    refine HasDerivAt.fun_sum fun l _ => ?_
    have h := ((hasDerivAt_id t).const_mul 2).const_mul (((l + 1 : ℕ) : ℝ))
    simp only [id, mul_one] at h
    exact h.sin.const_mul _
  refine (((hasDerivAt_id t).fun_add s).const_mul (A3 e n)).congr_deriv ?_
  simp only [lonP, List.range, List.range.loop, List.foldr, x3_p_times, x3_p_plus, x3_p_scale, x3_p_T, (x3_s_c3 _ _ _ _).1,
    (x3_s_c3 _ _ _ 0).2, Finset.sum_range_succ, Finset.sum_range_zero, one, ev]
  push_cast
  ring

theorem x3_s_speedP_n (e c n : ℝ) : ev e c n speedP = ev e c 0 speedP := by
  have t : ∀ l : ℕ, ev e c n (chebT l) = ev e c 0 (chebT l) ∧ ev e c n (chebT (l + 1)) = ev e c 0 (chebT (l + 1)) := by
    intro l
    induction l with
    | zero => simp [chebT, one, ev]
    | succ l ih => exact ⟨ih.2, by simp only [chebT, x3_p_plus, x3_p_scale, ih.1, ih.2, pow_zero]⟩
  simp only [speedP, List.range, List.range.loop, List.foldr, x3_p_times, x3_p_plus, x3_p_scale, (t _).1, (x3_s_c1 _ _ _ _).1, a1p,
    one, ev, pow_zero]

theorem x3_s_q {e x : ℝ} (he : |e| ≤ x) (hx : x ≤ 1 / 100) (t : ℝ) : 98 / 100 ≤ √(trueSq e t) ∧ √(trueSq e t) ≤ 102 / 100 := by
  have m := abs_le.mp (show |e * cos (2 * t)| ≤ 1 / 100 by
    rw [abs_mul]
    calc _ ≤ (1 / 100 : ℝ) * 1 := mul_le_mul (he.trans hx) (abs_cos_le_one _) (abs_nonneg _) (by norm_num)
      _ = _ := by ring)
  have e2 : e ^ 2 ≤ (1 / 100) ^ 2 := sq_le_sq' (abs_le.mp (he.trans hx)).1 (abs_le.mp (he.trans hx)).2
  have e0 := sq_nonneg e
  constructor
  · refine le_sqrt_of_sq_le ?_
    unfold trueSq
    norm_num
    linarith [m.1, m.2]
  · refine sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    unfold trueSq
    norm_num at e2 ⊢
    linarith [m.1, m.2]

theorem x3_s_lon_rate {e n x p q G pl ph Gl Gh : ℝ} (he : |e| ≤ x) (hn : |n| ≤ x) (hx : x ≤ 1 / 100) (q1 : 98 / 100 ≤ q) (q2 : q ≤ 102 / 100)
    (r1 : |Gl * ((1 + n) * (1 - e) + (1 - n) * pl) - 2 * (1 - e)| ≤ 43 * x ^ 6) (r2 : |G| ≤ 102 / 100) (r3 : |p - q| ≤ 10 * x ^ 7)
    (r5 : |Gh| ≤ 10 * x ^ 6) (r6 : |ph| ≤ 5 * x ^ 6) (r7 : |Gl| ≤ 102 / 100) (cp : p = pl + ph) (cG : G = Gl + Gh) :
    |G - 2 / (1 + n) / (1 + (1 - n) / (1 + n) * (q / (1 - e)))| ≤ 36 * x ^ 6 := by
  have x0 : 0 ≤ x := (abs_nonneg e).trans he
  have ee := abs_le.mp (he.trans hx)
  have nn := abs_le.mp (hn.trans hx)
  have np : 0 < 1 + n := by linarith
  have ep : 0 < 1 - e := by linarith
  have x6 : 0 ≤ x ^ 6 := by positivity
  have x7 : 10 * x ^ 7 ≤ 1 / 100 := by
    calc _ ≤ 10 * (1 / 100 : ℝ) ^ 7 := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨D, hD⟩ : ∃ D, D = (1 + n) * (1 - e) + (1 - n) * q := ⟨_, rfl⟩
  have D1 : 194 / 100 ≤ D := by
    have a := mul_le_mul (show 99 / 100 ≤ 1 + n by linarith) (show 99 / 100 ≤ 1 - e by linarith) (by norm_num) np.le
    have b := mul_le_mul (show 99 / 100 ≤ 1 - n by linarith) q1 (by norm_num) (show 0 ≤ 1 - n by linarith)
    rw [hD]; norm_num at a b ⊢; linarith
  have form : G - 2 / (1 + n) / (1 + (1 - n) / (1 + n) * (q / (1 - e))) = (G * D - 2 * (1 - e)) / D := by
    have : 1 + (1 - n) / (1 + n) * (q / (1 - e)) = D / ((1 + n) * (1 - e)) := by rw [hD]; field_simp
    have D0 : D ≠ 0 := by linarith
    rw [this]; field_simp
  have mn : |1 - n| ≤ 101 / 100 := by rw [abs_le]; constructor <;> linarith
  have p2 : |(1 + n) * (1 - e) + (1 - n) * p| ≤ 21 / 10 := by
    have := abs_le.mp (r3.trans x7)
    have u1 : |(1 + n) * (1 - e)| ≤ 101 / 100 * (101 / 100) := by
      rw [abs_mul]
      exact mul_le_mul (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by norm_num)
    have u2 : |(1 - n) * p| ≤ 101 / 100 * (103 / 100) := by
      rw [abs_mul]
      exact mul_le_mul mn (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans ((add_le_add u1 u2).trans (by norm_num))
  have p3 : |Gl * (1 - n) * ph| ≤ 102 / 100 * (101 / 100) * (5 * x ^ 6) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul r7 mn (abs_nonneg _) (by norm_num)) r6 (abs_nonneg _) (by norm_num)
  have p4 : |Gh * ((1 + n) * (1 - e) + (1 - n) * p)| ≤ 10 * x ^ 6 * (21 / 10) := by
    rw [abs_mul]; exact mul_le_mul r5 p2 (abs_nonneg _) (by positivity)
  have p5 : |G * (1 - n) * (p - q)| ≤ 102 / 100 * (101 / 100) * (10 * x ^ 7) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul r2 mn (abs_nonneg _) (by norm_num)) r3 (abs_nonneg _) (by norm_num)
  have p6 : 10 * x ^ 7 ≤ 1 / 10 * x ^ 6 := by
    have := mul_le_mul_of_nonneg_right hx x6
    linarith [show x * x ^ 6 = x ^ 7 by ring]
  rw [form, abs_div, abs_of_pos (show 0 < D by linarith), div_le_iff₀ (by linarith)]
  rw [show G * D - 2 * (1 - e) = ((Gl * ((1 + n) * (1 - e) + (1 - n) * pl) - 2 * (1 - e)) + Gl * (1 - n) * ph +
    Gh * ((1 + n) * (1 - e) + (1 - n) * p)) - G * (1 - n) * (p - q) by rw [hD, cG, cp]; ring]
  have m4 := mul_le_mul_of_nonneg_left D1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 36) x6)
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_three _ _ _) _).trans ?_)
  norm_num at m4 p3 p4 p5 ⊢
  linarith

/-- The series of the program is the integral that turns the longitude of the auxiliary sphere into that of the ellipsoid. -/
theorem x3_s_lon {k2 x f : ℝ} (h : -1 < k2) (he : |third k2| ≤ x) (hx : x ≤ 1 / 100) (hf : |f / (2 - f)| ≤ x) (hf2 : f < 2) (t t' : ℝ) :
    |seriesLon (third k2) (f / (2 - f)) t' - seriesLon (third k2) (f / (2 - f)) t -
      ∫ u in t..t', (2 - f) / (1 + (1 - f) * √(1 + k2 * sin u ^ 2))| ≤ 36 * x ^ 6 * |t' - t| := by
  obtain ⟨n, hn⟩ : ∃ n, n = f / (2 - f) := ⟨_, rfl⟩
  have f2 : 0 < 2 - f := by linarith
  rw [← hn] at hf ⊢
  have x0 : 0 ≤ x := (abs_nonneg _).trans he
  have n1 := abs_le.mp hf
  have np : 0 < 1 + n := by linarith
  have e1 : 1 - f = (1 - n) / (1 + n) := by
    rw [eq_div_iff np.ne', hn]; field_simp; ring
  have e2 : 2 - f = 2 / (1 + n) := by
    rw [eq_div_iff np.ne', hn]; field_simp; ring
  have g0 : 0 < 1 - f := by rw [e1]; exact div_pos (by linarith) np
  have cont : Continuous fun u => (2 - f) / (1 + (1 - f) * √(1 + k2 * sin u ^ 2)) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun u => ?_
    have := mul_nonneg g0.le (sqrt_nonneg (1 + k2 * sin u ^ 2))
    linarith
  have pos := (x3_s_third h 0).1
  have d (u : ℝ) : HasDerivAt (fun u => seriesLon (third k2) n u - ∫ w in t..u, (2 - f) / (1 + (1 - f) * √(1 + k2 * sin w ^ 2)))
      (ev (third k2) (cos (2 * u)) n lonP - (2 - f) / (1 + (1 - f) * √(1 + k2 * sin u ^ 2))) u :=
    (x3_s_lon_slope _ n u).fun_sub (cont.integral_hasStrictDerivAt t u).hasDerivAt
  have b (u : ℝ) : ‖ev (third k2) (cos (2 * u)) n lonP - (2 - f) / (1 + (1 - f) * √(1 + k2 * sin u ^ 2))‖ ≤ 36 * x ^ 6 := by
    have c := abs_cos_le_one (2 * u)
    obtain ⟨s1, s2, s3, s4, s5⟩ := x3_p_lon
    have r1 := x3_p_small he hf hx c 6 _ _ s1
    have r2 := x3_p_small he hf hx c 0 _ _ s4
    have r5 := x3_p_small he hf hx c 6 _ _ s2
    have r6 := x3_p_small he hf hx c 6 _ _ s3
    have r7 := x3_p_small he hf hx c 0 _ _ s5
    have r3 := x3_s_rate he hx u
    simp only [lonGap, x3_p_plus, x3_p_times] at r1
    simp only [ev] at r1
    rw [(x3_s_third h u).2, e1, e2, Real.norm_eq_abs]
    obtain ⟨q1, q2⟩ := x3_s_q he hx u
    push_cast at r1 r2 r5 r6 r7
    rw [pow_zero, mul_one] at r2 r7
    refine x3_s_lon_rate he hf hx q1 q2 ?_ r2 r3 r5 r6 r7 ((x3_s_speedP_n _ _ n).symm.trans (x3_p_cut _ _ n speedP)) (x3_p_cut _ _ n lonP)
    convert r1 using 2; ring
  have key := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (d u).hasDerivWithinAt) (fun u _ => b u) (Set.mem_univ t) (Set.mem_univ t')
  simp only [intervalIntegral.integral_same, sub_zero, Real.norm_eq_abs] at key
  convert key using 2
  ring

/-! ## The line of the program -/

theorem x3_l_start (g : Geodesic ℝ) (lat1 lon1 azi1 : ℝ) :
    let L := GeodesicLine.plain g lat1 lon1 azi1
    L.caps = 35723 ∧ L.f = g.f ∧ L.f1 = g.f1 ∧ L.b = g.b ∧ L.lon1 = lon1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem x3_l_b11 (g : Geodesic ℝ) (lat1 lon1 azi1 : ℝ) :
    let L := GeodesicLine.plain g lat1 lon1 azi1
    L.k2 = Gen.geodesic.sq L.calp0 * g.ep2 := rfl

theorem x3_l_b12 (g : Geodesic ℝ) (lat1 lon1 azi1 : ℝ) :
    let L := GeodesicLine.plain g lat1 lon1 azi1
    let eps := L.k2 / (((2.0 : ℝ) * ((1.0 : ℝ) + (Num.sqrt ((1.0 : ℝ) + L.k2)))) + L.k2)
    L.a1m1 = a1m1f eps ∧ L.c1a = c1f eps (Array.replicate (Int.toNat (NC (α := ℝ))) (0.0 : ℝ)) ∧
      L.c1pa = c1pf eps (Array.replicate (Int.toNat (NC (α := ℝ))) (0.0 : ℝ)) ∧
      L.b11 = sin_series L.ssig1 L.csig1 L.c1a (N_SERIES (α := ℝ)) ∧
      L.stau1 = L.ssig1 * Num.cos L.b11 + L.csig1 * Num.sin L.b11 ∧
      L.ctau1 = L.csig1 * Num.cos L.b11 - L.ssig1 * Num.sin L.b11 ∧
      L.c3a = g.c3f eps (Array.replicate (Int.toNat (N_SERIES (α := ℝ))) (0.0 : ℝ)) ∧
      L.a3c = -L.f * L.salp0 * g.a3f eps ∧
      L.b31 = sin_series L.ssig1 L.csig1 L.c3a ((N_SERIES (α := ℝ)) - 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The bits that a request for the latitude and the longitude sets, with or without the azimuth. -/
structure PlaceOnly (want m : ℤ) : Prop where
  om : Rs.bitAnd (Rs.bitAnd want 35723) (OUT_ALL (α := ℝ)) = m
  n1 : ¬ Rs.bitAnd m (Rs.bitOr (Rs.bitOr (GEOD_DISTANCE (α := ℝ)) (GEOD_REDUCEDLENGTH (α := ℝ))) (GEOD_GEODESICSCALE (α := ℝ))) ≠ 0
  n2 : ¬ Rs.bitAnd m (GEOD_DISTANCE (α := ℝ)) ≠ 0
  y1 : Rs.bitAnd m (GEOD_LONGITUDE (α := ℝ)) ≠ 0
  y2 : Rs.bitAnd m (GEOD_LATITUDE (α := ℝ)) ≠ 0
  n3 : ¬ Rs.bitAnd m (Rs.bitOr (GEOD_REDUCEDLENGTH (α := ℝ)) (GEOD_GEODESICSCALE (α := ℝ))) ≠ 0
  n4 : ¬ Rs.bitAnd m (GEOD_AREA (α := ℝ)) ≠ 0

theorem x3_l_only (want m : ℤ) (h : want = 904 ∧ m = 896 ∨ want = 392 ∧ m = 384) : PlaceOnly want m := by
  have a : (GEOD_DISTANCE (α := ℝ)) = 1025 := by show Rs.bitOr (Rs.shl 1 10) (Rs.shl 1 0) = 1025; decide
  have b : (GEOD_REDUCEDLENGTH (α := ℝ)) = 4101 := by
    show Rs.bitOr (Rs.bitOr (Rs.shl 1 12) (Rs.shl 1 0)) (Rs.shl 1 2) = 4101; decide
  have c : (GEOD_GEODESICSCALE (α := ℝ)) = 8197 := by
    show Rs.bitOr (Rs.bitOr (Rs.shl 1 13) (Rs.shl 1 0)) (Rs.shl 1 2) = 8197; decide
  have d : (GEOD_LONGITUDE (α := ℝ)) = 264 := by show Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3) = 264; decide
  have e : (GEOD_LATITUDE (α := ℝ)) = 128 := by show Rs.shl 1 7 = 128; decide
  have f : (GEOD_AREA (α := ℝ)) = 16400 := by show Rs.bitOr (Rs.shl 1 14) (Rs.shl 1 4) = 16400; decide
  have o : (OUT_ALL (α := ℝ)) = 32640 := rfl
  constructor <;> simp only [a, b, c, d, e, f, o] <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The longitude answered at the arc `sig` of the line, `ss` and `cs` its sine and its cosine from the equator. -/
def lonOut (L : GeodesicLine ℝ) (sig ss cs : ℝ) : ℝ :=
  ang_normalize (ang_normalize L.lon1 + ang_normalize ((Num.atan2 (L.salp0 * ss * L.comg1 - cs * L.somg1) (cs * L.comg1 + L.salp0 * ss * L.somg1) +
    L.a3c * (sig + (sin_series ss cs L.c3a ((N_SERIES (α := ℝ)) - 1) - L.b31))) / DEGREE))

set_option maxHeartbeats 800000 in
/-- The place that a line answers for a distance, for a flattening of `1/100` or less. -/
theorem x3_l_place (L : GeodesicLine ℝ) (hcaps : L.caps = 35723) (s : ℝ) (hf : ¬ (0.01 : ℝ) < |L.f|) (want m : ℤ) (o : PlaceOnly want m) :
    let t := s / (L.b * (1.0 + L.a1m1))
    let sig := t - (-(sin_series (L.stau1 * cos t + L.ctau1 * sin t) (L.ctau1 * cos t - L.stau1 * sin t) L.c1pa
      (N_SERIES (α := ℝ))) - L.b11)
    let ssig2 := L.ssig1 * cos sig + L.csig1 * sin sig
    let csig2 := L.csig1 * cos sig - L.ssig1 * sin sig
    let cbet2 := √(L.salp0 ^ 2 + (L.calp0 * csig2) ^ 2)
    cbet2 ≠ 0 → (L.genposition 0 s want).lat2 = atan2dx (L.calp0 * ssig2) (L.f1 * cbet2) ∧
      (L.genposition 0 s want).lon2 = lonOut L sig ssig2 csig2 ∧
      (Rs.bitAnd m (GEOD_AZIMUTH (α := ℝ)) ≠ 0 → (L.genposition 0 s want).azi2 = atan2dx L.salp0 (L.calp0 * csig2)) := by
  obtain ⟨om, n1, n2, y1, y2, n3, n4⟩ := o
  have arc : ¬ Rs.bitAnd 0 (GEOD_ARCMODE (α := ℝ)) ≠ 0 := by
    show ¬ Rs.bitAnd 0 1 ≠ 0; decide
  have din : Rs.bitAnd 35723 (Rs.bitAnd (GEOD_DISTANCE_IN (α := ℝ)) (OUT_ALL (α := ℝ))) ≠ 0 := by
    show Rs.bitAnd 35723 (Rs.bitAnd (Rs.bitOr (Rs.bitOr (Rs.shl 1 11) (Rs.shl 1 0)) (Rs.shl 1 1)) 32640) ≠ 0
    decide
  have arcF : ¬ (false = true) := by simp
  have nu : ¬ Rs.bitAnd 0 (GEOD_LONG_UNROLL (α := ℝ)) ≠ 0 := by
    show ¬ Rs.bitAnd 0 (Rs.shl 1 15) ≠ 0; decide
  intro t sig ssig2 csig2 cbet2 hne
  obtain ⟨p, hp⟩ : ∃ p, p = L.genposition 0 s want := ⟨_, rfl⟩
  rw [← hp]
  simp only [cbet2, csig2, ssig2, sig, t, lonOut] at hne ⊢
  clear cbet2 csig2 ssig2 sig t
  unfold GeodesicLine.genposition at hp
  simp -zeta -zetaHave only [id_run, id_pure, hcaps, om, arc, decide_false, din, not_false_eq_true, not_true_eq_false, or_true,
    or_false, false_or, ite_false, ite_true, arcF, n1, n2, y1, y2, n3, n4, nu, num_abs, num_gt, hf, Bool.false_eq_true, ne_eq] at hp
  simp only [id_run, id_pure, hcaps, om, arc, decide_false, din, not_false_eq_true, not_true_eq_false, or_true,
    or_false, false_or, ite_false, ite_true, arcF, n1, n2, y1, y2, n3, n4, nu, num_abs, num_gt, hf, num_add, num_mul,
    num_div, num_sub, num_neg, num_sin, num_cos, num_sqrt, num_hypot, num_eq, zero_lit, Bool.false_eq_true, ne_eq, hne] at hp
  by_cases az : Rs.bitAnd m (GEOD_AZIMUTH (α := ℝ)) = 0
  · simp only [az, not_true_eq_false, ite_false] at hp
    rw [hp]
    exact ⟨rfl, rfl, fun h => absurd az h⟩
  · simp only [az, not_false_eq_true, ite_true] at hp
    rw [hp]
    exact ⟨rfl, rfl, fun _ => rfl⟩

/-- `Geodesic::direct` is the place of the line. -/
theorem x3_l_direct (g : Geodesic ℝ) (lat1 lon1 azi1 s : ℝ) : g.direct lat1 lon1 azi1 s =
    (((GeodesicLine.plain g lat1 lon1 azi1).genposition 0 s 392).lat2, ((GeodesicLine.plain g lat1 lon1 azi1).genposition 0 s 392).lon2) := rfl

/-- `r` is the latitude, the longitude and the azimuth of the line at the distance `s`. -/
def AtDistance (L : GeodesicLine ℝ) (s : ℝ) (r : ℝ × ℝ × ℝ) : Prop :=
  let t := s / (L.b * (1.0 + L.a1m1))
  let sig := t - (-(sin_series (L.stau1 * cos t + L.ctau1 * sin t) (L.ctau1 * cos t - L.stau1 * sin t) L.c1pa
    (N_SERIES (α := ℝ))) - L.b11)
  let ssig2 := L.ssig1 * cos sig + L.csig1 * sin sig
  let csig2 := L.csig1 * cos sig - L.ssig1 * sin sig
  let cbet2 := √(L.salp0 ^ 2 + (L.calp0 * csig2) ^ 2)
  cbet2 ≠ 0 → r = (atan2dx (L.calp0 * ssig2) (L.f1 * cbet2), lonOut L sig ssig2 csig2, atan2dx L.salp0 (L.calp0 * csig2))

theorem x3_l_position (L : GeodesicLine ℝ) (hcaps : L.caps = 35723) (s : ℝ) (hf : ¬ (0.01 : ℝ) < |L.f|) :
    AtDistance L s (L.position_azimuth s) := by
  have want : Rs.bitOr (Rs.bitOr (GEOD_LATITUDE (α := ℝ)) (GEOD_LONGITUDE (α := ℝ))) (GEOD_AZIMUTH (α := ℝ)) = 904 := by
    show Rs.bitOr (Rs.bitOr (Rs.shl 1 7) (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3))) (Rs.shl 1 9) = 904
    decide
  unfold GeodesicLine.position_azimuth
  rw [want]
  intro h
  obtain ⟨p1, p2, p3⟩ := x3_l_place L hcaps s hf 904 896 (x3_l_only _ _ (Or.inl ⟨rfl, rfl⟩)) h
  exact Prod.ext p1 (Prod.ext p2 (p3 (by show Rs.bitAnd 896 (Rs.shl 1 9) ≠ 0; decide)))

theorem x3_l_directly (g : Geodesic ℝ) (lat1 lon1 azi1 s : ℝ) (hf : ¬ (0.01 : ℝ) < |g.f|) :
    AtDistance (GeodesicLine.plain g lat1 lon1 azi1) s ((g.direct lat1 lon1 azi1 s).1, (g.direct lat1 lon1 azi1 s).2,
      ((GeodesicLine.plain g lat1 lon1 azi1).position_azimuth s).2.2) := by
  have caps := (x3_l_start g lat1 lon1 azi1).1
  have flat := (x3_l_start g lat1 lon1 azi1).2.1
  rw [x3_l_direct]
  obtain ⟨L, hL⟩ : ∃ L, L = GeodesicLine.plain g lat1 lon1 azi1 := ⟨_, rfl⟩
  rw [← hL] at caps flat ⊢
  rw [← flat] at hf
  intro h
  obtain ⟨p1, p2, -⟩ := x3_l_place L caps s hf 392 384 (x3_l_only _ _ (Or.inr ⟨rfl, rfl⟩)) h
  exact Prod.ext p1 (Prod.ext p2 (congrArg (fun r => r.2.2) (x3_l_position _ caps s hf h)))

/-- What `Geodesic::new` stores for the half-axis `a` and the flattening `f`; `geodesic_new_fields` proves that it does. -/
structure Made (g : Geodesic ℝ) (a f : ℝ) : Prop where
  flat : g.f = f
  axes : g.f1 = 1 - f
  polar : g.b = a * (1 - f)
  second : g.ep2 = f * (2 - f) / (1 - f) ^ 2
  a3x : g.a3x = #[-3 / 128, (-2 * (f / (2 - f)) - 3) / 64, ((-(f / (2 - f)) - 3) * (f / (2 - f)) - 1) / 16,
    ((3 * (f / (2 - f)) - 1) * (f / (2 - f)) - 2) / 8, ((f / (2 - f)) - 1) / 2, 1]
  c3x : g.c3x = #[3 / 128, (2 * (f / (2 - f)) + 5) / 128, ((-1 * (f / (2 - f)) + 3) * (f / (2 - f)) + 3) / 64,
    ((-1 * (f / (2 - f)) + 0) * (f / (2 - f)) + 1) / 8, (-1 * (f / (2 - f)) + 1) / 4, 5 / 256, (1 * (f / (2 - f)) + 3) / 128,
    ((-3 * (f / (2 - f)) + -2) * (f / (2 - f)) + 3) / 64, ((1 * (f / (2 - f)) + -3) * (f / (2 - f)) + 2) / 32, 7 / 512,
    (-10 * (f / (2 - f)) + 9) / 384, ((5 * (f / (2 - f)) + -9) * (f / (2 - f)) + 5) / 192, 7 / 512, (-14 * (f / (2 - f)) + 7) / 512,
    21 / 2560]

theorem x3_r_polyvalx4 (p : Array ℝ) (x : ℝ) : polyvalx 4 p x =
    (((Rs.idx p 0 * x + Rs.idx p 1) * x + Rs.idx p 2) * x + Rs.idx p 3) * x + Rs.idx p 4 := by
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, x3_r_polyvalx_eq 4 (by simp [Rs.loopFuel])]
  simp only [x3_r_hornerSum_succ, x3_r_hornerSum_zero]; rfl

theorem x3_r_polyvalx5 (p : Array ℝ) (x : ℝ) : polyvalx 5 p x =
    ((((Rs.idx p 0 * x + Rs.idx p 1) * x + Rs.idx p 2) * x + Rs.idx p 3) * x + Rs.idx p 4) * x + Rs.idx p 5 := by
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, x3_r_polyvalx_eq 5 (by simp [Rs.loopFuel])]
  simp only [x3_r_hornerSum_succ, x3_r_hornerSum_zero]; rfl

theorem x3_r_a3f {g : Geodesic ℝ} {a f : ℝ} (h : Made g a f) (e : ℝ) : g.a3f e = A3 e (f / (2 - f)) := by
  have m : (-(2 ^ 31) : ℤ) ≤ 6 ∧ (6 : ℤ) ≤ 2 ^ 31 - 1 := by norm_num
  have six : (N_SERIES (α := ℝ)) = 6 := rfl
  simp only [Geodesic.a3f, six, m, and_self, ite_true, Except.toOption, Option.getD_some, show (6 : ℤ) - 1 = 5 from rfl]
  rw [x3_r_polyvalx5, h.a3x]
  obtain ⟨n, hn⟩ : ∃ n, n = f / (2 - f) := ⟨_, rfl⟩
  rw [← hn]
  have i4 (a b c d e f : ℝ) : Rs.idx #[a, b, c, d, e, f] 4 = e := rfl
  have i5 (a b c d e g : ℝ) : Rs.idx #[a, b, c, d, e, g] 5 = g := rfl
  simp only [idx0, idx1, idx2, idx3, i4, i5, A3, a3, ev]
  push_cast
  ring

theorem x3_r_c3f {g : Geodesic ℝ} {a f : ℝ} (h : Made g a f) (e : ℝ) : ∃ c0, g.c3f e (Array.replicate (Int.toNat (N_SERIES (α := ℝ))) (0.0 : ℝ)) =
    #[c0, C3 e (f / (2 - f)) 1, C3 e (f / (2 - f)) 2, C3 e (f / (2 - f)) 3, C3 e (f / (2 - f)) 4, C3 e (f / (2 - f)) 5] := by
  have six : (N_SERIES (α := ℝ)) = 6 := rfl
  have r : (Rs.rangeI 1 6).toList = [1, 2, 3, 4, 5] := by simp [Rs.rangeI, List.range_succ]
  have z : Array.replicate (Int.toNat 6) (0.0 : ℝ) = #[0, 0, 0, 0, 0, 0] := by rw [zero_lit]; rfl
  refine ⟨0, ?_⟩
  unfold Geodesic.c3f
  have t := h.c3x
  obtain ⟨n, hn⟩ : ∃ n, n = f / (2 - f) := ⟨_, rfl⟩
  rw [← hn] at t ⊢
  simp only [six, z, one_lit, ← Array.forIn_toList, r, List.forIn_cons, List.forIn_nil]
  simp [t, Rs.slice, Rs.idx, Rs.setIdx, x3_r_polyvalx0, x3_r_polyvalx1, x3_r_polyvalx2, x3_r_polyvalx3, x3_r_polyvalx4, Id.run, bind, pure,
    Except.toOption]
  simp only [C3, c3, ev]
  push_cast
  repeat' apply And.intro
  all_goals ring1

theorem x3_r_series5 (t : ℝ) (C : ℕ → ℝ) (c0 : ℝ) : sin_series (sin t) (cos t) #[c0, C 1, C 2, C 3, C 4, C 5]
    ((N_SERIES (α := ℝ)) - 1) = series5 C t := by
  rw [show (N_SERIES (α := ℝ)) - 1 = ((5 : ℕ) : ℤ) from rfl, x3_r_sin_series_eq]
  unfold series5
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  congr 1
  · interval_cases l <;> rfl
  · push_cast; congr 1; ring

/-- The start of the line, as the program computes it. -/
theorem x3_l_first (g : Geodesic ℝ) (lat1 lon1 azi1 : ℝ) :
    let L := GeodesicLine.plain g lat1 lon1 azi1
    let P := sincosdx (ang_round (lat_fix lat1))
    let N := norm2 (P.1 * g.f1) P.2
    let A := sincosdx (ang_round (ang_normalize azi1))
    let cb := Num.max tiny N.2
    let cs := if (¬ Num.eq N.1 (0.0 : ℝ)) ∨ (¬ Num.eq A.2 (0.0 : ℝ)) then cb * A.2 else (1.0 : ℝ)
    L.salp0 = A.1 * cb ∧ L.calp0 = Num.hypot A.2 (A.1 * N.1) ∧ L.ssig1 = (norm2 N.1 cs).1 ∧ L.csig1 = (norm2 N.1 cs).2 ∧
      L.somg1 = L.salp0 * N.1 ∧ L.comg1 = cs := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem x3_l_known (g : Geodesic ℝ) (lat1 lon1 azi1 : ℝ) (hl : |lat1| ≤ 90) (hc : (tiny : ℝ) ≤ cosReduced g.f1 lat1) :
    let L := GeodesicLine.plain g lat1 lon1 azi1
    let al := azi1 * (π / 180)
    let cs := if ¬ sinReduced g.f1 lat1 = 0 ∨ ¬ cos al = 0 then cosReduced g.f1 lat1 * cos al else 1
    L.salp0 = sin al * cosReduced g.f1 lat1 ∧
      L.calp0 = √(cos al ^ 2 + (sin al * sinReduced g.f1 lat1) ^ 2) ∧
      L.ssig1 = (norm2 (sinReduced g.f1 lat1) cs).1 ∧ L.csig1 = (norm2 (sinReduced g.f1 lat1) cs).2 ∧
      L.somg1 = L.salp0 * sinReduced g.f1 lat1 ∧ L.comg1 = cs := by
  intro L al cs
  obtain ⟨-, k, ek⟩ := x3_d_ang_normalize_spec azi1
  have ea : ang_normalize azi1 * (π / 180) = al - k * (2 * π) := by
    rw [ek]; show _ = azi1 * (π / 180) - _; ring
  have azs : sincosdx (ang_round (ang_normalize azi1)) = (sin al, cos al) := by
    rw [x3_d_ang_round_eq, x3_d_sincosdx_eq, ea, sin_sub_int_mul_two_pi, cos_sub_int_mul_two_pi]
  have lat : sincosdx (ang_round (lat_fix lat1)) = (sin (lat1 * (π / 180)), cos (lat1 * (π / 180))) := by
    rw [x3_d_lat_fix lat1 hl, x3_d_ang_round_eq, x3_d_sincosdx_eq]
  have nn : norm2 (sin (lat1 * (π / 180)) * g.f1) (cos (lat1 * (π / 180))) = (sinReduced g.f1 lat1, cosReduced g.f1 lat1) := by
    simp only [norm2, id_run, id_pure, num_hypot, num_div, sinReduced, cosReduced]
    rw [show (sin (lat1 * (π / 180)) * g.f1) ^ 2 + cos (lat1 * (π / 180)) ^ 2 =
      cos (lat1 * (π / 180)) ^ 2 + (g.f1 * sin (lat1 * (π / 180))) ^ 2 by ring, mul_comm (sin _) g.f1]
  have mx : max (tiny : ℝ) (cosReduced g.f1 lat1) = cosReduced g.f1 lat1 := max_eq_right hc
  have key := x3_l_first g lat1 lon1 azi1
  simp only [azs, lat, nn, num_max, mx, num_mul, num_hypot, num_eq, zero_lit, one_lit] at key
  exact key

variable {g ep sa ca : ℝ}

theorem x3_t_third {f : ℝ} (hf : |f| ≤ 1 / 100) (h : Arc (1 - f) ep sa ca) :
    -1 < ca ^ 2 * ep ∧ |third (ca ^ 2 * ep)| ≤ |f / (2 - f)| := by
  have w := (h.x3_speedB (π / 2))
  rw [sin_pi_div_two, one_pow, mul_one] at w
  have k0 : 0 < 1 + ca ^ 2 * ep := by rw [← w.2]; exact pow_pos w.1 2
  refine ⟨by linarith, ?_⟩
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 + ca ^ 2 * ep) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.mpr k0
  have r2 : r ^ 2 = 1 + ca ^ 2 * ep := by rw [hr]; exact sq_sqrt k0.le
  have e : third (ca ^ 2 * ep) = (r - 1) / (r + 1) := by
    unfold third
    rw [← hr, show ca ^ 2 * ep = r ^ 2 - 1 by linarith, show 2 * (1 + r) + (r ^ 2 - 1) = (r + 1) * (r + 1) by ring,
      show r ^ 2 - 1 = (r - 1) * (r + 1) by ring, mul_div_mul_right _ _ (by positivity)]
  have g0 := h.g0
  have ca1 : ca ^ 2 ≤ 1 := by nlinarith [h.one, sq_nonneg sa]
  have m : ((1 - f) * r) ^ 2 = (1 - f) ^ 2 + ca ^ 2 * (1 - (1 - f) ^ 2) := by
    rw [mul_pow, r2]; linear_combination ca ^ 2 * h.ep
  have c0 := sq_nonneg ca
  have rg : 0 < (1 - f) * r := by positivity
  rw [e, abs_div, abs_div, abs_of_pos (show 0 < r + 1 by linarith), abs_of_pos (show 0 < 2 - f by linarith),
    div_le_div_iff₀ (by linarith) (by linarith)]
  rcases le_or_gt 0 f with z | z
  · have u : (1 - f) * r ≤ 1 := by
      refine (sq_le_sq₀ rg.le zero_le_one).mp ?_
      rw [m]; nlinarith [mul_nonneg (show 0 ≤ 1 - ca ^ 2 by linarith) (show 0 ≤ 1 - (1 - f) ^ 2 by nlinarith)]
    have v : 1 ≤ r := by
      refine (sq_le_sq₀ zero_le_one r0.le).mp ?_
      have : 0 ≤ ep := by
        by_contra n
        have := h.ep
        nlinarith [mul_pos (pow_pos g0 2) (show 0 < -ep by linarith)]
      rw [r2]; nlinarith [mul_nonneg c0 this]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg z]
    nlinarith
  · have u : 1 ≤ (1 - f) * r := by
      refine (sq_le_sq₀ zero_le_one rg.le).mp ?_
      rw [m]; nlinarith [mul_nonneg (show 0 ≤ 1 - ca ^ 2 by linarith) (show 0 ≤ (1 - f) ^ 2 - 1 by nlinarith)]
    have v : r ≤ 1 := by
      refine (sq_le_sq₀ r0.le zero_le_one).mp ?_
      have : ep ≤ 0 := by
        by_contra n
        have := h.ep
        nlinarith [mul_pos (pow_pos g0 2) (show 0 < ep by linarith)]
      rw [r2]; nlinarith [mul_nonneg c0 (show 0 ≤ -ep by linarith)]
    rw [abs_of_nonpos (by linarith), abs_of_neg z]
    nlinarith

/-- The longitude on the auxiliary sphere. -/
def lonSphere (sa ca t0 t : ℝ) : ℝ := ∫ u in t0..t, sa / cosB sa ca u ^ 2

theorem Numbers.x3_sphere_cont (h : Numbers g ep sa ca) : Continuous fun u => sa / cosB sa ca u ^ 2 := by
  refine Continuous.div continuous_const ?_ fun u => (pow_pos (h.x3_cosB u).1 2).ne'
  unfold cosB; fun_prop

theorem Numbers.x3_sphere (h : Numbers g ep sa ca) (t0 t : ℝ) :
    cos t = cosB sa ca t / cosB sa ca t0 * (cos t0 * cos (lonSphere sa ca t0 t) - sa * sin t0 * sin (lonSphere sa ca t0 t)) ∧
      sa * sin t = cosB sa ca t / cosB sa ca t0 * (sa * sin t0 * cos (lonSphere sa ca t0 t) + cos t0 * sin (lonSphere sa ca t0 t)) := by
  have dl (u : ℝ) : HasDerivAt (lonSphere sa ca t0) (sa / cosB sa ca u ^ 2) u := (h.x3_sphere_cont.integral_hasStrictDerivAt t0 u).hasDerivAt
  have cc (u : ℝ) : cosB sa ca u ^ 2 = cos u ^ 2 + sa ^ 2 * sin u ^ 2 := by
    rw [(h.x3_cosB u).2, mul_pow, show ca ^ 2 = 1 - sa ^ 2 by linarith [h.one]]
    linear_combination -(sa ^ 2) * sin_sq_add_cos_sq u
  have c1 (u : ℝ) : HasDerivAt (fun u => (cos u * cos (lonSphere sa ca t0 u) + sa * sin u * sin (lonSphere sa ca t0 u)) / cosB sa ca u) 0 u := by
    have c0 := (h.x3_cosB u).1
    refine (((((hasDerivAt_cos u).fun_mul (dl u).cos)).fun_add (((hasDerivAt_sin u).const_mul sa).fun_mul (dl u).sin)).fun_div
      (h.x3_slopes u).1 c0.ne').congr_deriv ?_
    rw [div_eq_zero_iff]; left
    rw [show ca ^ 2 = 1 - sa ^ 2 by linarith [h.one]]
    have k := cc u
    obtain ⟨C, hC⟩ : ∃ C, C = cosB sa ca u := ⟨_, rfl⟩
    rw [← hC] at c0 k ⊢
    field_simp
    have := sin_sq_add_cos_sq u
    linear_combination (-(sin u * cos (lonSphere sa ca t0 u)) + sa * cos u * sin (lonSphere sa ca t0 u)) * k + (-(sa ^ 2 * sin u * cos (lonSphere sa ca t0 u)) + sa * cos u * sin (lonSphere sa ca t0 u)) * this
  have c2 (u : ℝ) : HasDerivAt (fun u => (sa * sin u * cos (lonSphere sa ca t0 u) - cos u * sin (lonSphere sa ca t0 u)) / cosB sa ca u) 0 u := by
    have c0 := (h.x3_cosB u).1
    refine ((((((hasDerivAt_sin u).const_mul sa).fun_mul (dl u).cos)).fun_sub ((hasDerivAt_cos u).fun_mul (dl u).sin)).fun_div
      (h.x3_slopes u).1 c0.ne').congr_deriv ?_
    rw [div_eq_zero_iff]; left
    rw [show ca ^ 2 = 1 - sa ^ 2 by linarith [h.one]]
    have k := cc u
    obtain ⟨C, hC⟩ : ∃ C, C = cosB sa ca u := ⟨_, rfl⟩
    rw [← hC] at c0 k ⊢
    field_simp
    have := sin_sq_add_cos_sq u
    linear_combination (sa * cos u * cos (lonSphere sa ca t0 u) + sin u * sin (lonSphere sa ca t0 u)) * k + (sa * cos u * cos (lonSphere sa ca t0 u) + sa ^ 2 * sin u * sin (lonSphere sa ca t0 u)) * this
  have z : lonSphere sa ca t0 t0 = 0 := by simp [lonSphere]
  have k1 := is_const_of_deriv_eq_zero (fun u => (c1 u).differentiableAt) (fun u => (c1 u).deriv) t t0
  have k2 := is_const_of_deriv_eq_zero (fun u => (c2 u).differentiableAt) (fun u => (c2 u).deriv) t t0
  simp only [z, cos_zero, sin_zero, mul_one, mul_zero, add_zero, sub_zero] at k1 k2
  have p := (h.x3_cosB t).1
  have p0 := (h.x3_cosB t0).1
  have o := sin_sq_add_cos_sq (lonSphere sa ca t0 t)
  rw [div_eq_div_iff p.ne' p0.ne'] at k1 k2
  constructor
  · rw [div_mul_eq_mul_div, eq_div_iff p0.ne']
    linear_combination cos (lonSphere sa ca t0 t) * k1 - sin (lonSphere sa ca t0 t) * k2 - cos t * cosB sa ca t0 * o
  · rw [div_mul_eq_mul_div, eq_div_iff p0.ne']
    linear_combination sin (lonSphere sa ca t0 t) * k1 + cos (lonSphere sa ca t0 t) * k2 - sa * sin t * cosB sa ca t0 * o

/-- The two longitudes differ by the integral of the program. -/
theorem Numbers.x3_lon_gap {f : ℝ} (h : Numbers (1 - f) ep sa ca) (l0 t0 t : ℝ) :
    lonAt (1 - f) ep sa ca l0 t0 t = l0 + lonSphere sa ca t0 t -
      f * sa * ∫ u in t0..t, (2 - f) / (1 + (1 - f) * √(1 + ca ^ 2 * ep * sin u ^ 2)) := by
  have i1 : Continuous fun u => (1 - f) * sa * speedB ep ca u / cosB sa ca u ^ 2 := by
    refine Continuous.div ?_ ?_ fun u => (pow_pos (h.x3_cosB u).1 2).ne'
    · unfold speedB; fun_prop
    · unfold cosB; fun_prop
  have e : ∫ u in t0..t, f * sa * ((2 - f) / (1 + (1 - f) * √(1 + ca ^ 2 * ep * sin u ^ 2))) =
      ∫ u in t0..t, (sa / cosB sa ca u ^ 2 - (1 - f) * sa * speedB ep ca u / cosB sa ca u ^ 2) := by
    congr 1; funext u
    obtain ⟨c0, c2⟩ := h.x3_cosB u
    obtain ⟨w0, w2⟩ := h.x3_speedB u
    change f * sa * ((2 - f) / (1 + (1 - f) * speedB ep ca u)) = _
    have p : 0 < 1 + (1 - f) * speedB ep ca u := by have := mul_pos h.g0 w0; linarith
    have q2 := cos_sq' u
    have key : f * (2 - f) * cosB sa ca u ^ 2 = 1 - ((1 - f) * speedB ep ca u) ^ 2 := by
      rw [mul_pow, w2, c2, mul_pow, q2]
      linear_combination f * (2 - f) * h.one + ca ^ 2 * sin u ^ 2 * h.ep
    rw [← sub_div, eq_div_iff (by positivity), mul_div_assoc', div_mul_eq_mul_div, div_eq_iff p.ne']
    linear_combination sa * key
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (h.x3_sphere_cont.intervalIntegrable _ _) (i1.intervalIntegrable _ _)] at e
  rw [e, lonAt, lonSphere]
  ring

theorem x3_t_atan (y x : ℝ) (h : x ≠ 0 ∨ y ≠ 0) : cos (Num.atan2 y x) = x / √(x ^ 2 + y ^ 2) ∧ sin (Num.atan2 y x) = y / √(x ^ 2 + y ^ 2) := by
  have nz : (⟨x, y⟩ : ℂ) ≠ 0 := by
    intro e
    rcases h with h | h
    · exact h (congrArg Complex.re e)
    · exact h (congrArg Complex.im e)
  rw [num_atan2, Complex.cos_arg nz, Complex.sin_arg, Complex.norm_eq_sqrt_sq_add_sq]
  exact ⟨rfl, rfl⟩

/-- The program's difference of longitudes on the auxiliary sphere. -/
theorem Numbers.x3_omega (h : Numbers g ep sa ca) (t0 t : ℝ) {q somg comg : ℝ} (hq : 0 < q) (h1 : somg = q * (sa * sin t0)) (h2 : comg = q * cos t0) :
    let w := Num.atan2 (sa * sin t * comg - cos t * somg) (cos t * comg + sa * sin t * somg)
    cos w = cos (lonSphere sa ca t0 t) ∧ sin w = sin (lonSphere sa ca t0 t) := by
  intro w
  obtain ⟨e1, e2⟩ := h.x3_sphere t0 t
  obtain ⟨p, -⟩ := h.x3_cosB t
  obtain ⟨p0, c0⟩ := h.x3_cosB t0
  have o := sin_sq_add_cos_sq (lonSphere sa ca t0 t)
  have cc : cosB sa ca t0 ^ 2 = cos t0 ^ 2 + sa ^ 2 * sin t0 ^ 2 := by
    rw [c0, mul_pow, show ca ^ 2 = 1 - sa ^ 2 by linarith [h.one]]
    linear_combination -(sa ^ 2) * sin_sq_add_cos_sq t0
  obtain ⟨m, hm⟩ : ∃ m, m = q * cosB sa ca t * cosB sa ca t0 := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; positivity
  have x : cos t * comg + sa * sin t * somg = m * cos (lonSphere sa ca t0 t) := by
    rw [e1, e2, h1, h2, hm, show cosB sa ca t / cosB sa ca t0 = cosB sa ca t * cosB sa ca t0 / cosB sa ca t0 ^ 2 by field_simp]
    field_simp
    rw [cc]; ring
  have y : sa * sin t * comg - cos t * somg = m * sin (lonSphere sa ca t0 t) := by
    rw [e1, e2, h1, h2, hm, show cosB sa ca t / cosB sa ca t0 = cosB sa ca t * cosB sa ca t0 / cosB sa ca t0 ^ 2 by field_simp]
    field_simp
    rw [cc]; ring
  have n : √((m * cos (lonSphere sa ca t0 t)) ^ 2 + (m * sin (lonSphere sa ca t0 t)) ^ 2) = m := by
    rw [show (m * cos (lonSphere sa ca t0 t)) ^ 2 + (m * sin (lonSphere sa ca t0 t)) ^ 2 = m ^ 2 by linear_combination m ^ 2 * o, sqrt_sq m0.le]
  have nz : m * cos (lonSphere sa ca t0 t) ≠ 0 ∨ m * sin (lonSphere sa ca t0 t) ≠ 0 := by
    by_contra q
    rw [not_or, not_not, not_not] at q
    rw [q.1, q.2] at n; norm_num at n; linarith
  obtain ⟨a1, a2⟩ := x3_t_atan _ _ nz
  simp only [w]
  rw [x, y, a1, a2, n]
  exact ⟨mul_div_cancel_left₀ _ m0.ne', mul_div_cancel_left₀ _ m0.ne'⟩

variable {ep sa ca : ℝ}

theorem x3_j_size {e x : ℝ} (he : |e| ≤ x) (hx : x ≤ 1 / 100) (t : ℝ) :
    |series (C1 e) t| ≤ 1 / 100 ∧ |series (C1p e) t| ≤ 1 / 100 ∧ 99 / 100 ≤ A1 e ∧ A1 e ≤ 102 / 100 := by
  have x0 : 0 ≤ x := (abs_nonneg e).trans he
  have z : |(0 : ℝ)| ≤ x := by simpa using x0
  obtain ⟨e0, e1⟩ := abs_le.mp (he.trans hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have term (l : ℕ) (K : ℚ) (h : small (l + 1) K (c1 (l + 1)) = true) (D : ℝ) (hD : (K : ℝ) * (1 / 100) ^ (l + 1) ≤ D) :
        |C1 e (l + 1) * sin (((l + 1 : ℕ) : ℝ) * (2 * t))| ≤ D := by
      have a := x3_p_small (c := 0) (n := 0) he z hx (by simp) _ _ _ h
      change |C1 e (l + 1)| ≤ _ at a
      have K0 : (0 : ℝ) ≤ K := by
        have := h
        simp only [small, Bool.and_eq_true, decide_eq_true_eq] at this
        have f : ∀ A : List Mono, (0 : ℚ) ≤ A.foldr (fun a s => |a.1| * (1 / 100) ^ (a.2.1 + a.2.2.2 - (l + 1)) + s) 0 := by
          intro A
          induction A with
          | nil => simp
          | cons a A ih => rw [List.foldr_cons]; positivity
        exact_mod_cast (f _).trans this.2
      rw [abs_mul]
      calc _ ≤ (K * x ^ (l + 1)) * 1 := by gcongr; exact abs_sin_le_one _
        _ ≤ K * (1 / 100) ^ (l + 1) * 1 := by gcongr
        _ ≤ D := by rw [mul_one]; exact hD
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := x3_p_c1
    have t1 := abs_le.mp (term 0 _ k1 0.0051 (by norm_num))
    have t2 := abs_le.mp (term 1 _ k2 0.0001 (by norm_num))
    have t3 := abs_le.mp (term 2 _ k3 0.0001 (by norm_num))
    have t4 := abs_le.mp (term 3 _ k4 0.0001 (by norm_num))
    have t5 := abs_le.mp (term 4 _ k5 0.0001 (by norm_num))
    have t6 := abs_le.mp (term 5 _ k6 0.0001 (by norm_num))
    unfold series
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at t1 ⊢
    rw [abs_le]
    norm_num at t1 t2 t3 t4 t5 t6 ⊢
    constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2]
  · have h2 := x3_p_small (n := 0) he z hx (abs_cos_le_one (2 * t)) 1 _ _ x3_p_back_size
    have hb := x3_s_back_eq e t
    push_cast at h2
    have : |2 * series (C1p e) t| ≤ 1 * (102 / 100 * x ^ 1) := by
      rw [hb, abs_mul]; gcongr; exact abs_sin_le_one _
    rw [abs_mul, abs_two] at this
    linarith
  · unfold A1
    rw [le_div_iff₀ (by linarith)]
    have a2 : 0 ≤ e ^ 2 := by positivity
    have a4 : 0 ≤ e ^ 4 := by positivity
    have a6 : 0 ≤ e ^ 6 := by positivity
    linarith
  · unfold A1
    have a2 : e ^ 2 ≤ 1 / 10000 := by have := sq_le_sq' e0 e1; norm_num at this ⊢; linarith
    have a4 : e ^ 4 ≤ 1 / 10000 := by
      calc e ^ 4 = e ^ 2 * e ^ 2 := by ring
        _ ≤ 1 / 10000 * 1 := by gcongr; linarith
        _ = _ := by norm_num
    have a6 : e ^ 6 ≤ 1 / 10000 := by
      calc e ^ 6 = e ^ 4 * e ^ 2 := by ring
        _ ≤ 1 / 10000 * 1 := by gcongr; linarith
        _ = _ := by norm_num
    rw [div_le_iff₀ (by linarith)]
    linarith

theorem x3_j_unit {y x : ℝ} (h : y ≠ 0 ∨ x ≠ 0) : ∃ t, sin t = (norm2 y x).1 ∧ cos t = (norm2 y x).2 := by
  obtain ⟨a, b⟩ := x3_t_atan y x h.symm
  refine ⟨Num.atan2 y x, ?_, ?_⟩
  · rw [b]; simp only [norm2, id_run, id_pure, num_hypot, num_div]; rw [add_comm]
  · rw [a]; simp only [norm2, id_run, id_pure, num_hypot, num_div]; rw [add_comm]

theorem x3_j_ends {u e m g2 : ℝ} (hf : 0 < g2) {C : ℝ} (C0 : 0 < C) (C2 : C ^ 2 = e ^ 2 + m ^ 2) (one : u ^ 2 + C ^ 2 = 1) :
    cosReduced g2 (atan2dx u (g2 * C)) = C ∧ sinReduced g2 (atan2dx u (g2 * C)) = u ∧
      cosReduced g2 (atan2dx u (g2 * C)) * sin (atan2dx e m * (π / 180)) = e ∧
      cosReduced g2 (atan2dx u (g2 * C)) * cos (atan2dx e m * (π / 180)) = m := by
  obtain ⟨c1, s1⟩ := x3_d_atan u (g2 * C) (Or.inl (mul_pos hf C0).ne')
  have nz : m ≠ 0 ∨ e ≠ 0 := by
    by_contra q
    rw [not_or, not_not, not_not] at q
    rw [q.1, q.2] at C2
    have := pow_pos C0 2
    linarith
  obtain ⟨c2, s2⟩ := x3_d_atan e m nz
  have r : √(m ^ 2 + e ^ 2) = C := by rw [add_comm, ← C2, sqrt_sq C0.le]
  rw [r] at c2 s2
  obtain ⟨D, hD⟩ : ∃ D, D = √((g2 * C) ^ 2 + u ^ 2) := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; exact sqrt_pos.mpr (by positivity)
  rw [← hD] at c1 s1
  have den : √(cos (atan2dx u (g2 * C) * (π / 180)) ^ 2 + (g2 * sin (atan2dx u (g2 * C) * (π / 180))) ^ 2) = g2 / D := by
    rw [c1, s1, show (g2 * C / D) ^ 2 + (g2 * (u / D)) ^ 2 = (g2 / D) ^ 2 * (u ^ 2 + C ^ 2) by ring, one, mul_one,
      sqrt_sq (by positivity)]
  have cr : cosReduced g2 (atan2dx u (g2 * C)) = C := by
    unfold cosReduced; rw [den, c1]; field_simp
  have sr : sinReduced g2 (atan2dx u (g2 * C)) = u := by
    unfold sinReduced; rw [den, s1]; field_simp
  refine ⟨cr, sr, ?_, ?_⟩
  · rw [cr, s2, mul_div_cancel₀ _ C0.ne']
  · rw [cr, c2, mul_div_cancel₀ _ C0.ne']

/-- The path is a geodesic in the sense above. -/
theorem Numbers.x3_geodesic {f ep sa ca a : ℝ} (N : Numbers (1 - f) ep sa ca) (ha : 0 < a) (l0 t0 : ℝ) :
    IsGeodesic a f (pathP a (1 - f) ep sa ca l0 t0) (pathT (1 - f) ep sa ca l0 t0) (fun t => a * (1 - f) * speedB ep ca t) := by
  have g0 := N.g0
  refine ⟨fun t => ?_, fun t => (N.x3_path ha l0 t0 t).1, fun t => (N.x3_path ha l0 t0 t).2.1, fun t => ?_⟩
  · have := (N.x3_speedB t).1; positivity
  · obtain ⟨C0, C2⟩ := N.x3_cosB t
    have one : (ca * sin t) ^ 2 + cosB sa ca t ^ 2 = 1 := by
      rw [C2]; linear_combination ca ^ 2 * sin_sq_add_cos_sq t + N.one
    obtain ⟨e1, e2, e3, e4⟩ := x3_j_ends g0 C0 C2 one
    obtain ⟨lat, hlat⟩ : ∃ lat, lat = atan2dx (ca * sin t) ((1 - f) * cosB sa ca t) := ⟨_, rfl⟩
    obtain ⟨azi, hazi⟩ : ∃ azi, azi = atan2dx sa (ca * cos t) := ⟨_, rfl⟩
    rw [← hlat] at e1 e2 e3 e4
    rw [← hazi] at e3 e4
    obtain ⟨lon, hlon⟩ : ∃ lon, lon = lonAt (1 - f) ep sa ca l0 t0 t / (π / 180) := ⟨_, rfl⟩
    have hp : π / 180 ≠ 0 := by positivity
    have hl : lon * (π / 180) = lonAt (1 - f) ep sa ca l0 t0 t := by rw [hlon, div_mul_cancel₀ _ hp]
    obtain ⟨p1, -⟩ := N.x3_arrive (a := a) rfl l0 t0 t lon lat azi (by rw [hl]; exact ⟨rfl, rfl⟩) e3 e4 e2 (by rw [e1]; exact C0)
    refine ⟨lon, lat, -((1 + ca ^ 2 * ep) / speedB ep ca t ^ 3) * ((1 - f) / √(cos (lat * (π / 180)) ^ 2 + ((1 - f) * sin (lat * (π / 180))) ^ 2)),
      p1, (N.x3_path ha l0 t0 t).2.2.congr_deriv ?_⟩
    rw [← e1, ← e2, ← hl]
    simp only [up, cosReduced, sinReduced, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring

theorem Numbers.x3_j_omega {g : ℝ} (N : Numbers g ep sa ca) (t1 u : ℝ) {sb cb al cs so co S C : ℝ} (ca0 : 0 ≤ ca) (hz : sin al ≠ 0)
    (ca2 : ca ^ 2 = cos al ^ 2 + (sin al * sb) ^ 2) (hcs : cs = if ¬ sb = 0 ∨ ¬ cos al = 0 then cb * cos al else 1)
    (n1 : ca * S = sb) (n2 : ca * C = cb * cos al) (k3 : sin t1 = (norm2 sb cs).1) (k4 : cos t1 = (norm2 sb cs).2)
    (st1 : sin t1 = S) (ct1 : cos t1 = C) (k5 : so = sa * sb) (k6 : co = cs) :
    cos (Num.atan2 (sa * sin u * co - cos u * so) (cos u * co + sa * sin u * so)) = cos (lonSphere sa ca t1 u) ∧
      sin (Num.atan2 (sa * sin u * co - cos u * so) (cos u * co + sa * sin u * so)) = sin (lonSphere sa ca t1 u) := by
  by_cases d : ¬ sb = 0 ∨ ¬ cos al = 0
  · have cp : 0 < ca := by
      refine lt_of_le_of_ne ca0 fun z => ?_
      rw [← z] at ca2
      rcases d with d | d
      · have := pow_pos (abs_pos.mpr (mul_ne_zero hz d)) 2
        rw [sq_abs] at this
        linarith [sq_nonneg (cos al)]
      · have := pow_pos (abs_pos.mpr d) 2
        rw [sq_abs] at this
        linarith [sq_nonneg (sin al * sb)]
    exact N.x3_omega t1 u cp (by rw [k5, st1, ← n1]; ring) (by rw [k6, hcs, ite_eq_left d, ct1]; exact n2.symm)
  · have x1 : cs = 1 := by rw [hcs, ite_eq_right d]
    rw [not_or, not_not, not_not] at d
    have x2 : sin t1 = 0 := by rw [k3, d.1]; simp [norm2]
    have x3 : cos t1 = 1 := by rw [k4, d.1, x1]; simp [norm2]
    exact N.x3_omega t1 u one_pos (by rw [k5, d.1, x2]; ring) (by rw [k6, x1, x3]; ring)

theorem x3_j_arc {a f e n s t t1 b11 z sig : ℝ} (small : |e| ≤ n) (n1 : n ≤ 1 / 100) (ha : 0 < a) (g0 : 0 < 1 - f)
    (ht : t = s / (a * (1 - f) * A1 e)) (hb : b11 = series (C1 e) t1) (hsig : sig = t - (-series (C1p e) z - b11)) :
    a * (1 - f) * A1 e * t = s ∧ a * (1 - f) * |t| ≤ 1.02 * |s| ∧ |sig| ≤ |t| + 0.02 := by
  obtain ⟨z1, -, z3, -⟩ := x3_j_size small n1 t1
  obtain ⟨-, z5, -, -⟩ := x3_j_size small n1 z
  have A0 : 0 < A1 e := by linarith
  have ts : a * (1 - f) * A1 e * t = s := by rw [ht]; field_simp
  refine ⟨ts, ?_, ?_⟩
  · have h : A1 e * (a * (1 - f) * |t|) = |s| := by rw [← ts, abs_mul, abs_of_pos (show 0 < a * (1 - f) * A1 e by positivity)]; ring
    have q : 0 ≤ a * (1 - f) * |t| := by positivity
    have := mul_le_mul_of_nonneg_right z3 q
    have := abs_nonneg s
    norm_num
    linarith
  · rw [hsig, hb]
    have p1 := abs_le.mp z1
    have p5 := abs_le.mp z5
    have p0 := neg_abs_le t
    have p2 := le_abs_self t
    rw [abs_le]
    norm_num
    constructor <;> linarith [p1.1, p1.2, p5.1, p5.2]

theorem Arc.x3_j_length {a f e n s t t1 u b11 : ℝ} (N : Arc (1 - f) ep sa ca) (kk : -1 < ca ^ 2 * ep) (ha : 0 < a) (hf : |f| ≤ 1 / 100)
    (he : e = third (ca ^ 2 * ep)) (small : |e| ≤ n) (n1 : n ≤ 1 / 100) (hb : b11 = series (C1 e) t1)
    (us : t1 + b11 + t + series (C1p e) (t1 + b11 + t) = u) (ts : a * (1 - f) * A1 e * t = s)
    (tb : a * (1 - f) * |t| ≤ 1.02 * |s|) (sb1 : |u - t1| ≤ |t| + 0.02) :
    |a * (1 - f) * (∫ x in t1..u, speedB ep ca x) - s| ≤ n ^ 7 * (240 * a + 12 * |s|) := by
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 := N.g0
  have n0 : 0 ≤ n := (abs_nonneg _).trans small
  have n7 : 0 ≤ n ^ 7 := by positivity
  obtain ⟨-, -, z3, z4⟩ := x3_j_size small n1 t1
  have len := x3_s_length kk (by rw [← he]; exact small) n1 t1 u
  have bk := x3_s_back small n1 (t1 + b11 + t)
  rw [← he] at len
  change |_ - _ - ∫ x in t1..u, speedB ep ca x| ≤ _ at len
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ x in t1..u, speedB ep ca x := ⟨_, rfl⟩
  rw [← hI] at len ⊢
  rw [us] at bk
  have split : a * (1 - f) * I - s = a * (1 - f) * (A1 e * (u + series (C1 e) u - (t1 + b11 + t)) - (seriesLength e u - seriesLength e t1 - I)) := by
    unfold seriesLength
    rw [hb]
    linear_combination ts
  rw [split, abs_mul, abs_of_pos (show 0 < a * (1 - f) by positivity)]
  have first : |A1 e * (u + series (C1 e) u - (t1 + b11 + t))| ≤ 1.02 * (230 * n ^ 7) := by
    rw [abs_mul, abs_of_pos (show 0 < A1 e by linarith)]
    exact mul_le_mul (by norm_num at z4 ⊢; exact z4) bk (abs_nonneg _) (by norm_num)
  have second : |seriesLength e u - seriesLength e t1 - I| ≤ 11 * n ^ 7 * (|t| + 0.02) :=
    len.trans (mul_le_mul_of_nonneg_left sb1 (by positivity))
  calc _ ≤ a * (1 - f) * (1.02 * (230 * n ^ 7) + 11 * n ^ 7 * (|t| + 0.02)) :=
        mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add first second)) (by positivity)
    _ = n ^ 7 * (a * (1 - f) * 234.82 + 11 * (a * (1 - f) * |t|)) := by ring
    _ ≤ n ^ 7 * (240 * a + 12 * |s|) := by
        refine mul_le_mul_of_nonneg_left ?_ n7
        have q := mul_le_mul_of_nonneg_left (show 1 - f ≤ 101 / 100 by linarith) ha.le
        have := abs_nonneg s
        norm_num at tb ⊢
        linarith

theorem Numbers.x3_j_lon {a f e n nn s t t1 u sig : ℝ} (N : Numbers (1 - f) ep sa ca) (kk : -1 < ca ^ 2 * ep) (ha : 0 < a) (hf : |f| ≤ 1 / 100)
    (he : e = third (ca ^ 2 * ep)) (small : |e| ≤ |f / (2 - f)|) (n1 : |f / (2 - f)| ≤ 1 / 100) (hnn : nn = f / (2 - f)) (hu : u - t1 = sig) (l0 : ℝ)
    (tb : a * (1 - f) * |t| ≤ 1.02 * |s|) (sb1 : |sig| ≤ |t| + 0.02) (hn : n = |f / (2 - f)|) :
    |l0 + lonSphere sa ca t1 u - f * sa * (∫ x in t1..u, (2 - f) / (1 + (1 - f) * √(1 + ca ^ 2 * ep * sin x ^ 2))) -
      (l0 + lonSphere sa ca t1 u + -f * sa * A3 e nn * (sig + (series5 (C3 e nn) u - series5 (C3 e nn) t1)))| ≤
      |f| * n ^ 6 * (1 + 38 * |s| / a) := by
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have lon := x3_s_lon kk (by rw [← he]; exact small) n1 le_rfl (by linarith) t1 u
  rw [← he, ← hnn, hu] at lon
  rw [← hnn] at hn
  rw [← hn] at lon
  have n0 : 0 ≤ n := by rw [hn]; exact abs_nonneg _
  have n6 : 0 ≤ n ^ 6 := by positivity
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ x in t1..u, (2 - f) / (1 + (1 - f) * √(1 + ca ^ 2 * ep * sin x ^ 2)) := ⟨_, rfl⟩
  rw [← hI] at lon ⊢
  rw [show l0 + lonSphere sa ca t1 u - f * sa * I - (l0 + lonSphere sa ca t1 u +
    -f * sa * A3 e nn * (sig + (series5 (C3 e nn) u - series5 (C3 e nn) t1))) = f * sa * (seriesLon e nn u - seriesLon e nn t1 - I) by
      unfold seriesLon; rw [← hu]; ring]
  have sa1 : |sa| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by rw [← pow_two]; linarith [N.one, sq_nonneg ca])
  have tb' : |t| ≤ 1.04 * |s| / a := by
    rw [le_div_iff₀ ha]
    have : 0 ≤ a * |t| := by positivity
    have q := mul_le_mul_of_nonneg_right (show 99 / 100 ≤ 1 - f by linarith) this
    rw [show (1 - f) * (a * |t|) = a * (1 - f) * |t| by ring] at q
    norm_num at tb q ⊢
    linarith [abs_nonneg s]
  have last : |seriesLon e nn u - seriesLon e nn t1 - I| ≤ 36 * n ^ 6 * (1.04 * |s| / a + 0.02) :=
    lon.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  rw [abs_mul, abs_mul]
  calc _ ≤ |f| * 1 * (36 * n ^ 6 * (1.04 * |s| / a + 0.02)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left sa1 (abs_nonneg f)) last (abs_nonneg _) (by positivity)
    _ = |f| * n ^ 6 * (0.72 + 37.44 * |s| / a) := by ring
    _ ≤ _ := by gcongr <;> norm_num

/-- The place `(lat2, lon2)` and the azimuth `azi2` are the end of a true geodesic of the ellipsoid that leaves `(lat1, lon1)` in
the azimuth `azi1`, all in degrees. Its length is `s` to `240 a n⁷ + 12 |s| n⁷`, negative when it goes back; the latitude and the
azimuth are exact, the longitude is right to `|f| n⁶ (1 + 38 |s| / a)` radians, `n = f / (2 - f)` the third flattening. -/
def EndOfGeodesic (a f lat1 lon1 azi1 s lat2 lon2 azi2 : ℝ) : Prop :=
  let n := |f / (2 - f)|
  ∃ (P T : ℝ → V) (v : ℝ → ℝ) (t0 t1 d : ℝ), IsGeodesic a f P T v ∧
    P t0 = onEarth a f lon1 lat1 ∧ T t0 = cos (azi1 * (π / 180)) • north lon1 lat1 + sin (azi1 * (π / 180)) • east lon1 ∧
    P t1 = onEarth a f (lon2 + d) lat2 ∧
    T t1 = cos (azi2 * (π / 180)) • north (lon2 + d) lat2 + sin (azi2 * (π / 180)) • east (lon2 + d) ∧
    |(∫ t in t0..t1, v t) - s| ≤ n ^ 7 * (240 * a + 12 * |s|) ∧
    |d * (π / 180)| ≤ |f| * n ^ 6 * (1 + 38 * |s| / a)

set_option maxHeartbeats 1000000 in
theorem x3_j_main (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 azi1 s : ℝ)
    (hl : |lat1| ≤ 90) (hc : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (hz : sin (azi1 * (π / 180)) ≠ 0) (r : ℝ × ℝ × ℝ)
    (hr : AtDistance (GeodesicLine.plain g lat1 lon1 azi1) s r) : EndOfGeodesic a f lat1 lon1 azi1 s r.1 r.2.1 r.2.2 := by
  unfold EndOfGeodesic
  intro n
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 : 0 < 1 - f := by linarith
  have n1 : n ≤ 1 / 100 := by
    simp only [n]
    rw [abs_div, abs_of_pos (show 0 < 2 - f by linarith), div_le_iff₀ (by linarith)]
    linarith
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  have c0 : 0 < cosReduced (1 - f) lat1 := lt_of_lt_of_le t0 hc
  have b1 := x3_d_reduced_one (lat := lat1) g0.ne'
  obtain ⟨L, hL⟩ : ∃ L, L = GeodesicLine.plain g lat1 lon1 azi1 := ⟨_, rfl⟩
  obtain ⟨caps, lf, lf1, lb, llon⟩ := x3_l_start g lat1 lon1 azi1
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := x3_l_known g lat1 lon1 azi1 hl (by rw [hg.axes]; exact hc)
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := x3_l_b12 g lat1 lon1 azi1
  have m0 := x3_l_b11 g lat1 lon1 azi1
  simp only [← hL] at caps lf lf1 lb llon k1 k2 k3 k4 k5 k6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9
  rw [← hL] at hr
  rw [hg.axes] at k1 k2 k3 k4 k5 k6 lf1
  rw [hg.flat] at lf
  rw [hg.polar] at lb
  obtain ⟨ep, hep⟩ : ∃ ep, ep = f * (2 - f) / (1 - f) ^ 2 := ⟨_, rfl⟩
  obtain ⟨al, hal⟩ : ∃ al, al = azi1 * (π / 180) := ⟨_, rfl⟩
  simp only [← hal] at hz k1 k2 k3 k4 k5 k6 ⊢
  have a1 := sin_sq_add_cos_sq al
  obtain ⟨sb, hsb⟩ : ∃ sb, sb = sinReduced (1 - f) lat1 := ⟨_, rfl⟩
  obtain ⟨cb, hcb⟩ : ∃ cb, cb = cosReduced (1 - f) lat1 := ⟨_, rfl⟩
  obtain ⟨sa, hsa⟩ : ∃ sa, sa = L.salp0 := ⟨_, rfl⟩
  obtain ⟨ca, hca⟩ : ∃ ca, ca = L.calp0 := ⟨_, rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ cs, cs = if ¬ sb = 0 ∨ ¬ cos al = 0 then cb * cos al else 1 := ⟨_, rfl⟩
  rw [← hcb] at c0 b1
  rw [← hsb] at b1
  simp only [← hsb, ← hcb] at k1 k2 k3 k4 k5 k6
  rw [← hcs] at k3 k4 k6
  rw [← hsa] at k1 k5 m8
  rw [← hca] at k2 m0
  have ca2 : ca ^ 2 = cos al ^ 2 + (sin al * sb) ^ 2 := by rw [k2]; exact sq_sqrt (by positivity)
  have ca0 : 0 ≤ ca := by rw [k2]; exact sqrt_nonneg _
  have N : Numbers (1 - f) ep sa ca := by
    refine ⟨⟨g0, ?_, ?_⟩, ?_⟩
    · rw [hep]; field_simp; ring
    · rw [ca2, k1]; linear_combination sin al ^ 2 * b1 + a1
    · rw [k1]; exact mul_ne_zero hz c0.ne'
  obtain ⟨n1', n2'⟩ := x3_d_node b1 a1 c0 cs hcs
  rw [← k2, ← k3] at n1'
  rw [← k2, ← k4] at n2'
  have nz : sb ≠ 0 ∨ cs ≠ 0 := by
    by_cases d : ¬ sb = 0 ∨ ¬ cos al = 0
    · rcases d with d | d
      · exact Or.inl d
      · right; rw [hcs, ite_eq_left (Or.inr d)]; exact mul_ne_zero c0.ne' d
    · right; rw [hcs, ite_eq_right d]; exact one_ne_zero
  obtain ⟨t1, st1, ct1⟩ := x3_j_unit nz
  rw [← k3] at st1
  rw [← k4] at ct1
  have hk : L.k2 = ca ^ 2 * ep := by rw [m0, x3_r_geod_sq', hg.second, ← hep]
  obtain ⟨kk, small⟩ := x3_t_third hf N.toArc
  rw [← hk] at kk small
  have th : L.k2 / (2.0 * (1.0 + Num.sqrt (1.0 + L.k2)) + L.k2) = third L.k2 := by
    unfold third; rw [num_sqrt, one_lit, show (2.0 : ℝ) = 2 by norm_num]
  obtain ⟨e, he⟩ : ∃ e, e = third L.k2 := ⟨_, rfl⟩
  rw [th, ← he] at m1 m2 m3 m7 m8
  rw [← he] at small
  change |e| ≤ n at small
  obtain ⟨e0, e1⟩ := abs_le.mp (small.trans n1)
  obtain ⟨q1, q2, q3⟩ := (x3_r_c1f e).resolve_right (by linarith)
  obtain ⟨nn, hnn⟩ : ∃ nn, nn = f / (2 - f) := ⟨_, rfl⟩
  obtain ⟨c00, q4⟩ := x3_r_c3f hg e
  rw [← hnn] at q4
  have b11 : L.b11 = series (C1 e) t1 := by rw [m4, ← st1, ← ct1, m2, q1]; exact x3_r_series t1 (C1 e) 0
  have b31 : L.b31 = series5 (C3 e nn) t1 := by rw [m9, ← st1, ← ct1, m7, q4]; exact x3_r_series5 t1 (C3 e nn) c00
  have a3c : L.a3c = -f * sa * A3 e nn := by rw [m8, lf, x3_r_a3f hg, ← hnn]
  have tau1 : L.stau1 = sin (t1 + L.b11) ∧ L.ctau1 = cos (t1 + L.b11) := by
    rw [m5, m6, sin_add, cos_add, st1, ct1]
    exact ⟨rfl, rfl⟩
  have pos := hr
  simp only [AtDistance, lonOut] at pos
  obtain ⟨t, ht⟩ : ∃ t, t = s / (L.b * (1.0 + L.a1m1)) := ⟨_, rfl⟩
  rw [← ht, tau1.1, tau1.2, ← sin_add, ← cos_add, m3, q2, x3_r_series _ (C1p e) 0, ← st1, ← ct1, ← hsa, ← hca] at pos
  obtain ⟨sig, hsig⟩ : ∃ sig, sig = t - (-series (C1p e) (t1 + L.b11 + t) - L.b11) := ⟨_, rfl⟩
  rw [← hsig, ← sin_add, ← cos_add, m7, q4, x3_r_series5 _ (C3 e nn) c00] at pos
  obtain ⟨u, hu⟩ : ∃ u, u = t1 + sig := ⟨_, rfl⟩
  rw [← hu] at pos
  obtain ⟨C0, C2⟩ := N.x3_cosB u
  change cosB sa ca u ≠ 0 → _ = (atan2dx (ca * sin u) (L.f1 * cosB sa ca u), _, _) at pos
  replace pos := pos C0.ne'
  rw [lf1, llon] at pos
  have one : (ca * sin u) ^ 2 + cosB sa ca u ^ 2 = 1 := by
    rw [C2]; linear_combination ca ^ 2 * sin_sq_add_cos_sq u + N.one
  obtain ⟨i1, i2, i3, i4⟩ := x3_j_ends g0 C0 C2 one
  have hp : π / 180 ≠ 0 := by positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = L.a3c * (sig + (series5 (C3 e nn) u - L.b31)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Num.atan2 (sa * sin u * L.comg1 - cos u * L.somg1) (cos u * L.comg1 + sa * sin u * L.somg1) := ⟨_, rfl⟩
  rw [← hZ, ← hw] at pos
  have om : cos w = cos (lonSphere sa ca t1 u) ∧ sin w = sin (lonSphere sa ca t1 u) := by
    rw [hw]
    exact N.x3_j_omega t1 u ca0 hz ca2 hcs n1' n2' (by rw [st1, k3]) (by rw [ct1, k4]) st1 ct1 k5 k6
  obtain ⟨-, j1, y1⟩ := x3_d_ang_normalize_spec (ang_normalize lon1 + ang_normalize ((w + Z) / DEGREE))
  obtain ⟨-, j2, y2⟩ := x3_d_ang_normalize_spec lon1
  obtain ⟨-, j3, y3⟩ := x3_d_ang_normalize_spec ((w + Z) / DEGREE)
  have deg : (DEGREE : ℝ) = π / 180 := by simp only [DEGREE, HD, num_pi, num_div]; norm_num
  have r2 : r.2.1 * (π / 180) = lon1 * (π / 180) + w + Z + ((-(j1 + j2 + j3) : ℤ) : ℝ) * (2 * π) := by
    rw [pos]; simp only
    rw [y1, y2, y3, deg]
    push_cast
    field_simp
    ring
  obtain ⟨d, hd⟩ : ∃ d, d = (lonAt (1 - f) ep sa ca (lon1 * (π / 180)) t1 u - (lon1 * (π / 180) + lonSphere sa ca t1 u + Z)) / (π / 180) :=
    ⟨_, rfl⟩
  have hd' : d * (π / 180) = lonAt (1 - f) ep sa ca (lon1 * (π / 180)) t1 u - (lon1 * (π / 180) + lonSphere sa ca t1 u + Z) := by
    rw [hd, div_mul_cancel₀ _ hp]
  have o := sin_sq_add_cos_sq (lonSphere sa ca t1 u)
  have fit : (r.2.1 + d) * (π / 180) = lonAt (1 - f) ep sa ca (lon1 * (π / 180)) t1 u + (w - lonSphere sa ca t1 u) + ((-(j1 + j2 + j3) : ℤ) : ℝ) * (2 * π) := by
    rw [add_mul, r2, hd']; ring
  have w1 : cos (w - lonSphere sa ca t1 u) = 1 ∧ sin (w - lonSphere sa ca t1 u) = 0 := by
    rw [cos_sub, sin_sub, om.1, om.2]
    exact ⟨by linarith, by ring⟩
  have start := N.x3_arrive (a := a) rfl (lon1 * (π / 180)) t1 t1 lon1 lat1 azi1 (by simp [lonAt])
    (by rw [← hcb, ← hal, k1]; ring) (by rw [← hcb, ← hal, ct1]; exact n2'.symm) (by rw [← hsb, st1]; exact n1'.symm) (by rw [← hcb]; exact c0)
  have stop := N.x3_arrive (a := a) rfl (lon1 * (π / 180)) t1 u (r.2.1 + d) r.1 r.2.2
    (by rw [fit, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, cos_add, sin_add, w1.1, w1.2]; exact ⟨by ring, by ring⟩)
    (by rw [pos]; exact i3) (by rw [pos]; exact i4) (by rw [pos]; exact i2) (by rw [pos]; simp only; rw [i1]; exact C0)
  have ht' : t = s / (a * (1 - f) * A1 e) := by rw [ht, lb, one_lit, m1, q3]
  obtain ⟨ts, tb, sb1⟩ := x3_j_arc small n1 ha g0 ht' b11 hsig
  refine ⟨_, _, _, t1, u, d, N.x3_geodesic ha (lon1 * (π / 180)) t1, start.1, by rw [hal]; exact start.2, stop.1, stop.2, ?_, ?_⟩
  · rw [intervalIntegral.integral_const_mul]
    exact N.x3_j_length (by rw [← hk]; exact kk) ha hf (by rw [he, hk]) small n1 b11 (by rw [hu, hsig]; ring) ts tb (by rw [hu]; simpa using sb1)
  · rw [hd', N.x3_lon_gap, hZ, a3c, b31]
    exact N.x3_j_lon (by rw [← hk]; exact kk) ha hf (by rw [he, hk]) small n1 hnn (by rw [hu]; ring) (lon1 * (π / 180)) tb sb1 rfl

variable {f ep a : ℝ}

/-! ## The meridians -/

def meridianP (a g q l t : ℝ) : V := (a * (q * cos t * cos l), a * (q * cos t * sin l), a * g * sin t)
def meridianT (g ep q l t : ℝ) : V :=
  (-(q * cos l) * (sin t / speedB ep 1 t) / g, -(q * sin l) * (sin t / speedB ep 1 t) / g, cos t / speedB ep 1 t)

theorem x3_k_earth (g : ℝ) (hg : g = 1 - f) (g0 : 0 < g) (a lon lat : ℝ) :
    onEarth a f lon lat = (a * cosReduced g lat * cos (lon * (π / 180)), a * cosReduced g lat * sin (lon * (π / 180)), a * g * sinReduced g lat) ∧
      ∃ R, 0 < R ∧ cos (lat * (π / 180)) = R * cosReduced g lat ∧ g * sin (lat * (π / 180)) = R * sinReduced g lat ∧
        R ^ 2 * (1 + (1 / g ^ 2 - 1) * sinReduced g lat ^ 2) = 1 := by
  obtain ⟨S, hS⟩ : ∃ S, S = sin (lat * (π / 180)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = cos (lat * (π / 180)) := ⟨_, rfl⟩
  have one : S ^ 2 + Q ^ 2 = 1 := by rw [hS, hQ]; exact sin_sq_add_cos_sq _
  obtain ⟨R, hR⟩ : ∃ R, R = √(Q ^ 2 + (g * S) ^ 2) := ⟨_, rfl⟩
  have pos : 0 < Q ^ 2 + (g * S) ^ 2 := by
    by_cases z : Q = 0
    · have : S ^ 2 = 1 := by rw [z] at one; linarith
      rw [mul_pow, this]; positivity
    · positivity
  have R0 : 0 < R := by rw [hR]; exact sqrt_pos.mpr pos
  have R2 : R ^ 2 = Q ^ 2 + (g * S) ^ 2 := by rw [hR]; exact sq_sqrt pos.le
  have eN : √(1 - f * (2 - f) * S ^ 2) = R := by
    rw [hR]; congr 1; rw [hg]; linear_combination -one
  unfold onEarth cosReduced sinReduced
  simp only [← hS, ← hQ, ← hR, eN, ← hg]
  refine ⟨?_, R, R0, by field_simp, by field_simp, ?_⟩
  · simp only [Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  · field_simp
    rw [R2]; linear_combination one

theorem x3_k_lat {g C S : ℝ} (g0 : 0 < g) (C0 : 0 ≤ C) (one : S ^ 2 + C ^ 2 = 1) :
    ∃ lat, cosReduced g lat = C ∧ sinReduced g lat = S := by
  have nz : g * C ≠ 0 ∨ S ≠ 0 := by
    by_contra q
    rw [not_or, not_not, not_not] at q
    have := (mul_eq_zero.mp q.1).resolve_left g0.ne'
    rw [this, q.2] at one; norm_num at one
  obtain ⟨c1, s1⟩ := x3_d_atan S (g * C) nz
  refine ⟨atan2dx S (g * C), ?_⟩
  obtain ⟨D, hD⟩ : ∃ D, D = √((g * C) ^ 2 + S ^ 2) := ⟨_, rfl⟩
  have D0 : 0 < D := by
    rw [hD]; apply sqrt_pos.mpr
    rcases nz with h | h <;> positivity
  rw [← hD] at c1 s1
  have den : √(cos (atan2dx S (g * C) * (π / 180)) ^ 2 + (g * sin (atan2dx S (g * C) * (π / 180))) ^ 2) = g / D := by
    rw [c1, s1, show (g * C / D) ^ 2 + (g * (S / D)) ^ 2 = (g / D) ^ 2 * (S ^ 2 + C ^ 2) by ring, one, mul_one,
      sqrt_sq (by positivity)]
  constructor
  · unfold cosReduced; rw [den, c1]; field_simp
  · unfold sinReduced; rw [den, s1]; field_simp

/-- A meridian, over the poles and round the Earth, is a geodesic. -/
theorem x3_k_meridian (N : Arc (1 - f) ep 0 1) (ha : 0 < a) {q : ℝ} (hq : q ^ 2 = 1) (lon1 : ℝ) :
    IsGeodesic a f (meridianP a (1 - f) q (lon1 * (π / 180))) (meridianT (1 - f) ep q (lon1 * (π / 180)))
      (fun t => a * (1 - f) * speedB ep 1 t) := by
  have g0 := N.g0
  obtain ⟨l, hl⟩ : ∃ l, l = lon1 * (π / 180) := ⟨_, rfl⟩
  have ll := sin_sq_add_cos_sq l
  rw [← hl]
  have sl (t : ℝ) : HasDerivAt (speedB ep 1) (ep * sin t * cos t / speedB ep 1 t) t := by
    obtain ⟨w0, w2⟩ := N.x3_speedB t
    have d := (((hasDerivAt_sin t).fun_pow 2).const_mul ((1 : ℝ) ^ 2 * ep)).const_add 1
    refine (d.sqrt (by rw [← w2]; positivity)).congr_deriv ?_
    change _ / (2 * speedB ep 1 t) = _
    field_simp
    push_cast; ring
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have := (N.x3_speedB t).1; positivity
  · obtain ⟨w0, -⟩ := N.x3_speedB t
    refine ((((hasDerivAt_cos t).const_mul q).mul_const (cos l)).const_mul a).prodMk
      (((((hasDerivAt_cos t).const_mul q).mul_const (sin l)).const_mul a).prodMk ((hasDerivAt_sin t).const_mul (a * (1 - f)))) |>.congr_deriv ?_
    simp only [meridianT, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · obtain ⟨w0, w2⟩ := N.x3_speedB t
    have e : dot (meridianT (1 - f) ep q l t) (meridianT (1 - f) ep q l t) =
        (q ^ 2 * (sin l ^ 2 + cos l ^ 2) * sin t ^ 2 + (1 - f) ^ 2 * cos t ^ 2) / ((1 - f) ^ 2 * speedB ep 1 t ^ 2) := by
      simp only [dot, meridianT]; field_simp; ring
    rw [e, hq, ll, div_eq_one_iff_eq (by positivity), w2, cos_sq' t]
    linear_combination -(sin t ^ 2) * N.ep
  · obtain ⟨w0, w2⟩ := N.x3_speedB t
    have st := sin_sq_add_cos_sq t
    obtain ⟨lon, C, C0, C2, e1, e2⟩ : ∃ lon C, 0 ≤ C ∧ C ^ 2 = cos t ^ 2 ∧ C * cos (lon * (π / 180)) = q * cos t * cos l ∧
        C * sin (lon * (π / 180)) = q * cos t * sin l := by
      rcases le_or_gt 0 (q * cos t) with h | h
      · exact ⟨lon1, q * cos t, h, by rw [mul_pow, hq, one_mul], by rw [← hl], by rw [← hl]⟩
      · refine ⟨lon1 + 180, -(q * cos t), by linarith, by rw [neg_sq, mul_pow, hq, one_mul], ?_, ?_⟩ <;>
          rw [show (lon1 + 180) * (π / 180) = l + π by rw [hl]; ring]
        · rw [cos_add_pi]; ring
        · rw [sin_add_pi]; ring
    obtain ⟨lat, h1, h2⟩ := x3_k_lat (S := sin t) g0 C0 (by rw [C2]; exact st)
    obtain ⟨p, R, R0, r1, r2, -⟩ := x3_k_earth (1 - f) rfl g0 a lon lat
    refine ⟨lon, lat, -(1 / ((1 - f) * speedB ep 1 t ^ 3 * R)), ?_, ?_⟩
    · rw [p, h1, h2, mul_assoc a C, mul_assoc a C, e1, e2]; rfl
    · have dW := sl t
      have d1 := (hasDerivAt_sin t).fun_div dW w0.ne'
      have d2 := (hasDerivAt_cos t).fun_div dW w0.ne'
      refine ((d1.const_mul (-(q * cos l))).div_const (1 - f)).prodMk (((d1.const_mul (-(q * sin l))).div_const (1 - f)).prodMk d2) |>.congr_deriv ?_
      rw [h1] at r1
      rw [h2] at r2
      have r2' : sin (lat * (π / 180)) = R * sin t / (1 - f) := by rw [← r2]; field_simp
      simp only [up, r1, r2', Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
      have k1 : (cos t * speedB ep 1 t - sin t * (ep * sin t * cos t / speedB ep 1 t)) / speedB ep 1 t ^ 2 = cos t / speedB ep 1 t ^ 3 := by
        have : speedB ep 1 t ^ 2 - ep * sin t ^ 2 = 1 := by rw [w2]; ring
        rw [show (cos t * speedB ep 1 t - sin t * (ep * sin t * cos t / speedB ep 1 t)) / speedB ep 1 t ^ 2 =
          cos t * (speedB ep 1 t ^ 2 - ep * sin t ^ 2) / speedB ep 1 t ^ 3 by field_simp, this, mul_one]
      have k2 : (-sin t * speedB ep 1 t - cos t * (ep * sin t * cos t / speedB ep 1 t)) / speedB ep 1 t ^ 2 =
          -sin t / ((1 - f) ^ 2 * speedB ep 1 t ^ 3) := by
        have : (1 - f) ^ 2 * (speedB ep 1 t ^ 2 + ep * cos t ^ 2) = 1 := by
          rw [w2]; linear_combination (1 - f) ^ 2 * ep * st + N.ep
        rw [show (-sin t * speedB ep 1 t - cos t * (ep * sin t * cos t / speedB ep 1 t)) / speedB ep 1 t ^ 2 =
          -sin t * ((1 - f) ^ 2 * (speedB ep 1 t ^ 2 + ep * cos t ^ 2)) / ((1 - f) ^ 2 * speedB ep 1 t ^ 3) by field_simp; ring, this, mul_one]
      rw [k1, k2]
      refine ⟨?_, ?_, ?_⟩
      · rw [show -(1 / ((1 - f) * speedB ep 1 t ^ 3 * R)) * (R * C * cos (lon * (π / 180))) =
          -(1 / ((1 - f) * speedB ep 1 t ^ 3 * R)) * R * (C * cos (lon * (π / 180))) by ring, e1]
        field_simp
      · rw [show -(1 / ((1 - f) * speedB ep 1 t ^ 3 * R)) * (R * C * sin (lon * (π / 180))) =
          -(1 / ((1 - f) * speedB ep 1 t ^ 3 * R)) * R * (C * sin (lon * (π / 180))) by ring, e2]
        field_simp
      · field_simp

theorem x3_k_arrive (N : Arc (1 - f) ep 0 1) {q l t lon lat azi : ℝ} (h1 : sin (azi * (π / 180)) = 0)
    (h2 : cosReduced (1 - f) lat * cos (azi * (π / 180)) = cos t) (h3 : sinReduced (1 - f) lat = sin t)
    (h4 : cos (azi * (π / 180)) * cos (lon * (π / 180)) = q * cos l) (h5 : cos (azi * (π / 180)) * sin (lon * (π / 180)) = q * sin l) :
    meridianP a (1 - f) q l t = onEarth a f lon lat ∧
      meridianT (1 - f) ep q l t = cos (azi * (π / 180)) • north lon lat + sin (azi * (π / 180)) • east lon := by
  have g0 := N.g0
  obtain ⟨w0, w2⟩ := N.x3_speedB t
  obtain ⟨p, R, R0, r1, r2, r3⟩ := x3_k_earth (1 - f) rfl g0 a lon lat
  have sq1 : cos (azi * (π / 180)) ^ 2 = 1 := by rw [cos_sq', h1]; ring
  have W : speedB ep 1 t = 1 / R := by
    refine (sq_eq_sq₀ w0.le (by positivity)).mp ?_
    have e : ep = 1 / (1 - f) ^ 2 - 1 := by have := N.ep; field_simp; linarith
    rw [w2, div_pow, one_pow, eq_div_iff (by positivity), ← h3, e]
    linear_combination r3
  constructor
  · rw [p, meridianP, ← h2, h3]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, trivial⟩
    · linear_combination -(a * cosReduced (1 - f) lat * cos (azi * (π / 180))) * h4 + a * cosReduced (1 - f) lat * cos (lon * (π / 180)) * sq1
    · linear_combination -(a * cosReduced (1 - f) lat * cos (azi * (π / 180))) * h5 + a * cosReduced (1 - f) lat * sin (lon * (π / 180)) * sq1
  · have r2' : sin (lat * (π / 180)) = R * sin t / (1 - f) := by rw [← h3, ← r2]; field_simp
    unfold meridianT
    rw [h1, W]
    simp only [north, east, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, r1, r2', zero_mul, add_zero, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [← h4]; field_simp
    · rw [← h5]; field_simp
    · rw [← h2]; field_simp

/-- The same as `EndOfGeodesic`, for a geodesic that ends exactly at a pole, where there is neither longitude nor azimuth. -/
def EndsAtPole (a f lat1 lon1 azi1 s : ℝ) : Prop :=
  let n := |f / (2 - f)|
  ∃ (P T : ℝ → V) (v : ℝ → ℝ) (t0 t1 : ℝ), IsGeodesic a f P T v ∧
    P t0 = onEarth a f lon1 lat1 ∧ T t0 = cos (azi1 * (π / 180)) • north lon1 lat1 + sin (azi1 * (π / 180)) • east lon1 ∧
    (P t1 = (0, 0, a * (1 - f)) ∨ P t1 = (0, 0, -(a * (1 - f)))) ∧
    |(∫ t in t0..t1, v t) - s| ≤ n ^ 7 * (240 * a + 12 * |s|)

set_option maxHeartbeats 1000000 in
theorem x3_k_main (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 azi1 s : ℝ)
    (hl : |lat1| ≤ 90) (hc : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (hz : sin (azi1 * (π / 180)) = 0) (r : ℝ × ℝ × ℝ)
    (hr : AtDistance (GeodesicLine.plain g lat1 lon1 azi1) s r) :
    EndOfGeodesic a f lat1 lon1 azi1 s r.1 r.2.1 r.2.2 ∨ EndsAtPole a f lat1 lon1 azi1 s := by
  unfold EndOfGeodesic EndsAtPole
  dsimp only
  obtain ⟨n, hn⟩ : ∃ n, n = |f / (2 - f)| := ⟨_, rfl⟩
  rw [← hn]
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 : 0 < 1 - f := by linarith
  have n1 : n ≤ 1 / 100 := by
    rw [hn]
    rw [abs_div, abs_of_pos (show 0 < 2 - f by linarith), div_le_iff₀ (by linarith)]
    linarith
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  have c0 : 0 < cosReduced (1 - f) lat1 := lt_of_lt_of_le t0 hc
  have b1 := x3_d_reduced_one (lat := lat1) g0.ne'
  obtain ⟨L, hL⟩ : ∃ L, L = GeodesicLine.plain g lat1 lon1 azi1 := ⟨_, rfl⟩
  obtain ⟨caps, lf, lf1, lb, llon⟩ := x3_l_start g lat1 lon1 azi1
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := x3_l_known g lat1 lon1 azi1 hl (by rw [hg.axes]; exact hc)
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := x3_l_b12 g lat1 lon1 azi1
  have m0 := x3_l_b11 g lat1 lon1 azi1
  simp only [← hL] at caps lf lf1 lb llon k1 k2 k3 k4 k5 k6 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9
  rw [← hL] at hr
  rw [hg.axes] at k1 k2 k3 k4 k5 k6 lf1
  rw [hg.polar] at lb
  obtain ⟨ep, hep⟩ : ∃ ep, ep = f * (2 - f) / (1 - f) ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = cos (azi1 * (π / 180)) := ⟨_, rfl⟩
  have q2 : q ^ 2 = 1 := by rw [hq, cos_sq', hz]; ring
  have q0 : q ≠ 0 := fun h => by rw [h] at q2; norm_num at q2
  obtain ⟨sb, hsb⟩ : ∃ sb, sb = sinReduced (1 - f) lat1 := ⟨_, rfl⟩
  obtain ⟨cb, hcb⟩ : ∃ cb, cb = cosReduced (1 - f) lat1 := ⟨_, rfl⟩
  simp only [← hq, ← hsb, ← hcb, hz, zero_mul, q0, not_false_eq_true, or_true, ite_true] at k1 k2 k3 k4 k5 k6
  rw [← hcb] at c0 b1
  rw [← hsb] at b1
  rw [k1, zero_mul] at k5
  have u1 : sb ^ 2 + (cb * q) ^ 2 = 1 := by rw [mul_pow, q2]; linarith
  rw [zero_pow two_ne_zero, add_zero, q2, sqrt_one] at k2
  have N : Arc (1 - f) ep 0 1 := ⟨g0, by rw [hep]; field_simp; ring, by norm_num⟩
  have ss : L.ssig1 = sb := by rw [k3]; simp only [norm2, id_run, id_pure, num_hypot, num_div, u1, sqrt_one, div_one]
  have cc : L.csig1 = cb * q := by rw [k4]; simp only [norm2, id_run, id_pure, num_hypot, num_div, u1, sqrt_one, div_one]
  obtain ⟨t1, st1, ct1⟩ := x3_j_unit (y := sb) (x := cb * q) (Or.inr (mul_ne_zero c0.ne' q0))
  rw [← k3] at st1
  rw [← k4] at ct1
  have hk : L.k2 = 1 ^ 2 * ep := by rw [m0, x3_r_geod_sq', hg.second, ← hep, k2]
  obtain ⟨kk, small⟩ := x3_t_third hf N
  rw [← hk] at kk small
  have th : L.k2 / (2.0 * (1.0 + Num.sqrt (1.0 + L.k2)) + L.k2) = third L.k2 := by
    unfold third; rw [num_sqrt, one_lit, show (2.0 : ℝ) = 2 by norm_num]
  obtain ⟨e, he⟩ : ∃ e, e = third L.k2 := ⟨_, rfl⟩
  rw [th, ← he] at m1 m2 m3
  rw [← he] at small
  rw [← hn] at small
  obtain ⟨e0, e1⟩ := abs_le.mp (small.trans n1)
  obtain ⟨q1, q2', q3⟩ := (x3_r_c1f e).resolve_right (by linarith)
  have b11 : L.b11 = series (C1 e) t1 := by rw [m4, ← st1, ← ct1, m2, q1]; exact x3_r_series t1 (C1 e) 0
  have a3c : L.a3c = 0 := by rw [m8, k1, mul_zero, zero_mul]
  have tau1 : L.stau1 = sin (t1 + L.b11) ∧ L.ctau1 = cos (t1 + L.b11) := by
    rw [m5, m6, sin_add, cos_add, st1, ct1]
    exact ⟨rfl, rfl⟩
  have pos := hr
  simp only [AtDistance, lonOut] at pos
  obtain ⟨t, ht⟩ : ∃ t, t = s / (L.b * (1.0 + L.a1m1)) := ⟨_, rfl⟩
  rw [← ht, tau1.1, tau1.2, ← sin_add, ← cos_add, m3, q2', x3_r_series _ (C1p e) 0, ← st1, ← ct1, k1, k2, a3c, k5, k6] at pos
  obtain ⟨sig, hsig⟩ : ∃ sig, sig = t - (-series (C1p e) (t1 + L.b11 + t) - L.b11) := ⟨_, rfl⟩
  rw [← hsig, ← sin_add, ← cos_add] at pos
  obtain ⟨u, hu⟩ : ∃ u, u = t1 + sig := ⟨_, rfl⟩
  rw [← hu, lf1, llon] at pos
  simp only [zero_mul, one_mul, mul_zero, zero_pow two_ne_zero, zero_add, sub_zero, add_zero, sqrt_sq_eq_abs] at pos
  have ht' : t = s / (a * (1 - f) * A1 e) := by rw [ht, lb, one_lit, m1, q3]
  obtain ⟨ts, tb, sb1⟩ := x3_j_arc small n1 ha g0 ht' b11 hsig
  have geo := x3_k_meridian N ha q2 lon1
  have start := x3_k_arrive (a := a) N (q := q) (l := lon1 * (π / 180)) (t := t1) (lat := lat1) (lon := lon1) (azi := azi1) hz
    (by rw [← hcb, ← hq, ct1, cc]) (by rw [← hsb, st1, ss]) (by rw [← hq]) (by rw [← hq])
  have len : |(∫ x in t1..u, a * (1 - f) * speedB ep 1 x) - s| ≤ n ^ 7 * (240 * a + 12 * |s|) := by
    rw [intervalIntegral.integral_const_mul]
    exact N.x3_j_length (by rw [← hk]; exact kk) ha hf (by rw [he, hk]) small n1 b11 (by rw [hu, hsig]; ring) ts tb (by rw [hu]; simpa using sb1)
  by_cases z : cos u = 0
  · right
    refine ⟨_, _, _, t1, u, geo, start.1, start.2, ?_, len⟩
    have := sin_sq_add_cos_sq u
    rw [z, zero_pow two_ne_zero, add_zero] at this
    rw [pow_two] at this
    replace this := mul_self_eq_one_iff.mp this
    rcases this with h | h
    · left; rw [meridianP, z, h]; simp
    · right; rw [meridianP, z, h]; simp
  · left
    have C0 := abs_pos.mpr z
    replace pos := pos C0.ne'
    obtain ⟨i1, i2, i3, i4⟩ := x3_j_ends (u := sin u) (e := 0) (m := cos u) g0 C0 (by rw [sq_abs]; ring) (by rw [sq_abs]; exact sin_sq_add_cos_sq u)
    obtain ⟨C, hC⟩ : ∃ C, C = |cos u| := ⟨_, rfl⟩
    rw [← hC] at C0 pos i1 i2 i3 i4
    have C2 : C ^ 2 = cos u ^ 2 := by rw [hC, sq_abs]
    obtain ⟨w, hw⟩ : ∃ w, w = Num.atan2 0 (cos u * (cb * q)) := ⟨_, rfl⟩
    rw [← hw] at pos
    obtain ⟨w1, w2⟩ := x3_t_atan 0 (cos u * (cb * q)) (Or.inl (mul_ne_zero z (mul_ne_zero c0.ne' q0)))
    have rt : √((cos u * (cb * q)) ^ 2 + 0 ^ 2) = C * cb := by
      rw [show (cos u * (cb * q)) ^ 2 + 0 ^ 2 = (C * cb) ^ 2 by rw [mul_pow C, C2]; linear_combination cos u ^ 2 * cb ^ 2 * q2, sqrt_sq (by positivity)]
    rw [← hw, rt] at w1 w2
    rw [zero_div] at w2
    have hp : π / 180 ≠ 0 := by positivity
    obtain ⟨-, j1, y1⟩ := x3_d_ang_normalize_spec (ang_normalize lon1 + ang_normalize (w / DEGREE))
    obtain ⟨-, j2, y2⟩ := x3_d_ang_normalize_spec lon1
    obtain ⟨-, j3, y3⟩ := x3_d_ang_normalize_spec (w / DEGREE)
    have deg : (DEGREE : ℝ) = π / 180 := by simp only [DEGREE, HD, num_pi, num_div]; norm_num
    have r2 : r.2.1 * (π / 180) = lon1 * (π / 180) + w + ((-(j1 + j2 + j3) : ℤ) : ℝ) * (2 * π) := by
      rw [pos]; simp only
      rw [y1, y2, y3, deg]
      push_cast
      field_simp
      ring
    obtain ⟨A, hA⟩ : ∃ A, A = cos (r.2.2 * (π / 180)) := ⟨_, rfl⟩
    have r1e : r.1 = atan2dx (sin u) ((1 - f) * C) := by rw [pos]
    have r3e : r.2.2 = atan2dx 0 (cos u) := by rw [pos]
    rw [i1] at i3 i4
    rw [← r3e] at i3 i4
    rw [← hA] at i4
    have s3 : sin (r.2.2 * (π / 180)) = 0 := (mul_eq_zero.mp i3).resolve_left C0.ne'
    have A2 : A ^ 2 = 1 := by rw [hA, cos_sq', s3]; ring
    have cw : cos w = A * q := by rw [w1, ← i4]; field_simp
    have stop := x3_k_arrive (a := a) N (q := q) (l := lon1 * (π / 180)) (t := u) (lat := r.1) (lon := r.2.1 + 0) (azi := r.2.2) s3
      (by rw [r1e, i1, ← hA]; exact i4) (by rw [r1e]; exact i2)
      (by rw [add_zero, r2, cos_add_int_mul_two_pi, cos_add, w2, cw, ← hA]; linear_combination q * cos (lon1 * (π / 180)) * A2)
      (by rw [add_zero, r2, sin_add_int_mul_two_pi, sin_add, w2, cw, ← hA]; linear_combination q * sin (lon1 * (π / 180)) * A2)
    refine ⟨_, _, _, t1, u, 0, geo, start.1, start.2, stop.1, stop.2, len, ?_⟩
    rw [zero_mul, abs_zero]
    positivity

theorem x3_k_all (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 azi1 s : ℝ)
    (hl : |lat1| ≤ 90) (hc : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (r : ℝ × ℝ × ℝ)
    (hr : AtDistance (GeodesicLine.plain g lat1 lon1 azi1) s r) :
    EndOfGeodesic a f lat1 lon1 azi1 s r.1 r.2.1 r.2.2 ∨ EndsAtPole a f lat1 lon1 azi1 s := by
  by_cases hz : sin (azi1 * (π / 180)) = 0
  · exact x3_k_main g a f hg ha hf lat1 lon1 azi1 s hl hc hz r hr
  · exact Or.inl (x3_j_main g a f hg ha hf lat1 lon1 azi1 s hl hc hz r hr)

/-- The direct problem of geodesy, on every ellipsoid of flattening between `-1/100` and `1/100`, from any place that is not a
pole, for any distance and any azimuth: `Geodesic::direct` answers the place, and `position_azimuth` the place and the azimuth, at
the end of the true geodesic that was asked, unless that geodesic ends exactly at a pole. -/
theorem x3_geodesic_direct (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 azi1 s : ℝ)
    (hl : |lat1| ≤ 90) (hc : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (lat2 lon2 azi2 : ℝ) (d : ℝ × ℝ)
    (hr : (GeodesicLine.plain g lat1 lon1 azi1).position_azimuth s = (lat2, lon2, azi2)) (hd : g.direct lat1 lon1 azi1 s = d) :
    (EndOfGeodesic a f lat1 lon1 azi1 s lat2 lon2 azi2 ∧ EndOfGeodesic a f lat1 lon1 azi1 s d.1 d.2 azi2) ∨
      EndsAtPole a f lat1 lon1 azi1 s := by
  have h : ¬ (0.01 : ℝ) < |g.f| := by rw [hg.flat]; norm_num at hf ⊢; exact hf
  have q := x3_l_directly g lat1 lon1 azi1 s h
  obtain ⟨caps, flat, -⟩ := x3_l_start g lat1 lon1 azi1
  rw [hr, hd] at q
  have all := x3_k_all g a f hg ha hf lat1 lon1 azi1 s hl hc
  obtain ⟨L, hL⟩ : ∃ L, L = GeodesicLine.plain g lat1 lon1 azi1 := ⟨_, rfl⟩
  rw [← hL] at hr caps flat q all
  have p := x3_l_position L caps s (by rw [flat]; exact h)
  rw [hr] at p
  rcases all _ p with p | p
  · rcases all _ q with q | q
    · exact Or.inl ⟨p, q⟩
    · exact Or.inr q
  · exact Or.inr p

/-- `aeqd` on the ellipsoid, read from the map: the point `(x, y) = d (sin t, cos t)`, in half-axes, is given the place at the
true distance `d` of the centre along the ellipsoid, on the geodesic that leaves the centre in the azimuth `t`
(or that geodesic ends exactly at a pole). `degrees` and
`radians` are those of the program, whose constant is `π / 180` to `3e-19` of the angle. -/
theorem x3_aeqd_true_distances (o : Gen.projections.aeqd.Aeqd ℝ) (g : Geodesic ℝ) (f x y : ℝ) (hg : Made g 1 f) (ho : o.geodesic = some g)
    (hf : |f| ≤ 1 / 100) (hp : |degrees o.phi0| ≤ 90) (hc : (tiny : ℝ) ≤ cosReduced (1 - f) (degrees o.phi0))
    (far : 1.0e-10 ≤ √(x ^ 2 + y ^ 2)) :
    ∃ t lat lon azi2, x = √(x ^ 2 + y ^ 2) * sin t ∧ y = √(x ^ 2 + y ^ 2) * cos t ∧ o.inverse x y = .ok (radians lon, radians lat) ∧
      (EndOfGeodesic 1 f (degrees o.phi0) 0 (degrees t) (√(x ^ 2 + y ^ 2)) lat lon azi2 ∨
        EndsAtPole 1 f (degrees o.phi0) 0 (degrees t) (√(x ^ 2 + y ^ 2))) := by
  have d0 : 0 < √(x ^ 2 + y ^ 2) := lt_of_lt_of_le (by norm_num) far
  have nz : y ≠ 0 ∨ x ≠ 0 := by
    by_contra q
    rw [not_or, not_not, not_not] at q
    rw [q.1, q.2] at d0; norm_num at d0
  obtain ⟨c1, s1⟩ := x3_t_atan x y nz
  rw [add_comm] at c1 s1
  have key := x3_l_directly g (degrees o.phi0) 0 (degrees (Num.atan2 x y)) (√(x ^ 2 + y ^ 2)) (by rw [hg.flat]; norm_num at hf ⊢; exact hf)
  obtain ⟨p, hd⟩ : ∃ p, p = g.direct (degrees o.phi0) 0 (degrees (Num.atan2 x y)) (√(x ^ 2 + y ^ 2)) := ⟨_, rfl⟩
  rw [← hd] at key
  have main := x3_k_all g 1 f hg one_pos hf _ _ _ _ hp hc _ key
  refine ⟨Num.atan2 x y, p.1, p.2, _, by rw [s1, mul_div_cancel₀ _ d0.ne'], by rw [c1, mul_div_cancel₀ _ d0.ne'], ?_, main⟩
  unfold Gen.projections.aeqd.Aeqd.inverse
  rw [ho]
  simp only [Gen.projections.aeqd.Aeqd.inverse_geodesic, num_hypot, num_lt, Gen.projections.aeqd.EPS10]
  rw [ite_eq_right (not_lt.mpr far), zero_lit, ← hd]
  rfl

end

end ProjModel.X3Geodesic

import ProjProofs.LemmasC
import ProjModel.Gen.geodesic.s00

/-! # `geodesic`: sums, angles in degrees, the astroid -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.geodesic

open LotC

/-! ## Remainders -/

/-- `remainder_by` is the IEEE remainder: the nearest multiple of `y` taken off. -/
theorem remainder_by_spec (x y : ℝ) (hy : 0 < y) : |remainder_by x y| ≤ y / 2 ∧ ∃ k : ℤ, remainder_by x y = x - y * k := by
  obtain ⟨⟨k, e⟩, b, -⟩ := rem_spec x (2 * y) (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, r = Num.rem x (2 * y) := ⟨_, rfl⟩
  rw [← hr] at e b
  simp only [remainder_by, num_mul, num_abs, num_div, num_le, num_lt, num_sub, num_eq, num_copysign, show (2.0 : ℝ) = 2 by norm_num, zero_lit,
    abs_zero, neg_zero, ite_self, ← hr]
  have hz (v : ℝ) : (if v = 0 then (0 : ℝ) else v) = v := by split_ifs with h <;> simp [h]
  rw [hz]
  rcases lt_or_ge r 0 with h | h
  · rw [abs_of_neg h] at b ⊢
    rw [if_pos h]
    split_ifs with h1 h2 h3
    · exact ⟨by rw [abs_zero, neg_zero, sub_zero, abs_of_neg h]; exact h1, 2 * k, by rw [e]; push_cast; simp; ring⟩
    · exact ⟨by rw [abs_of_pos hy, abs_le]; constructor <;> linarith, 2 * k - 1, by rw [e, abs_of_pos hy]; push_cast; ring⟩
    · exact ⟨by rw [abs_of_pos hy, abs_le]; constructor <;> linarith, 2 * k - 1, by rw [e, abs_of_pos hy]; push_cast; ring⟩
    · exact ⟨by rw [abs_of_pos (by linarith : 0 < 2 * y), abs_le]; constructor <;> linarith, 2 * k - 2, by
        rw [e, abs_of_pos (by linarith : 0 < 2 * y)]; push_cast; ring⟩
  · rw [abs_of_nonneg h] at b ⊢
    rw [if_neg (not_lt.mpr h)]
    split_ifs with h1 h2 h3
    · exact ⟨by rw [abs_zero, sub_zero, abs_of_nonneg h]; exact h1, 2 * k, by rw [e]; push_cast; simp; ring⟩
    · exact ⟨by rw [abs_of_pos hy, abs_le]; constructor <;> linarith, 2 * k + 1, by rw [e, abs_of_pos hy]; push_cast; ring⟩
    · exact ⟨by rw [abs_of_pos hy, abs_le]; constructor <;> linarith, 2 * k + 1, by rw [e, abs_of_pos hy]; push_cast; ring⟩
    · exact ⟨by rw [abs_of_pos (by linarith : 0 < 2 * y), abs_le]; constructor <;> linarith, 2 * k + 2, by
        rw [e, abs_of_pos (by linarith : 0 < 2 * y)]; push_cast; ring⟩

theorem remainder_turn_spec (x : ℝ) : |remainder_turn x| ≤ 180 ∧ ∃ k : ℤ, remainder_turn x = x - 360 * k := by
  obtain ⟨⟨k, e⟩, b, -⟩ := rem_spec x (2 * 360) (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r, r = Num.rem x (2 * 360) := ⟨_, rfl⟩
  rw [← hr] at e b
  simp only [remainder_turn, TD, num_mul, num_abs, num_div, num_le, num_lt, num_sub, num_eq, num_copysign, show (2.0 : ℝ) = 2 by norm_num, zero_lit,
    show (360.0 : ℝ) = 360 by norm_num, show (3.0 : ℝ) = 3 by norm_num, one_lit, abs_zero, neg_zero, ite_self, ← hr]
  have hz (v : ℝ) : (if v = 0 then (0 : ℝ) else v) = v := by split_ifs with h <;> simp [h]
  rw [hz]
  rcases lt_or_ge r 0 with h | h
  · rw [abs_of_neg h] at b ⊢
    rw [if_pos h]
    split_ifs with h1 h2 <;> norm_num at *
    · exact ⟨by rw [abs_of_neg h]; linarith, 2 * k, by rw [e]; push_cast; ring⟩
    · exact ⟨by rw [abs_le]; constructor <;> linarith, 2 * k - 1, by rw [e]; push_cast; ring⟩
    · exact ⟨by rw [abs_le]; constructor <;> linarith, 2 * k - 2, by rw [e]; push_cast; ring⟩
  · rw [abs_of_nonneg h] at b ⊢
    rw [if_neg (not_lt.mpr h)]
    split_ifs with h1 h2 <;> norm_num at *
    · exact ⟨by rw [abs_of_nonneg h]; linarith, 2 * k, by rw [e]; push_cast; ring⟩
    · exact ⟨by rw [abs_le]; constructor <;> linarith, 2 * k + 1, by rw [e]; push_cast; ring⟩
    · exact ⟨by rw [abs_le]; constructor <;> linarith, 2 * k + 2, by rw [e]; push_cast; ring⟩

/-- An azimuth or a longitude is put in `[-180, 180]`, by whole turns. -/
theorem ang_normalize_spec (x : ℝ) : |ang_normalize x| ≤ 180 ∧ ∃ k : ℤ, ang_normalize x = x - 360 * k := by
  obtain ⟨h1, k, h2⟩ := remainder_turn_spec x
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

/-! ## Sums -/

/-- The error term of `sumx` is null on the reals: what it holds is only the rounding. -/
theorem sumx_eq (u v : ℝ) : sumx u v = (u + v, 0) := by
  simp only [sumx, id_run, id_pure, num_add, num_sub, num_eq, zero_lit]
  split_ifs with h
  · simp only [Prod.mk.injEq, true_and]; exact h
  · simp only [Prod.mk.injEq, true_and]; ring

/-- `y - x` in degrees, exact, in `[-180, 180]`. -/
theorem ang_diff_spec (x y : ℝ) : |(ang_diff x y).1| ≤ 180 ∧ (∃ k : ℤ, (ang_diff x y).1 = y - x - 360 * k) ∧ (ang_diff x y).2 = 0 := by
  obtain ⟨-, k1, h1⟩ := remainder_turn_spec (-x)
  obtain ⟨-, k2, h2⟩ := remainder_turn_spec y
  obtain ⟨b, k3, h3⟩ := remainder_turn_spec (remainder_turn (-x) + remainder_turn y)
  obtain ⟨d, hd⟩ : ∃ d, d = remainder_turn (remainder_turn (-x) + remainder_turn y) := ⟨_, rfl⟩
  have hc : d = y - x - 360 * ((k1 + k2 + k3 : ℤ) : ℝ) := by rw [hd, h3, h1, h2]; push_cast; ring
  rw [← hd] at b
  simp only [ang_diff, id_run, id_pure, sumx_eq, ← hd, add_zero, num_eq, num_abs, num_copysign, zero_lit, HD, if_true, num_sub,
    show (180.0 : ℝ) = 180 by norm_num]
  split_ifs with c1 c2
  · refine ⟨by rw [abs_neg, abs_abs]; exact b, ?_, rfl⟩
    rcases c1 with c | c
    · exact ⟨k1 + k2 + k3, by rw [← hc, c]; simp⟩
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 180) |>.mp c with e | e
      · exact ⟨k1 + k2 + k3 + 1, by rw [c]; push_cast at hc ⊢; linarith⟩
      · exact ⟨k1 + k2 + k3, by rw [c, ← hc, e]⟩
  · refine ⟨by rw [abs_abs]; exact b, ?_, rfl⟩
    rcases c1 with c | c
    · exact ⟨k1 + k2 + k3, by rw [← hc, c]; simp⟩
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 180) |>.mp c with e | e
      · exact ⟨k1 + k2 + k3, by rw [c, ← hc, e]⟩
      · exact ⟨k1 + k2 + k3 - 1, by rw [c]; push_cast at hc ⊢; linarith⟩
  · exact ⟨b, ⟨_, hc⟩, rfl⟩

/-- `ang_round` only moves an angle by rounding. -/
theorem ang_round_eq (x : ℝ) : ang_round x = x := by
  simp only [ang_round, id_run, id_pure, num_abs, num_sub, num_div, num_gt, num_copysign, zero_lit]
  have h (z : ℝ) : (if 0 < z - |x| then z - (z - |x|) else |x|) = |x| := by split_ifs <;> ring
  rw [h, abs_abs]
  split_ifs with c
  · rw [abs_of_neg c]; ring
  · exact abs_of_nonneg (not_lt.mp c)

/-- The two words of the accumulator keep the whole sum. -/
theorem acc_add_sum (s : Array ℝ) (y : ℝ) (h : s.size = 2) :
    (acc_add s y).size = 2 ∧ Rs.idx (acc_add s y) 0 + Rs.idx (acc_add s y) 1 = Rs.idx s 0 + Rs.idx s 1 + y := by
  obtain ⟨l⟩ := s
  match l, h with
  | [a, b], _ =>
    simp only [acc_add, id_run, id_pure, sumx_eq, idx0, idx1, num_eq, zero_lit, num_add]
    have e1 : Rs.setIdx (Rs.setIdx #[a, b] 0 (y + b + a)) 1 0 = #[y + b + a, 0] := rfl
    rw [e1]
    simp only [idx0, idx1]
    by_cases c : y + b + a = 0
    · erw [if_pos c]
      refine ⟨rfl, ?_⟩
      have e2 : Rs.setIdx #[y + b + a, 0] 0 (0 : ℝ) = #[0, 0] := rfl
      rw [e2]; simp only [idx0, idx1]; linarith
    · erw [if_neg c]
      refine ⟨rfl, ?_⟩
      have e2 : Rs.setIdx #[y + b + a, 0] 1 ((0 : ℝ) + 0) = #[y + b + a, 0 + 0] := rfl
      rw [e2]; simp only [idx0, idx1]; ring

/-! ## Sines and cosines of degrees -/

/-- The quotient by a right angle: at most 45 degrees are left, and the quadrant is the one of the quotient. -/
theorem remquo_quarter_spec (x : ℝ) : |(remquo_quarter x).1| ≤ 45 ∧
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
      · refine ⟨_, by simp only [c, if_true]; rfl, by omega, by omega, fun _ => ?_, fun h => by omega⟩
        push_cast
        rcases c with c | c
        · linarith
        · linarith [c.1]
      · refine ⟨_, by simp only [c, if_false]; rfl, a1, by omega, a3, fun h => ?_⟩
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
    rw [if_pos h, if_pos sg]
    refine ⟨by rw [abs_le] at n2 ⊢; constructor <;> linarith [n2.1, n2.2], 4 * k - n, by rw [e]; push_cast; ring, ?_⟩
    interval_cases n <;> simp
  · rw [abs_of_nonneg h] at n2
    have sg : ¬ Num.isSignNegative r = true := by show ¬ decide (r < 0) = true; simpa using h
    rw [if_neg (not_lt.mpr h), if_neg sg]
    refine ⟨n2, 4 * k + n, by rw [e]; push_cast; ring, ?_⟩
    interval_cases n <;> simp

theorem sincos_quadrant_spec (r x : ℝ) (k : ℤ) :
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

/-- `sincosdx` is the sine and the cosine of an angle in degrees, for every angle. -/
theorem sincosdx_eq (x : ℝ) : sincosdx x = (Real.sin (x * (Real.pi / 180)), Real.cos (x * (Real.pi / 180))) := by
  obtain ⟨-, k, h1, h2⟩ := remquo_quarter_spec x
  unfold sincosdx
  simp only [h1, h2, sincos_quadrant_spec, sub_add_cancel]

theorem sincosde_eq (x t : ℝ) : sincosde x t = (Real.sin ((x + t) * (Real.pi / 180)), Real.cos ((x + t) * (Real.pi / 180))) := by
  obtain ⟨-, k, h1, h2⟩ := remquo_quarter_spec x
  unfold sincosde
  simp only [h1, h2, sincos_quadrant_spec, ang_round_eq, num_add, show x - 90 * (k : ℝ) + t + 90 * k = x + t by ring]

/-- `norm2` gives a unit vector, along the one it is given. -/
theorem norm2_spec (s c : ℝ) (h : 0 < s ^ 2 + c ^ 2) :
    (norm2 s c).1 ^ 2 + (norm2 s c).2 ^ 2 = 1 ∧ s = √(s ^ 2 + c ^ 2) * (norm2 s c).1 ∧ c = √(s ^ 2 + c ^ 2) * (norm2 s c).2 := by
  simp only [norm2, id_run, id_pure, num_hypot, num_div]
  have h1 := Real.sq_sqrt h.le
  have h2 := Real.sqrt_pos.mpr h
  refine ⟨?_, by field_simp, by field_simp⟩
  rw [div_pow, div_pow, ← add_div, h1, div_self h.ne']

theorem arg_polar (r t : ℝ) (hr : 0 < r) (h : t ∈ Set.Ioc (-Real.pi) Real.pi) : Complex.arg ⟨r * Real.cos t, r * Real.sin t⟩ = t := by
  have : (⟨r * Real.cos t, r * Real.sin t⟩ : ℂ) = r * (Complex.cos t + Complex.sin t * Complex.I) := by
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  rw [this, Complex.arg_mul_cos_add_sin_mul_I hr h]

/-- `atan2dx` is the angle of the vector `(x, y)`, in degrees. -/
theorem atan2dx_eq (y x : ℝ) (h : x ≠ 0 ∨ y ≠ 0) : atan2dx y x = Complex.arg ⟨x, y⟩ / (Real.pi / 180) := by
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
      Complex.arg ⟨u, v⟩ = t := by rw [hu, hv]; exact arg_polar n t n0 ⟨h0, h1⟩
  have sg (a : ℝ) : Num.isSignNegative a = true ↔ a < 0 := by show decide (a < 0) = true ↔ _; simp
  have half (v : ℝ) : (if v < 0 then -|(180 : ℝ)| else |180|) = if v < 0 then -180 else 180 := by norm_num
  rw [← hT]
  simp only [atan2dx, id_run, id_pure, num_abs, num_gt, sg, num_neg, num_atan2, num_div, num_mul, num_sub, num_add, num_copysign, DEGREE, HD, QD, num_pi,
    show (180.0 : ℝ) = 180 by norm_num, show (90.0 : ℝ) = 90 by norm_num, half]
  by_cases a : |x| < |y| <;> by_cases b : y < 0
  · have ty : ¬ 0 ≤ T := by rw [tpos]; exact not_le.mpr b
    simp only [a, b, if_true, show (2 : ℤ) + 1 = 3 by norm_num]
    rw [ofcs (-y) x (T + Real.pi / 2) (by linarith) (by linarith [not_le.mp ty]) (by rw [Real.cos_add_pi_div_two, hy]; ring)
      (by rw [Real.sin_add_pi_div_two, hx])]
    field_simp; ring
  · have ty : 0 ≤ T := by rw [tpos]; exact not_lt.mp b
    simp only [a, b, if_true, if_false]
    rw [ofcs y x (Real.pi / 2 - T) (by linarith) (by linarith) (by rw [Real.cos_pi_div_two_sub, hy]) (by rw [Real.sin_pi_div_two_sub, hx])]
    field_simp; ring
  all_goals by_cases c : x < 0
  · have ty : ¬ 0 ≤ T := by rw [tpos]; exact not_le.mpr b
    simp only [a, b, c, if_true, if_false, show (0 : ℤ) + 1 = 1 by norm_num]
    rw [ofcs (-x) y (-Real.pi - T) (by linarith [not_le.mp ty]) (by linarith)
      (by rw [show -Real.pi - T = -(T + Real.pi) by ring, Real.cos_neg, Real.cos_add_pi, hx]; ring)
      (by rw [show -Real.pi - T = -(T + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi, hy]; ring)]
    field_simp; ring
  · simp only [a, c, if_false, ← hT]
  · have ty : 0 ≤ T := by rw [tpos]; exact not_lt.mp b
    simp only [a, b, c, if_true, if_false, show (0 : ℤ) + 1 = 1 by norm_num]
    rw [ofcs (-x) y (Real.pi - T) (by linarith) (by linarith) (by rw [Real.cos_pi_sub, hx]; ring) (by rw [Real.sin_pi_sub, hy])]
    field_simp; ring
  · simp only [a, c, if_false, ← hT]

/-! ## Clenshaw sums -/

/-- The state of `sin_series` and `cos_series`: what is summed so far, folded in two terms. -/
def Folded (c : Array ℝ) (f : ℤ → ℝ) (total : ℝ) (o : ℤ) (index : ℤ) (y0 y1 : ℝ) : Prop :=
  total = (∑ i ∈ Finset.range (index - o).toNat, Rs.idx c (i + o) * f (i + o)) + y0 * f index - y1 * f (index - 1)

theorem Folded.step {c : Array ℝ} {f : ℤ → ℝ} {total : ℝ} {o index : ℤ} {y0 y1 ar : ℝ} (h : Folded c f total o index y0 y1) (hi : o < index)
    (hrec : ∀ i, f i = ar * f (i - 1) - f (i - 2)) : Folded c f total o (index - 1) (ar * y0 - y1 + Rs.idx c (index - 1)) y0 := by
  unfold Folded at *
  have e : (index - o).toNat = (index - 1 - o).toNat + 1 := by omega
  rw [h, e, Finset.sum_range_succ, show (((index - 1 - o).toNat : ℕ) : ℤ) + o = index - 1 by omega, hrec index,
    show index - 1 - 1 = index - 2 by ring]
  ring

theorem Folded.loop {c : Array ℝ} {f : ℤ → ℝ} {total : ℝ} {o index : ℤ} {y0 y1 ar : ℝ} (h : Folded c f total o index y0 y1) (m : ℤ)
    (hm : 0 ≤ m) (hi : index = o + 2 * m) (hrec : ∀ i, f i = ar * f (i - 1) - f (i - 2)) :
    ∀ s, Id.run (forIn (Rs.rangeI 0 m) (index, y0, y1) fun _ s => (pure (ForInStep.yield
      (s.1 - 1 - 1, ar * (ar * s.2.1 - s.2.2 + Rs.idx c (s.1 - 1)) - s.2.1 + Rs.idx c (s.1 - 1 - 1), ar * s.2.1 - s.2.2 + Rs.idx c (s.1 - 1))) :
        Id (ForInStep (ℤ × ℝ × ℝ)))) = s → s.2.1 * f o - s.2.2 * f (o - 1) = total := by
  rintro s hs
  obtain ⟨g, hg⟩ : ∃ g : ℤ → (ℤ × ℝ × ℝ) → Id (ForInStep (ℤ × ℝ × ℝ)), g = fun _ s => (pure (ForInStep.yield
      (s.1 - 1 - 1, ar * (ar * s.2.1 - s.2.2 + Rs.idx c (s.1 - 1)) - s.2.1 + Rs.idx c (s.1 - 1 - 1), ar * s.2.1 - s.2.2 + Rs.idx c (s.1 - 1)))) := ⟨_, rfl⟩
  rw [← hg] at hs
  obtain ⟨P, hP⟩ : ∃ P : ℤ → (ℤ × ℝ × ℝ) → Prop, ∀ k i a b, P k (i, a, b) ↔ i = o + 2 * (m - k) ∧ Folded c f total o i a b :=
    ⟨fun k s => s.1 = o + 2 * (m - k) ∧ Folded c f total o s.1 s.2.1 s.2.2, fun _ _ _ _ => Iff.rfl⟩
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
  unfold Folded at h2
  rw [sub_self] at h2
  simp only [Int.toNat_zero, Finset.range_zero, Finset.sum_empty, zero_add] at h2
  exact h2.symm

theorem odd_bit (n : ℕ) : Rs.bitAnd (n : ℤ) 1 = ((n % 2 : ℕ) : ℤ) := by
  have := Nat.and_two_pow_sub_one_eq_mod n 1
  unfold Rs.bitAnd
  norm_num at this ⊢

/-- `sin_series` is `∑ cᵢ sin(2iθ)` for `i` from 1 to `n`. -/
theorem sin_series_eq (θ : ℝ) (c : Array ℝ) (n : ℕ) :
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
  have start : Folded c f total 1 (n + 1) 0 0 := by unfold Folded; simp [ht]
  have fin (a b : ℝ) (h : a * f 1 - b * f (1 - 1) = total) : 2 * Real.sin θ * Real.cos θ * a = total := by
    rw [← h]; simp only [hf]; push_cast; rw [show 2 * 1 * θ = 2 * θ by ring, Real.sin_two_mul]; simp; ring
  have goal : total = ∑ i ∈ Finset.range n, Rs.idx c ((i : ℤ) + 1) * Real.sin (2 * (((i : ℤ) + 1 : ℤ) : ℝ) * θ) := by rw [ht, hf]
  rw [← goal]
  unfold sin_series
  simp only [num_add, num_sub, num_mul, show (2.0 : ℝ) = 2 by norm_num, zero_lit, id_bind, odd_bit, ← har]
  have d : Int.tdiv (n : ℤ) 2 = ((n / 2 : ℕ) : ℤ) := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl
  split_ifs with h
  · have st := start.step (ar := ar) (by omega) hrec
    simp only [mul_zero, sub_zero, zero_add] at st
    exact fin _ _ (st.loop _ (by omega) (by omega) hrec _ rfl)
  · exact fin _ _ (start.loop _ (by omega) (by omega) hrec _ rfl)

/-- `cos_series` is `∑ cᵢ cos((2i + 1)θ)` for `i` from 0 to `n - 1`. -/
theorem cos_series_eq (θ : ℝ) (c : Array ℝ) (n : ℕ) :
    cos_series (Real.sin θ) (Real.cos θ) c n = ∑ i ∈ Finset.range n, Rs.idx c (i : ℤ) * Real.cos ((2 * ((i : ℤ) : ℝ) + 1) * θ) := by
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℝ, f = fun i : ℤ => Real.cos ((2 * (i : ℝ) + 1) * θ) := ⟨_, rfl⟩
  obtain ⟨ar, har⟩ : ∃ ar, ar = 2 * (Real.cos θ - Real.sin θ) * (Real.cos θ + Real.sin θ) := ⟨_, rfl⟩
  have hrec : ∀ i, f i = ar * f (i - 1) - f (i - 2) := by
    intro i
    have a2 : ar = 2 * Real.cos (2 * θ) := by rw [har, Real.cos_two_mul']; ring
    simp only [hf, a2]
    obtain ⟨g, hg⟩ : ∃ g, g = (2 * ((i : ℝ) - 1) + 1) * θ := ⟨_, rfl⟩
    push_cast
    rw [show (2 * (i : ℝ) + 1) * θ = g + 2 * θ by rw [hg]; ring, show (2 * ((i : ℝ) - 2) + 1) * θ = g - 2 * θ by rw [hg]; ring, ← hg,
      Real.cos_add, Real.cos_sub]
    ring
  obtain ⟨total, ht⟩ : ∃ t, t = ∑ i ∈ Finset.range n, Rs.idx c (i : ℤ) * f (i : ℤ) := ⟨_, rfl⟩
  have start : Folded c f total 0 n 0 0 := by unfold Folded; simp [ht]
  have fin (a b : ℝ) (h : a * f 0 - b * f (0 - 1) = total) : Real.cos θ * (a - b) = total := by
    rw [← h]; simp only [hf]; push_cast
    rw [show (2 * 0 + 1) * θ = θ by ring, show (2 * (-1) + 1) * θ = -θ by ring, Real.cos_neg]; ring
  have goal : total = ∑ i ∈ Finset.range n, Rs.idx c (i : ℤ) * Real.cos ((2 * ((i : ℤ) : ℝ) + 1) * θ) := by rw [ht, hf]
  rw [← goal]
  unfold cos_series
  simp only [num_add, num_sub, num_mul, show (2.0 : ℝ) = 2 by norm_num, zero_lit, id_bind, odd_bit, ← har]
  have d : Int.tdiv (n : ℤ) 2 = ((n / 2 : ℕ) : ℤ) := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; rfl
  split_ifs with h
  · have st := start.step (ar := ar) (by omega) hrec
    simp only [mul_zero, sub_zero, zero_add] at st
    exact fin _ _ (st.loop _ (by omega) (by omega) hrec _ rfl)
  · exact fin _ _ (start.loop _ (by omega) (by omega) hrec _ rfl)

/-! ## The astroid -/

theorem cbrt_cube (x : ℝ) : (Num.cbrt x : ℝ) ^ 3 = x := by
  show (SignType.sign x * |x| ^ (1 / 3 : ℝ) : ℝ) ^ 3 = x
  have h : (|x| ^ (1 / 3 : ℝ)) ^ 3 = |x| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]; norm_num
  rw [mul_pow, h]
  rcases lt_trichotomy x 0 with c | c | c
  · rw [sign_neg c, abs_of_neg c]; norm_num
  · rw [c]; simp
  · rw [sign_pos c, abs_of_pos c]; norm_num

/-- The root `u` of the resolvent cubic, by Cardan or by the cosine of a third of an angle. -/
theorem resolvent (s r : ℝ) (hs : 0 ≤ s) :
    let disc := s * (s + 2 * (r * (r * r)))
    let u := if 0 ≤ disc then
        let t := (Num.cbrt (s + r * (r * r) + if s + r * (r * r) < 0 then -√disc else √disc) : ℝ)
        r + (t + if ¬ t = 0 then r * r / t else 0)
      else r + 2 * r * Real.cos (Complex.arg ⟨-(s + r * (r * r)), √(-disc)⟩ / 3)
    u ^ 2 * (u - 3 * r) = 2 * s ∧ (s = 0 → 0 < r → 0 < u) := by
  intro disc u
  constructor
  swap
  · intro s0 r0
    have d0 : disc = 0 := by simp [disc, s0]
    have r3 : 0 < r * (r * r) := by positivity
    simp only [u, d0, le_refl, if_true, Real.sqrt_zero, s0, zero_add]
    rw [if_neg (not_lt.mpr r3.le), add_zero]
    have ct := cbrt_cube (r * (r * r))
    obtain ⟨t, ht⟩ : ∃ t, t = (Num.cbrt (r * (r * r)) : ℝ) := ⟨_, rfl⟩
    rw [← ht] at ct ⊢
    have tp : 0 < t := by
      by_contra h
      have : 0 ≤ (-t) ^ 3 := pow_nonneg (by linarith [not_lt.mp h]) 3
      nlinarith
    rw [if_pos tp.ne']
    positivity
  suffices h : ∃ z, u = r + z ∧ z ^ 3 - 3 * r ^ 2 * z = 2 * s + 2 * r ^ 3 by
    obtain ⟨z, h1, h2⟩ := h; rw [h1]; linear_combination h2
  by_cases hd : 0 ≤ disc
  · simp only [u, if_pos hd]
    refine ⟨_, rfl, ?_⟩
    have q := Real.sq_sqrt hd
    have hdd : disc = s * (s + 2 * (r * (r * r))) := rfl
    obtain ⟨T, hT⟩ : ∃ T, T = s + r * (r * r) + if s + r * (r * r) < 0 then -√disc else √disc := ⟨_, rfl⟩
    rw [← hT]
    have quad : T ^ 2 - 2 * (s + r ^ 3) * T + r ^ 6 = 0 := by
      rw [hT]; split_ifs <;> grind
    have ct := cbrt_cube T
    obtain ⟨t, ht⟩ : ∃ t, t = (Num.cbrt T : ℝ) := ⟨_, rfl⟩
    rw [← ht] at ct ⊢
    by_cases t0 : t = 0
    · have T0 : T = 0 := by rw [← ct, t0]; norm_num
      have r0 : r = 0 := by
        have : r ^ 6 = 0 := by rw [T0] at quad; linarith
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      have s0 : s = 0 := by
        have hq := Real.sqrt_nonneg disc
        rw [T0, r0] at hT
        rw [if_neg (by simpa using hs)] at hT
        linarith
      simp [t0, r0, s0]
    · rw [if_pos t0]
      have : (t ^ 3) ^ 2 - 2 * (s + r ^ 3) * t ^ 3 + r ^ 6 = 0 := by rw [ct]; exact quad
      field_simp
      linear_combination this
  · simp only [u, if_neg hd]
    refine ⟨_, rfl, ?_⟩
    have hd' : disc < 0 := not_le.mp hd
    have s0 : 0 < s := lt_of_le_of_ne hs (fun h => by simp [disc, ← h] at hd')
    have rn : s + 2 * (r * (r * r)) < 0 := by
      by_contra h
      exact hd (mul_nonneg hs (not_lt.mp h))
    have r0 : r < 0 := by
      by_contra h
      have := not_lt.mp h
      have : 0 ≤ r * (r * r) := by positivity
      linarith
    have q := Real.sq_sqrt (by linarith : 0 ≤ -disc)
    have hdd : disc = s * (s + 2 * (r * (r * r))) := rfl
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ⟨-(s + r * (r * r)), √(-disc)⟩ := ⟨_, rfl⟩
    have hn : ‖c‖ = -(r ^ 3) := by
      rw [hc, Complex.norm_def, Complex.normSq_mk]
      have : -(s + r * (r * r)) * -(s + r * (r * r)) + √(-disc) * √(-disc) = (-(r ^ 3)) ^ 2 := by grind
      rw [this, Real.sqrt_sq]
      have : 0 < (-r) ^ 3 := by have : 0 < -r := by linarith
                                positivity
      nlinarith
    have c0 : c ≠ 0 := by
      intro h; rw [h, norm_zero] at hn
      have : r ^ 3 = 0 := by linarith
      exact r0.ne (pow_eq_zero_iff (by norm_num) |>.mp this)
    have ca := Complex.cos_arg c0
    rw [hn] at ca
    rw [← hc]
    have three := Real.cos_three_mul (Complex.arg c / 3)
    rw [show 3 * (Complex.arg c / 3) = Complex.arg c by ring, ca, hc] at three
    simp only at three
    have r3 : r ^ 3 ≠ 0 := pow_ne_zero 3 r0.ne
    have : 4 * Real.cos (Complex.arg c / 3) ^ 3 - 3 * Real.cos (Complex.arg c / 3) = (s + r * (r * r)) / r ^ 3 := by
      rw [← hc] at three
      rw [← three, neg_div_neg_eq]
    have : r ^ 3 * (4 * Real.cos (Complex.arg c / 3) ^ 3 - 3 * Real.cos (Complex.arg c / 3)) = s + r * (r * r) := by
      rw [this, mul_div_cancel₀ _ r3]
    linear_combination 2 * this

/-- The end of `astroid`, from a root of the cubic. -/
theorem astroid_end (x y r s u k : ℝ) (hr : r = (x * x + y * y - 1) / 6) (hs : s = x * x * (y * y) / 4) (hu : u ^ 2 * (u - 3 * r) = 2 * s)
    (pos : y ≠ 0 ∨ 0 < u)
    (hk : k = (if u < 0 then y * y / (√(u * u + y * y) - u) else u + √(u * u + y * y)) /
      (√((if u < 0 then y * y / (√(u * u + y * y) - u) else u + √(u * u + y * y)) +
        ((if u < 0 then y * y / (√(u * u + y * y) - u) else u + √(u * u + y * y)) - y * y) / (2 * √(u * u + y * y)) *
        (((if u < 0 then y * y / (√(u * u + y * y) - u) else u + √(u * u + y * y)) - y * y) / (2 * √(u * u + y * y)))) +
        ((if u < 0 then y * y / (√(u * u + y * y) - u) else u + √(u * u + y * y)) - y * y) / (2 * √(u * u + y * y)))) :
    k ^ 4 + 2 * k ^ 3 - (x ^ 2 + y ^ 2 - 1) * k ^ 2 - 2 * y ^ 2 * k - y ^ 2 = 0 ∧ 0 < k := by
  obtain ⟨v, hv⟩ : ∃ v, v = √(u * u + y * y) := ⟨_, rfl⟩
  have v2 : v ^ 2 = u ^ 2 + y ^ 2 := by rw [hv, Real.sq_sqrt (add_nonneg (mul_self_nonneg u) (mul_self_nonneg y))]; ring
  have p0 : 0 < u * u + y * y := by
    rcases pos with h | h
    · have := mul_self_pos.mpr h; have := mul_self_nonneg u; linarith
    · have := mul_pos h h; have := mul_self_nonneg y; linarith
  have v0 : 0 < v := by rw [hv]; exact Real.sqrt_pos.mpr p0
  have uv0 : 0 < u + v := by
    rcases pos with h | h
    · have : 0 < y ^ 2 := by positivity
      have := abs_lt_of_sq_lt_sq (by linarith : u ^ 2 < v ^ 2) v0.le
      linarith [(abs_lt.mp this).1]
    · linarith
  have e : (if u < 0 then y * y / (v - u) else u + v) = u + v := by
    split_ifs with h
    · rw [div_eq_iff (by linarith)]; linear_combination -v2
    · rfl
  rw [← hv, e] at hk
  obtain ⟨w, hw⟩ : ∃ w, w = (u + v - y * y) / (2 * v) := ⟨_, rfl⟩
  rw [← hw] at hk
  have w2 : 2 * v * w = u + v - y ^ 2 := by rw [hw]; field_simp
  obtain ⟨m, hm⟩ : ∃ m, m = √(u + v + w * w) := ⟨_, rfl⟩
  have m2 : m ^ 2 = u + v + w ^ 2 := by rw [hm, Real.sq_sqrt (add_nonneg uv0.le (mul_self_nonneg w))]; ring
  have m0 : 0 ≤ m := by rw [hm]; exact Real.sqrt_nonneg _
  have mw : |w| < m := abs_lt_of_sq_lt_sq (by linarith) m0
  have mw1 : 0 < m + w := by linarith [(abs_lt.mp mw).1]
  rw [← hm] at hk
  have kq : k = m - w := by rw [hk, div_eq_iff mw1.ne']; linear_combination -m2
  have k1 : k ^ 2 + 2 * w * k - (u + v) = 0 := by rw [kq]; linear_combination m2
  refine ⟨?_, by rw [kq]; linarith [(abs_lt.mp mw).2]⟩
  have fin : k ^ 4 + 2 * k ^ 3 - (x ^ 2 + y ^ 2 - 1) * k ^ 2 - 2 * y ^ 2 * k - y ^ 2 =
      (k ^ 2 + 2 * w * k - (u + v)) * (k ^ 2 + (2 - 2 * w) * k + (v - u)) := by
    have c2 : 4 * w * (1 - w) = 2 * u - 6 * r := by
      have : v ^ 2 * (4 * w * (1 - w)) = v ^ 2 * (2 * u - 6 * r) := by
        have a1 : v ^ 2 * (4 * w * (1 - w)) = (2 * v * w) * (2 * v - 2 * v * w) := by ring
        rw [a1, w2, v2]
        subst hs hr
        linear_combination (-2) * hu + v2
      exact mul_left_cancel₀ (by positivity) this
    have c2' : x ^ 2 + y ^ 2 - 1 = 6 * r := by rw [hr]; ring
    rw [c2']
    linear_combination (-(k ^ 2)) * c2 + (-2 * k) * w2 + v2
  rw [fin, k1, zero_mul]

/-- `astroid` solves the quartic `k⁴ + 2k³ - (x² + y² - 1)k² - 2y²k - y² = 0` (Karney 2013, section 4), and gives
the positive root when the point is not on the segment `y = 0`, `|x| ≤ 1`. There it gives 0, a root too. -/
theorem astroid_spec (x y : ℝ) :
    let k := astroid x y
    k ^ 4 + 2 * k ^ 3 - (x ^ 2 + y ^ 2 - 1) * k ^ 2 - 2 * y ^ 2 * k - y ^ 2 = 0 ∧
      (y ≠ 0 ∨ 1 < x ^ 2 → 0 < k) ∧ (y = 0 ∧ x ^ 2 ≤ 1 → k = 0) := by
  intro k
  have hk : k = astroid x y := rfl
  simp only [astroid, sq, id_run, id_pure, num_add, num_sub, num_mul, num_div, num_eq, num_le, num_lt, num_ge, num_neg, num_sqrt, num_cos, num_atan2,
    zero_lit, one_lit, show (6.0 : ℝ) = 6 by norm_num, show (4.0 : ℝ) = 4 by norm_num, show (2.0 : ℝ) = 2 by norm_num, show (3.0 : ℝ) = 3 by norm_num] at hk
  obtain ⟨r, hr⟩ : ∃ r, r = (x * x + y * y - 1) / 6 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = x * x * (y * y) / 4 := ⟨_, rfl⟩
  have res := resolvent s r (by rw [hs]; have := mul_nonneg (mul_self_nonneg x) (mul_self_nonneg y); linarith)
  simp only at res
  simp only [← hr, ← hs] at hk
  by_cases c : y * y = 0 ∧ r ≤ 0
  · rw [if_neg (not_not.mpr c)] at hk
    have y0 : y = 0 := mul_self_eq_zero.mp c.1
    have x1 : x ^ 2 ≤ 1 := by have := c.2; rw [hr, y0] at this; linarith
    refine ⟨by rw [hk, y0]; ring, fun h => ?_, fun _ => hk⟩
    rcases h with h | h
    · exact absurd y0 h
    · linarith
  · rw [if_pos c] at hk
    have p1 : y ≠ 0 ∨ (s = 0 ∧ 0 < r) := by
      by_cases y0 : y = 0
      · right
        exact ⟨by rw [hs, y0]; ring, by by_contra h; exact c ⟨by rw [y0]; ring, not_lt.mp h⟩⟩
      · exact Or.inl y0
    have fin : k ^ 4 + 2 * k ^ 3 - (x ^ 2 + y ^ 2 - 1) * k ^ 2 - 2 * y ^ 2 * k - y ^ 2 = 0 ∧ 0 < k := by
      by_cases d : 0 ≤ s * (s + 2 * (r * (r * r)))
      · simp only [if_pos d] at res hk
        exact astroid_end x y r s _ k hr hs res.1 (p1.imp id fun h => res.2 h.1 h.2) hk
      · simp only [if_neg d] at res hk
        exact astroid_end x y r s _ k hr hs res.1 (p1.imp id fun h => res.2 h.1 h.2) hk
    refine ⟨fin.1, fun _ => fin.2, fun h => absurd ⟨by rw [h.1]; ring, by rw [hr, h.1]; linarith [h.2]⟩ c⟩

end ProjModel.Gen.geodesic

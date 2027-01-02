import ProjProofs.LemmasC
import ProjModel.Gen.geodesic.s00

/-! # `geodesic`: the relation of Clairaut, on every ellipsoid -/

set_option linter.unusedSimpArgs false

namespace ProjModel.X3Clairaut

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

/-- The constants of the start of a line without capabilities, on any ellipsoid. -/
theorem x3_d_start (g : Geodesic ℝ) (lat1 lon1 azi1 : ℝ) (hl : |lat1| ≤ 90) (hc : (tiny : ℝ) ≤ cosReduced g.f1 lat1) :
    let L := GeodesicLine.plain g lat1 lon1 azi1
    let al := azi1 * (π / 180)
    let cs := if ¬ sinReduced g.f1 lat1 = 0 ∨ ¬ cos al = 0 then cosReduced g.f1 lat1 * cos al else 1
    L.caps = 35723 ∧ L.f1 = g.f1 ∧ L.salp0 = sin al * cosReduced g.f1 lat1 ∧
      L.calp0 = √(cos al ^ 2 + (sin al * sinReduced g.f1 lat1) ^ 2) ∧
      L.ssig1 = (norm2 (sinReduced g.f1 lat1) cs).1 ∧ L.csig1 = (norm2 (sinReduced g.f1 lat1) cs).2 := by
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
  have caps : Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.bitOr (GEOD_DISTANCE_IN (α := ℝ)) (GEOD_LONGITUDE (α := ℝ)))
      (GEOD_LATITUDE (α := ℝ))) (GEOD_AZIMUTH (α := ℝ))) (GEOD_LONG_UNROLL (α := ℝ)) = 35723 := by
    show Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.shl 1 11) (Rs.shl 1 0)) (Rs.shl 1 1))
      (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3))) (Rs.shl 1 7)) (Rs.shl 1 9)) (Rs.shl 1 15) = 35723
    decide
  have z00 : ¬ (0 : ℤ) ≠ 0 := by simp
  have mx : max (tiny : ℝ) (cosReduced g.f1 lat1) = cosReduced g.f1 lat1 := max_eq_right hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [L] <;>
    unfold GeodesicLine.plain GeodesicLine.new GeodesicLine.start <;>
    simp only [azs, lat, id_run, id_pure, z00, ite_false, caps, num_mul, nn, num_max, mx, num_hypot, num_eq, zero_lit,
      show (1.0 : ℝ) = 1 by norm_num] <;>
    simp only [apply_ite (GeodesicLine.caps (α := ℝ)), apply_ite (GeodesicLine.f1 (α := ℝ)),
      apply_ite (GeodesicLine.salp0 (α := ℝ)), apply_ite (GeodesicLine.calp0 (α := ℝ)),
      apply_ite (GeodesicLine.ssig1 (α := ℝ)), apply_ite (GeodesicLine.csig1 (α := ℝ)), ite_self, cs]

theorem x3_d_reduced_one {f1 lat : ℝ} (hf : f1 ≠ 0) : cosReduced f1 lat ^ 2 + sinReduced f1 lat ^ 2 = 1 := by
  unfold cosReduced sinReduced
  have pos : 0 < cos (lat * (π / 180)) ^ 2 + (f1 * sin (lat * (π / 180))) ^ 2 := by
    by_cases h : cos (lat * (π / 180)) = 0
    · have : sin (lat * (π / 180)) ^ 2 = 1 := by have := sin_sq_add_cos_sq (lat * (π / 180)); rw [h] at this; linarith
      rw [h, mul_pow, this]
      positivity
    · positivity
  rw [div_pow, div_pow, sq_sqrt pos.le, ← add_div, div_self pos.ne']

/-- The arc of the auxiliary sphere that a line finds for a distance: the series, then a step of Newton when the flattening
is above `1/100`. -/
def arcFound (L : GeodesicLine ℝ) (s : ℝ) : ℝ :=
  let t := s / (L.b * ((1.0 : ℝ) + L.a1m1))
  let sig := t - (-(sin_series (L.stau1 * cos t + L.ctau1 * sin t) (L.ctau1 * cos t - L.stau1 * sin t) L.c1pa
    (N_SERIES (α := ℝ))) - L.b11)
  let ssig2 := L.ssig1 * cos sig + L.csig1 * sin sig
  let csig2 := L.csig1 * cos sig - L.ssig1 * sin sig
  if (0.01 : ℝ) < |L.f| then
    sig - (((1.0 : ℝ) + L.a1m1) * (sig + (sin_series ssig2 csig2 L.c1a (N_SERIES (α := ℝ)) - L.b11)) - s / L.b) /
      √((1.0 : ℝ) + L.k2 * Gen.geodesic.sq ssig2)
  else sig

set_option maxHeartbeats 800000 in
/-- The place and the azimuth that a line answers for a distance, through the arc that it finds. -/
theorem x3_d_position (L : GeodesicLine ℝ) (hcaps : L.caps = 35723) (s : ℝ) :
    let sig := arcFound L s
    let ssig2 := L.ssig1 * cos sig + L.csig1 * sin sig
    let csig2 := L.csig1 * cos sig - L.ssig1 * sin sig
    let cbet2 := √(L.salp0 ^ 2 + (L.calp0 * csig2) ^ 2)
    cbet2 ≠ 0 → (L.position_azimuth s).1 = atan2dx (L.calp0 * ssig2) (L.f1 * cbet2) ∧
      (L.position_azimuth s).2.2 = atan2dx L.salp0 (L.calp0 * csig2) := by
  have want : Rs.bitOr (Rs.bitOr (GEOD_LATITUDE (α := ℝ)) (GEOD_LONGITUDE (α := ℝ))) (GEOD_AZIMUTH (α := ℝ)) = 904 := by
    show Rs.bitOr (Rs.bitOr (Rs.shl 1 7) (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3))) (Rs.shl 1 9) = 904
    decide
  have om : Rs.bitAnd (Rs.bitAnd 904 35723) (OUT_ALL (α := ℝ)) = 896 := by
    show Rs.bitAnd (Rs.bitAnd 904 35723) 32640 = 896
    decide
  have arc : ¬ Rs.bitAnd 0 (GEOD_ARCMODE (α := ℝ)) ≠ 0 := by
    show ¬ Rs.bitAnd 0 1 ≠ 0; decide
  have din : Rs.bitAnd 35723 (Rs.bitAnd (GEOD_DISTANCE_IN (α := ℝ)) (OUT_ALL (α := ℝ))) ≠ 0 := by
    show Rs.bitAnd 35723 (Rs.bitAnd (Rs.bitOr (Rs.bitOr (Rs.shl 1 11) (Rs.shl 1 0)) (Rs.shl 1 1)) 32640) ≠ 0
    decide
  have n1 : ¬ Rs.bitAnd 896 (Rs.bitOr (Rs.bitOr (GEOD_DISTANCE (α := ℝ)) (GEOD_REDUCEDLENGTH (α := ℝ)))
      (GEOD_GEODESICSCALE (α := ℝ))) ≠ 0 := by
    show ¬ Rs.bitAnd 896 (Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.shl 1 10) (Rs.shl 1 0))
      (Rs.bitOr (Rs.bitOr (Rs.shl 1 12) (Rs.shl 1 0)) (Rs.shl 1 2)))
      (Rs.bitOr (Rs.bitOr (Rs.shl 1 13) (Rs.shl 1 0)) (Rs.shl 1 2))) ≠ 0
    decide
  have n2 : ¬ Rs.bitAnd 896 (GEOD_DISTANCE (α := ℝ)) ≠ 0 := by
    show ¬ Rs.bitAnd 896 (Rs.bitOr (Rs.shl 1 10) (Rs.shl 1 0)) ≠ 0; decide
  have y1 : Rs.bitAnd 896 (GEOD_LONGITUDE (α := ℝ)) ≠ 0 := by
    show Rs.bitAnd 896 (Rs.bitOr (Rs.shl 1 8) (Rs.shl 1 3)) ≠ 0; decide
  have y2 : Rs.bitAnd 896 (GEOD_LATITUDE (α := ℝ)) ≠ 0 := by show Rs.bitAnd 896 (Rs.shl 1 7) ≠ 0; decide
  have y3 : Rs.bitAnd 896 (GEOD_AZIMUTH (α := ℝ)) ≠ 0 := by show Rs.bitAnd 896 (Rs.shl 1 9) ≠ 0; decide
  have n3 : ¬ Rs.bitAnd 896 (Rs.bitOr (GEOD_REDUCEDLENGTH (α := ℝ)) (GEOD_GEODESICSCALE (α := ℝ))) ≠ 0 := by
    show ¬ Rs.bitAnd 896 (Rs.bitOr (Rs.bitOr (Rs.bitOr (Rs.shl 1 12) (Rs.shl 1 0)) (Rs.shl 1 2))
      (Rs.bitOr (Rs.bitOr (Rs.shl 1 13) (Rs.shl 1 0)) (Rs.shl 1 2))) ≠ 0
    decide
  have n4 : ¬ Rs.bitAnd 896 (GEOD_AREA (α := ℝ)) ≠ 0 := by
    show ¬ Rs.bitAnd 896 (Rs.bitOr (Rs.shl 1 14) (Rs.shl 1 4)) ≠ 0; decide
  have arcF : ¬ (false = true) := by simp
  intro sig ssig2 csig2 cbet2 hne
  simp only [cbet2, csig2, ssig2, sig] at hne ⊢
  clear cbet2 csig2 ssig2 sig
  unfold arcFound at hne ⊢
  unfold GeodesicLine.position_azimuth GeodesicLine.genposition
  by_cases hf : (0.01 : ℝ) < |L.f|
  all_goals
    simp only [hf, ite_true, ite_false] at hne ⊢
    simp only [id_run, id_pure, want, hcaps, om, arc, decide_false, din, not_false_eq_true, not_true_eq_false, or_true,
      or_false, false_or, ite_false, ite_true, arcF, n1, n2, y1, y2, y3, n3, n4, num_abs, num_gt, hf, num_add, num_mul,
      num_div, num_sub, num_neg, num_sin, num_cos, num_sqrt, num_hypot, num_eq, zero_lit, Bool.false_eq_true, ne_eq, hne, and_self]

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

/-- The direct problem, on every ellipsoid (`f1 = 1 - f > 0`, oblate, prolate or sphere, any flattening), from any start
that is not within `1.5e-154` of a pole, for any azimuth and any distance that does not end at a pole: the place and the
azimuth answered satisfy the relation of Clairaut exactly, the radius of the parallel times the sine of the azimuth is the
same at both ends; and on the auxiliary sphere of the reduced latitudes they are at the end of the arc of great circle of
length `arcFound` that leaves the start in its azimuth. -/
theorem x3_geodesic_clairaut (g : Geodesic ℝ) (hf : 0 < g.f1) (lat1 lon1 azi1 s : ℝ) (hl : |lat1| ≤ 90)
    (hc : (tiny : ℝ) ≤ cosReduced g.f1 lat1) :
    let L := GeodesicLine.plain g lat1 lon1 azi1
    let r := L.position_azimuth s
    let al1 := azi1 * (π / 180)
    let al2 := r.2.2 * (π / 180)
    let sig := arcFound L s
    let north := cosReduced g.f1 lat1 * cos al1 * cos sig - sinReduced g.f1 lat1 * sin sig
    sin al1 ≠ 0 ∨ north ≠ 0 →
      cosReduced g.f1 r.1 * sin al2 = cosReduced g.f1 lat1 * sin al1 ∧
      cosReduced g.f1 r.1 * cos al2 = north ∧
      sinReduced g.f1 r.1 = sinReduced g.f1 lat1 * cos sig + cosReduced g.f1 lat1 * cos al1 * sin sig := by
  intro L r al1 al2 sig north hne
  obtain ⟨caps, e1, e2, e3, e4, e5⟩ := x3_d_start g lat1 lon1 azi1 hl hc
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  have c0 : 0 < cosReduced g.f1 lat1 := lt_of_lt_of_le t0 hc
  have b1 := x3_d_reduced_one (lat := lat1) hf.ne'
  have a1 := sin_sq_add_cos_sq al1
  obtain ⟨n1, n2⟩ := x3_d_node b1 a1 c0 _ rfl
  have pos := x3_d_position L caps s
  simp only at pos
  change _ → r.1 = _ ∧ r.2.2 = _ at pos
  rw [← e3, ← e4] at n1
  rw [← e3, ← e5] at n2
  have up : L.calp0 * (L.ssig1 * cos sig + L.csig1 * sin sig) =
      sinReduced g.f1 lat1 * cos sig + cosReduced g.f1 lat1 * cos al1 * sin sig := by
    linear_combination cos sig * n1 + sin sig * n2
  have no : L.calp0 * (L.csig1 * cos sig - L.ssig1 * sin sig) = north := by
    linear_combination cos sig * n2 - sin sig * n1
  change L.salp0 = _ at e2
  change L.f1 = _ at e1
  rw [up, no, e1, e2] at pos
  obtain ⟨u, hu⟩ : ∃ u, u = sinReduced g.f1 lat1 * cos sig + cosReduced g.f1 lat1 * cos al1 * sin sig := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = sin al1 * cosReduced g.f1 lat1 := ⟨_, rfl⟩
  have en : 0 < e ^ 2 + north ^ 2 := by
    rcases hne with h | h
    · have : e ≠ 0 := by rw [he]; exact mul_ne_zero h c0.ne'
      positivity
    · positivity
  have one : u ^ 2 + (e ^ 2 + north ^ 2) = 1 := by
    rw [hu, he]
    simp only [north]
    linear_combination (sinReduced g.f1 lat1 ^ 2 + (cosReduced g.f1 lat1 * cos al1) ^ 2) * sin_sq_add_cos_sq sig +
      b1 + cosReduced g.f1 lat1 ^ 2 * a1
  rw [← hu, ← he] at pos
  rw [← hu]
  obtain ⟨w, hw⟩ : ∃ w, w = √(e ^ 2 + north ^ 2) := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; exact sqrt_pos.mpr en
  have w2 : w ^ 2 = e ^ 2 + north ^ 2 := by rw [hw]; exact sq_sqrt en.le
  rw [← hw] at pos
  obtain ⟨p1, p2⟩ := pos w0.ne'
  obtain ⟨c1, s1⟩ := x3_d_atan u (g.f1 * w) (Or.inl (mul_pos hf w0).ne')
  obtain ⟨c2, s2⟩ := x3_d_atan e north (by
    rcases hne with h | h
    · exact Or.inr (by rw [he]; exact mul_ne_zero h c0.ne')
    · exact Or.inl h)
  rw [← p1] at c1 s1
  rw [← p2] at c2 s2
  rw [show north ^ 2 + e ^ 2 = e ^ 2 + north ^ 2 by ring, ← hw] at c2 s2
  obtain ⟨D, hD⟩ : ∃ D, D = √((g.f1 * w) ^ 2 + u ^ 2) := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; exact sqrt_pos.mpr (by positivity)
  rw [← hD] at c1 s1
  have den : √(cos (r.1 * (π / 180)) ^ 2 + (g.f1 * sin (r.1 * (π / 180))) ^ 2) = g.f1 / D := by
    rw [c1, s1, show (g.f1 * w / D) ^ 2 + (g.f1 * (u / D)) ^ 2 = (g.f1 / D) ^ 2 * (u ^ 2 + w ^ 2) by ring, w2, one, mul_one,
      sqrt_sq (by positivity)]
  have cr : cosReduced g.f1 r.1 = w := by
    unfold cosReduced; rw [den, c1]; field_simp
  have sr : sinReduced g.f1 r.1 = u := by
    unfold sinReduced; rw [den, s1]; field_simp
  refine ⟨?_, ?_, sr⟩
  · rw [cr]; simp only [al2]; rw [s2, mul_div_cancel₀ _ w0.ne', he]; ring
  · rw [cr]; simp only [al2]; rw [c2, mul_div_cancel₀ _ w0.ne']

end

end ProjModel.X3Clairaut

import ProjProofs.Core.MeridianArc

/-! # `projmath`: the round trips of the auxiliary latitudes

The tables that go from the geographic latitude to the rectifying, authalic and conformal ones and back are cut at `n⁶`.
Here the two tables of each pair are composed: every term up to `n⁶` cancels, whatever the latitude, and what is left is
bounded. -/

namespace ProjModel.Gen.projmath

open Real LemmasB

/-! ## Two series composed -/

/-- The exponential cut before `xᵐ`, turned by `a`. -/
theorem taylor (a x : ℝ) (m : ℕ) (h : |x| / m.succ ≤ 1 / 2) (S C : ℝ)
    (hS : (⟨C, S⟩ : ℂ) = ∑ j ∈ Finset.range m, ((x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) :
    |sin (a + x) - (sin a * C + cos a * S)| ≤ |x| ^ m / m.factorial * 2 := by
  have hx : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  have b := Complex.exp_bound' (x := (x : ℂ) * Complex.I) (n := m) (by rw [hx]; exact h)
  rw [hx, ← hS] at b
  have e : sin (a + x) - (sin a * C + cos a * S) =
      (Complex.exp ((a : ℂ) * Complex.I) * (Complex.exp ((x : ℂ) * Complex.I) - ⟨C, S⟩)).im := by
    rw [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sin_add]
    ring
  rw [e]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact b

/-- What is left of `g ∘ f` over `sin 2φ`, the series being cut where they pass the sixth order; `c` is `cos 2φ`. -/
noncomputable def left (f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 g6 c : ℝ) : ℝ :=
  let A := f1 + f2 * (2 * c) + f3 * (4 * c ^ 2 - 1) + f4 * (8 * c ^ 3 - 4 * c) + f5 * (16 * c ^ 4 - 12 * c ^ 2 + 1) +
    f6 * (32 * c ^ 5 - 32 * c ^ 3 + 6 * c)
  let t := 2 * A
  let q := (1 - c ^ 2) * t ^ 2
  A + g1 * (1 - q / 2 + q ^ 2 / 24 + c * (t * (1 - q / 6 + q ^ 2 / 120))) +
    g2 * (2 * c * (1 - 2 * q + 2 / 3 * q ^ 2) + (2 * c ^ 2 - 1) * (2 * t * (1 - 2 / 3 * q))) +
    g3 * ((4 * c ^ 2 - 1) * (1 - 9 / 2 * q) + (4 * c ^ 3 - 3 * c) * (3 * t * (1 - 3 / 2 * q))) +
    g4 * ((8 * c ^ 3 - 4 * c) * (1 - 8 * q) + (8 * c ^ 4 - 8 * c ^ 2 + 1) * (4 * t)) +
    g5 * (16 * c ^ 4 - 12 * c ^ 2 + 1 + (16 * c ^ 5 - 20 * c ^ 3 + 5 * c) * (5 * t)) +
    g6 * (32 * c ^ 5 - 32 * c ^ 3 + 6 * c)

theorem sin_multiples (x : ℝ) : sin (2 * x) = sin x * (2 * cos x) ∧ sin (3 * x) = sin x * (4 * cos x ^ 2 - 1) ∧
    sin (4 * x) = sin x * (8 * cos x ^ 3 - 4 * cos x) ∧ sin (5 * x) = sin x * (16 * cos x ^ 4 - 12 * cos x ^ 2 + 1) ∧
    sin (6 * x) = sin x * (32 * cos x ^ 5 - 32 * cos x ^ 3 + 6 * cos x) := by
  have next : ∀ k : ℝ, sin ((k + 2) * x) = 2 * cos x * sin ((k + 1) * x) - sin (k * x) := by
    intro k
    rw [show (k + 2) * x = (k + 1) * x + x by ring, show k * x = (k + 1) * x - x by ring, sin_add, sin_sub]; ring
  have a := sin_two_mul x
  have b := next 1
  have c := next 2
  have d := next 3
  have e := next 4
  norm_num at b c d e
  rw [a] at b
  rw [b, a] at c
  rw [c, b] at d
  rw [d, c] at e
  refine ⟨by rw [a]; ring, by rw [b]; ring, by rw [c]; ring, by rw [d]; ring, by rw [e]; ring⟩

theorem convert_six (f1 f2 f3 f4 f5 f6 x : ℝ) : auxlat_convert x #[f1, f2, f3, f4, f5, f6] = x + (f1 * sin (2 * x) +
    f2 * sin (4 * x) + f3 * sin (6 * x) + f4 * sin (8 * x) + f5 * sin (10 * x) + f6 * sin (12 * x)) := by
  rw [auxlat_eq _ _ (by simp [Rs.loopFuel])]
  simp only [List.size_toArray, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Array.getD]

set_option maxHeartbeats 1600000 in
/-- Two series of six terms, one after the other: `left` and the remainders of the exponentials. `τ` bounds twice what
the first series moves. -/
theorem compose (f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 g6 φ τ : ℝ)
    (hτ : 2 * (|f1| + |f2| + |f3| + |f4| + |f5| + |f6|) ≤ τ) (h6 : τ ≤ 1 / 6) :
    |auxlat_convert (auxlat_convert φ #[f1, f2, f3, f4, f5, f6]) #[g1, g2, g3, g4, g5, g6] - φ| ≤
      |left f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 g6 (cos (2 * φ))| + (|g1| * (τ ^ 6 / 360) + |g2| * ((2 * τ) ^ 5 / 60) +
        |g3| * ((3 * τ) ^ 4 / 12) + |g4| * ((4 * τ) ^ 3 / 3) + |g5| * (5 * τ) ^ 2 + |g6| * (2 * (6 * τ))) := by
  obtain ⟨s2, s3, s4, s5, s6⟩ := sin_multiples (2 * φ)
  obtain ⟨c2, c3, c4, c5, c6⟩ := cos_multiples (2 * φ)
  have hs := sin_sq_add_cos_sq (2 * φ)
  have hs1 := abs_sin_le_one (2 * φ)
  rw [convert_six, convert_six]
  obtain ⟨B, hB⟩ : ∃ B, B = f1 * sin (2 * φ) + f2 * sin (4 * φ) + f3 * sin (6 * φ) + f4 * sin (8 * φ) +
    f5 * sin (10 * φ) + f6 * sin (12 * φ) := ⟨_, rfl⟩
  rw [← hB]
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * B := ⟨_, rfl⟩
  have hBτ : |t| ≤ τ := by
    have m : ∀ a b : ℝ, |a * sin b| ≤ |a| := fun a b => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    rw [ht, abs_mul, abs_two, hB]
    refine le_trans ?_ hτ
    gcongr
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (m _ _) (m _ _))) (m _ _))) (m _ _)))
      (m _ _))) (m _ _))
  have hτ0 : 0 ≤ τ := (abs_nonneg t).trans hBτ
  have hk : ∀ k : ℝ, 0 ≤ k → |k * t| ≤ k * τ := fun k h => by rw [abs_mul, abs_of_nonneg h]; gcongr
  have kb : ∀ (k : ℝ) (m : ℕ), 0 ≤ k → k ≤ 6 → 1 ≤ m → |k * t| / m.succ ≤ 1 / 2 := by
    intro k m h0 h1 hm
    have h2 : (2 : ℝ) ≤ m.succ := by exact_mod_cast Nat.succ_le_succ hm
    have h3 : |k * t| ≤ 1 := (hk k h0).trans (by nlinarith)
    rw [div_le_iff₀ (by linarith)]; linarith
  have r1 := taylor (2 * φ) (1 * t) 6 (kb 1 6 (by norm_num) (by norm_num) (by norm_num))
    ((1 * t) - (1 * t) ^ 3 / 6 + (1 * t) ^ 5 / 120) (1 - (1 * t) ^ 2 / 2 + (1 * t) ^ 4 / 24) (by
      apply Complex.ext <;> simp [Finset.sum_range_succ, pow_succ, Nat.factorial] <;> ring)
  have r2 := taylor (4 * φ) (2 * t) 5 (kb 2 5 (by norm_num) (by norm_num) (by norm_num))
    ((2 * t) - (2 * t) ^ 3 / 6) (1 - (2 * t) ^ 2 / 2 + (2 * t) ^ 4 / 24) (by
      apply Complex.ext <;> simp [Finset.sum_range_succ, pow_succ, Nat.factorial] <;> ring)
  have r3 := taylor (6 * φ) (3 * t) 4 (kb 3 4 (by norm_num) (by norm_num) (by norm_num))
    ((3 * t) - (3 * t) ^ 3 / 6) (1 - (3 * t) ^ 2 / 2) (by
      apply Complex.ext <;> simp [Finset.sum_range_succ, pow_succ, Nat.factorial] <;> ring)
  have r4 := taylor (8 * φ) (4 * t) 3 (kb 4 3 (by norm_num) (by norm_num) (by norm_num))
    (4 * t) (1 - (4 * t) ^ 2 / 2) (by
      apply Complex.ext <;> simp [Finset.sum_range_succ, pow_succ, Nat.factorial] <;> ring)
  have r5 := taylor (10 * φ) (5 * t) 2 (kb 5 2 (by norm_num) (by norm_num) (by norm_num))
    (5 * t) 1 (by
      apply Complex.ext <;> simp [Finset.sum_range_succ, pow_succ, Nat.factorial])
  have r6 := taylor (12 * φ) (6 * t) 1 (kb 6 1 (by norm_num) (by norm_num) (by norm_num))
    0 1 (by
      apply Complex.ext <;> simp [Finset.sum_range_succ])
  rw [show 2 * φ + 1 * t = 2 * (φ + B) by rw [ht]; ring] at r1
  rw [show 4 * φ + 2 * t = 4 * (φ + B) by rw [ht]; ring] at r2
  rw [show 6 * φ + 3 * t = 6 * (φ + B) by rw [ht]; ring] at r3
  rw [show 8 * φ + 4 * t = 8 * (φ + B) by rw [ht]; ring] at r4
  rw [show 10 * φ + 5 * t = 10 * (φ + B) by rw [ht]; ring] at r5
  rw [show 12 * φ + 6 * t = 12 * (φ + B) by rw [ht]; ring] at r6
  simp only [show 4 * φ = 2 * (2 * φ) by ring, show 6 * φ = 3 * (2 * φ) by ring, show 8 * φ = 4 * (2 * φ) by ring,
    show 10 * φ = 5 * (2 * φ) by ring, show 12 * φ = 6 * (2 * φ) by ring, s2, s3, s4, s5, s6, c2, c3, c4, c5,
    c6] at r1 r2 r3 r4 r5 r6 hB
  generalize sin (2 * φ) = s at *
  generalize cos (2 * φ) = c at *
  generalize sin (2 * (φ + B)) = S1 at *
  generalize sin (4 * (φ + B)) = S2 at *
  generalize sin (6 * (φ + B)) = S3 at *
  generalize sin (8 * (φ + B)) = S4 at *
  generalize sin (10 * (φ + B)) = S5 at *
  generalize sin (12 * (φ + B)) = S6 at *
  obtain ⟨A, hA⟩ : ∃ A, A = f1 + f2 * (2 * c) + f3 * (4 * c ^ 2 - 1) + f4 * (8 * c ^ 3 - 4 * c) +
    f5 * (16 * c ^ 4 - 12 * c ^ 2 + 1) + f6 * (32 * c ^ 5 - 32 * c ^ 3 + 6 * c) := ⟨_, rfl⟩
  have hBA : B = s * A := by rw [hB, hA]; ring
  have htA : t = s * (2 * A) := by rw [ht, hBA]; ring
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  -- the cut series are `s` times `left`
  have main : B + (g1 * (s * (1 - (1 * t) ^ 2 / 2 + (1 * t) ^ 4 / 24) + c * (1 * t - (1 * t) ^ 3 / 6 + (1 * t) ^ 5 / 120)) +
      g2 * (s * (2 * c) * (1 - (2 * t) ^ 2 / 2 + (2 * t) ^ 4 / 24) + (2 * c ^ 2 - 1) * (2 * t - (2 * t) ^ 3 / 6)) +
      g3 * (s * (4 * c ^ 2 - 1) * (1 - (3 * t) ^ 2 / 2) + (4 * c ^ 3 - 3 * c) * (3 * t - (3 * t) ^ 3 / 6)) +
      g4 * (s * (8 * c ^ 3 - 4 * c) * (1 - (4 * t) ^ 2 / 2) + (8 * c ^ 4 - 8 * c ^ 2 + 1) * (4 * t)) +
      g5 * (s * (16 * c ^ 4 - 12 * c ^ 2 + 1) * 1 + (16 * c ^ 5 - 20 * c ^ 3 + 5 * c) * (5 * t)) +
      g6 * (s * (32 * c ^ 5 - 32 * c ^ 3 + 6 * c) * 1 + (32 * c ^ 6 - 48 * c ^ 4 + 18 * c ^ 2 - 1) * 0)) =
      s * left f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 g6 c := by
    have e2 : t ^ 2 = (1 - c ^ 2) * (2 * A) ^ 2 := by rw [htA, ← hs2]; ring
    have e4 : t ^ 4 = ((1 - c ^ 2) * (2 * A) ^ 2) ^ 2 := by rw [← e2]; ring
    have e3 : t ^ 3 = s * (2 * A) * ((1 - c ^ 2) * (2 * A) ^ 2) := by rw [← e2, ← htA]; ring
    have e5 : t ^ 5 = s * (2 * A) * ((1 - c ^ 2) * (2 * A) ^ 2) ^ 2 := by rw [← e2, ← htA]; ring
    unfold left
    simp only [← hA]
    simp only [mul_pow _ t, one_mul, e2, e3, e4, e5]
    rw [hBA, htA]
    ring
  have fin : ∀ g x y e : ℝ, |x - y| ≤ e → |g * x - g * y| ≤ |g| * e := by
    intro g x y e h; rw [← mul_sub, abs_mul]; gcongr
  have a1 := fin g1 _ _ _ r1
  have a2 := fin g2 _ _ _ r2
  have a3 := fin g3 _ _ _ r3
  have a4 := fin g4 _ _ _ r4
  have a5 := fin g5 _ _ _ r5
  have a6 := fin g6 _ _ _ r6
  have p : ∀ (k : ℝ) (m : ℕ), 0 ≤ k → |k * t| ^ m ≤ (k * τ) ^ m := fun k m h =>
    pow_le_pow_left₀ (abs_nonneg _) (hk k h) m
  have b1 : |g1| * (|1 * t| ^ 6 / (Nat.factorial 6) * 2) ≤ |g1| * (τ ^ 6 / 360) := by
    gcongr; have := p 1 6 (by norm_num); norm_num [Nat.factorial] at this ⊢; linarith
  have b2 : |g2| * (|2 * t| ^ 5 / (Nat.factorial 5) * 2) ≤ |g2| * ((2 * τ) ^ 5 / 60) := by
    gcongr; have := p 2 5 (by norm_num); norm_num [Nat.factorial, -abs_mul] at this ⊢; linarith
  have b3 : |g3| * (|3 * t| ^ 4 / (Nat.factorial 4) * 2) ≤ |g3| * ((3 * τ) ^ 4 / 12) := by
    gcongr; have := p 3 4 (by norm_num); norm_num [Nat.factorial, -abs_mul] at this ⊢; linarith
  have b4 : |g4| * (|4 * t| ^ 3 / (Nat.factorial 3) * 2) ≤ |g4| * ((4 * τ) ^ 3 / 3) := by
    gcongr; have := p 4 3 (by norm_num); norm_num [Nat.factorial, -abs_mul] at this ⊢; linarith
  have b5 : |g5| * (|5 * t| ^ 2 / (Nat.factorial 2) * 2) ≤ |g5| * (5 * τ) ^ 2 := by
    gcongr; have := p 5 2 (by norm_num); norm_num [Nat.factorial, -abs_mul] at this ⊢; linarith
  have b6 : |g6| * (|6 * t| ^ 1 / (Nat.factorial 1) * 2) ≤ |g6| * (2 * (6 * τ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := hk 6 (by norm_num)
    simp only [Nat.factorial, pow_one]; push_cast; linarith
  have hl : |s * left f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 g6 c| ≤ |left f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 g6 c| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs1
  rw [← main] at hl
  have hl' := abs_le.mp hl
  have a1' := abs_le.mp (a1.trans b1)
  have a2' := abs_le.mp (a2.trans b2)
  have a3' := abs_le.mp (a3.trans b3)
  have a4' := abs_le.mp (a4.trans b4)
  have a5' := abs_le.mp (a5.trans b5)
  have a6' := abs_le.mp (a6.trans b6)
  rw [abs_le]
  constructor <;> linarith [hl'.1, hl'.2, a1'.1, a1'.2, a2'.1, a2'.2, a3'.1, a3'.2, a4'.1, a4'.2, a5'.1, a5'.2, a6'.1, a6'.2]

theorem polyval_4 (x : ℝ) (p : Array ℝ) :
    polyval x p 4 = (((Rs.idx p 4 * x + Rs.idx p 3) * x + Rs.idx p 2) * x + Rs.idx p 1) * x + Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 + 1 + 1 + 1 := ⟨999995, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU, bind, pure]

theorem polyval_5 (x : ℝ) (p : Array ℝ) :
    polyval x p 5 = ((((Rs.idx p 5 * x + Rs.idx p 4) * x + Rs.idx p 3) * x + Rs.idx p 2) * x + Rs.idx p 1) * x +
      Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 + 1 + 1 + 1 + 1 := ⟨999994, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU, bind, pure]

theorem coef_bound (l : List (ℤ × ℕ × ℕ)) (K : ℚ) (hK : 0 < K) (b : ℚ)
    (hb : (l.map fun t => |(t.1 : ℚ)| * (1 / 100) ^ t.2.1).sum ≤ b * K) {n : ℝ} (hn : |n| ≤ 1 / 100) (f : ℝ) (k : ℕ)
    (hf : f = n ^ k * (evalList l n 1 / K)) : |f| ≤ b * |n| ^ k := by
  have h := (evalList_bound l (1 / 100) (by norm_num) (n := n) (c := 1) (by push_cast; exact hn) (by simp)).trans
    (Rat.cast_le.mpr hb)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  push_cast at h
  rw [hf, abs_mul, abs_pow, mul_comm]
  gcongr
  rw [abs_div, abs_of_pos hK', div_le_iff₀ hK']
  exact h

/-! ## The tables -/

set_option maxRecDepth 100000 in
/-- The table from `Geographic` to `Rectifying`. -/
theorem phi_to_mu (n : ℝ) : auxlat_coeffs n .Geographic .Rectifying = some
    #[n ^ 1 * ((-(3 / 2)) + n ^ 2 * ((9 / 16) + n ^ 2 * (-(3 / 32)))),
      n ^ 2 * ((15 / 16) + n ^ 2 * ((-(15 / 32)) + n ^ 2 * (135 / 2048))),
      n ^ 3 * ((-(35 / 48)) + n ^ 2 * (105 / 256)),
      n ^ 4 * ((315 / 512) + n ^ 2 * (-(189 / 512))),
      n ^ 5 * (-(693 / 1280)),
      n ^ 6 * (1001 / 2048)] := by
  have sl : ∀ (o j : ℕ) (v : ℝ), o + j < 150 → Rs.idx (COEFFS (α := ℝ)) ((o + j : ℕ) : ℤ) = v →
      Rs.idx (Rs.slice (COEFFS (α := ℝ)) o (Int.ofNat (COEFFS (α := ℝ)).size)) j = v := by
    intro o j v h hv; rw [slice_idx _ _ _ (by rw [show (COEFFS (α := ℝ)).size = 150 from rfl]; exact h), hv]
  have c54 := (sl 54 0 (-3.0 / 2.0) (by norm_num) rfl).trans (show _ = (-3 / 2 : ℝ) by norm_num)
  have c55 := (sl 54 1 (9.0 / 16.0) (by norm_num) rfl).trans (show _ = (9 / 16 : ℝ) by norm_num)
  have c56 := (sl 54 2 (-3.0 / 32.0) (by norm_num) rfl).trans (show _ = (-3 / 32 : ℝ) by norm_num)
  have c57 := (sl 57 0 (15.0 / 16.0) (by norm_num) rfl).trans (show _ = (15 / 16 : ℝ) by norm_num)
  have c58 := (sl 57 1 (-15.0 / 32.0) (by norm_num) rfl).trans (show _ = (-15 / 32 : ℝ) by norm_num)
  have c59 := (sl 57 2 (135.0 / 2048.0) (by norm_num) rfl).trans (show _ = (135 / 2048 : ℝ) by norm_num)
  have c60 := (sl 60 0 (-35.0 / 48.0) (by norm_num) rfl).trans (show _ = (-35 / 48 : ℝ) by norm_num)
  have c61 := (sl 60 1 (105.0 / 256.0) (by norm_num) rfl).trans (show _ = (105 / 256 : ℝ) by norm_num)
  have c62 := (sl 62 0 (315.0 / 512.0) (by norm_num) rfl).trans (show _ = (315 / 512 : ℝ) by norm_num)
  have c63 := (sl 62 1 (-189.0 / 512.0) (by norm_num) rfl).trans (show _ = (-189 / 512 : ℝ) by norm_num)
  have c64 := (sl 64 0 (-693.0 / 1280.0) (by norm_num) rfl).trans (show _ = (-693 / 1280 : ℝ) by norm_num)
  have c65 := (sl 65 0 (1001.0 / 2048.0) (by norm_num) rfl).trans (show _ = (1001 / 2048 : ℝ) by norm_num)
  simp only [Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at c54 c55 c56 c57 c58 c59 c60 c61 c62 c63 c64 c65
  have hk : AUX_NUMBER (α := ℝ) * AuxLat.index (α := ℝ) .Rectifying + AuxLat.index (α := ℝ) .Geographic = 18 := rfl
  have h1 : Rs.idx (PTRS (α := ℝ)) 18 = 54 := rfl
  have h2 : Rs.idx (PTRS (α := ℝ)) (18 + 1) = 66 := rfl
  have hr : (Rs.rangeI 0 (Int.ofNat (Array.replicate (Int.toNat (ORDER (α := ℝ))) (0.0 : ℝ)).size)).toList =
      [0, 1, 2, 3, 4, 5] := by
    rw [Array.size_replicate, show Int.toNat (ORDER (α := ℝ)) = 6 from rfl]
    simp [Rs.rangeI, List.range_succ]
  have ho : ORDER (α := ℝ) = 6 := rfl
  unfold auxlat_coeffs
  simp only [Id.run, bind, pure, hk, h1, h2, ← Array.forIn_toList, hr, List.forIn_cons, List.forIn_nil]
  simp only [ho, show ¬ (54 : ℤ) = 66 by norm_num, ite_false, AuxLat.toIdx]
  norm_num
  simp only [Except.toOption, Option.getD_some, polyval_0, polyval_1, polyval_2, c54, c55, c56, c57, c58, c59, c60,
    c61, c62, c63, c64, c65]
  have h6 : ∀ a b c d e f : ℝ, Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx (Array.replicate 6 (0 : ℝ))
      0 a) 1 b) 2 c) 3 d) 4 e) 5 f = #[a, b, c, d, e, f] := by
    intros; rfl
  rw [h6]
  simp only [Option.some.injEq, Array.mk.injEq, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

set_option maxRecDepth 100000 in
/-- The table from `Rectifying` to `Geographic`. -/
theorem mu_to_phi (n : ℝ) : auxlat_coeffs n .Rectifying .Geographic = some
    #[n ^ 1 * ((3 / 2) + n ^ 2 * ((-(27 / 32)) + n ^ 2 * (269 / 512))),
      n ^ 2 * ((21 / 16) + n ^ 2 * ((-(55 / 32)) + n ^ 2 * (6759 / 4096))),
      n ^ 3 * ((151 / 96) + n ^ 2 * (-(417 / 128))),
      n ^ 4 * ((1097 / 512) + n ^ 2 * (-(15543 / 2560))),
      n ^ 5 * (8011 / 2560),
      n ^ 6 * (293393 / 61440)] := by
  have sl : ∀ (o j : ℕ) (v : ℝ), o + j < 150 → Rs.idx (COEFFS (α := ℝ)) ((o + j : ℕ) : ℤ) = v →
      Rs.idx (Rs.slice (COEFFS (α := ℝ)) o (Int.ofNat (COEFFS (α := ℝ)).size)) j = v := by
    intro o j v h hv; rw [slice_idx _ _ _ (by rw [show (COEFFS (α := ℝ)).size = 150 from rfl]; exact h), hv]
  have c0 := (sl 0 0 (3.0 / 2.0) (by norm_num) rfl).trans (show _ = (3 / 2 : ℝ) by norm_num)
  have c1 := (sl 0 1 (-27.0 / 32.0) (by norm_num) rfl).trans (show _ = (-27 / 32 : ℝ) by norm_num)
  have c2 := (sl 0 2 (269.0 / 512.0) (by norm_num) rfl).trans (show _ = (269 / 512 : ℝ) by norm_num)
  have c3 := (sl 3 0 (21.0 / 16.0) (by norm_num) rfl).trans (show _ = (21 / 16 : ℝ) by norm_num)
  have c4 := (sl 3 1 (-55.0 / 32.0) (by norm_num) rfl).trans (show _ = (-55 / 32 : ℝ) by norm_num)
  have c5 := (sl 3 2 (6759.0 / 4096.0) (by norm_num) rfl).trans (show _ = (6759 / 4096 : ℝ) by norm_num)
  have c6 := (sl 6 0 (151.0 / 96.0) (by norm_num) rfl).trans (show _ = (151 / 96 : ℝ) by norm_num)
  have c7 := (sl 6 1 (-417.0 / 128.0) (by norm_num) rfl).trans (show _ = (-417 / 128 : ℝ) by norm_num)
  have c8 := (sl 8 0 (1097.0 / 512.0) (by norm_num) rfl).trans (show _ = (1097 / 512 : ℝ) by norm_num)
  have c9 := (sl 8 1 (-15543.0 / 2560.0) (by norm_num) rfl).trans (show _ = (-15543 / 2560 : ℝ) by norm_num)
  have c10 := (sl 10 0 (8011.0 / 2560.0) (by norm_num) rfl).trans (show _ = (8011 / 2560 : ℝ) by norm_num)
  have c11 := (sl 11 0 (293393.0 / 61440.0) (by norm_num) rfl).trans (show _ = (293393 / 61440 : ℝ) by norm_num)
  simp only [Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  have hk : AUX_NUMBER (α := ℝ) * AuxLat.index (α := ℝ) .Geographic + AuxLat.index (α := ℝ) .Rectifying = 3 := rfl
  have h1 : Rs.idx (PTRS (α := ℝ)) 3 = 0 := rfl
  have h2 : Rs.idx (PTRS (α := ℝ)) (3 + 1) = 12 := rfl
  have hr : (Rs.rangeI 0 (Int.ofNat (Array.replicate (Int.toNat (ORDER (α := ℝ))) (0.0 : ℝ)).size)).toList =
      [0, 1, 2, 3, 4, 5] := by
    rw [Array.size_replicate, show Int.toNat (ORDER (α := ℝ)) = 6 from rfl]
    simp [Rs.rangeI, List.range_succ]
  have ho : ORDER (α := ℝ) = 6 := rfl
  unfold auxlat_coeffs
  simp only [Id.run, bind, pure, hk, h1, h2, ← Array.forIn_toList, hr, List.forIn_cons, List.forIn_nil]
  simp only [ho, show ¬ (0 : ℤ) = 12 by norm_num, ite_false, AuxLat.toIdx]
  norm_num
  simp only [Except.toOption, Option.getD_some, polyval_0, polyval_1, polyval_2, c0, c1, c2, c3, c4, c5, c6, c7, c8,
    c9, c10, c11]
  have h6 : ∀ a b c d e f : ℝ, Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx (Rs.setIdx (Array.replicate 6 (0 : ℝ))
      0 a) 1 b) 2 c) 3 d) 4 e) 5 f = #[a, b, c, d, e, f] := by
    intros; rfl
  rw [h6]
  simp only [Option.some.injEq, Array.mk.injEq, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end ProjModel.Gen.projmath

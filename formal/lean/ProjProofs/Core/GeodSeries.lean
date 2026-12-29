import ProjProofs.Core.Geodesic

/-! # `geodesic`: Horner and the coefficients of the series -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.geodesic

open LotC

theorem geod_sq' (x : ℝ) : sq x = x ^ 2 := by simp [sq]; ring

/-- `p₀ xⁿ + p₁ xⁿ⁻¹ + .. + pₙ`. -/
noncomputable def hornerSum (p : Array ℝ) (x : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), Rs.idx p i * x ^ (n - i)

theorem hornerSum_zero (p : Array ℝ) (x : ℝ) : hornerSum p x 0 = Rs.idx p 0 := by simp [hornerSum]

theorem hornerSum_succ (p : Array ℝ) (x : ℝ) (n : ℕ) : hornerSum p x (n + 1) = hornerSum p x n * x + Rs.idx p (n + 1 : ℕ) := by
  unfold hornerSum
  rw [Finset.sum_range_succ, Finset.sum_mul, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ, mul_assoc]

/-- `polyvalx` is the polynomial with the first `n + 1` entries as coefficients, highest degree first: the loop
ends before its fuel for any degree under it. -/
theorem polyvalx_eq (n : ℕ) (hn : n + 1 < Rs.loopFuel) (p : Array ℝ) (x : ℝ) : polyvalx (n : ℤ) p x = hornerSum p x n := by
  unfold polyvalx
  have h0 : ¬ (n : ℤ) < 0 := by omega
  simp only [h0, if_false, id_run, id_pure, id_bind]
  refine while_inv Rs.loopFuel _ _ (fun s => ∃ k : ℕ, k ≤ n ∧ s = (((k : ℤ) + 1), hornerSum p x k, (n : ℤ) - k))
    (fun s => s.2.1 = hornerSum p x n) (fun s => (s.2.2 + 1).toNat) ⟨0, by omega, by simp [hornerSum_zero]⟩ (by show ((n : ℤ) + 1).toNat < Rs.loopFuel; omega) ?_
  rintro _ s ⟨k, hk, rfl⟩
  dsimp only
  by_cases h : (n : ℤ) - k - 1 < 0
  · refine Or.inl ⟨_, if_pos h, ?_⟩
    have : k = n := by omega
    simp [this]
  · refine Or.inr ⟨_, if_neg h, ⟨k + 1, by omega, ?_⟩, by dsimp only; omega⟩
    have e : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    refine Prod.ext (by push_cast; ring) (Prod.ext ?_ (by push_cast; ring))
    dsimp only
    rw [hornerSum_succ, ← e]

/-- A negative degree gives zero, and no entry of the array is read. -/
theorem polyvalx_neg (n : ℤ) (hn : n < 0) (p : Array ℝ) (x : ℝ) : polyvalx n p x = 0 := by
  unfold polyvalx
  simp only [hn, if_true, id_run, id_pure, id_bind, zero_lit]
  refine while_inv Rs.loopFuel _ _ (fun s => s = ((0 : ℤ), (0 : ℝ), n))
    (fun s => s.2.1 = 0) (fun _ => 0) rfl (by simp [Rs.loopFuel]) ?_
  rintro _ s rfl
  exact Or.inl ⟨_, if_pos (by dsimp only; omega), rfl⟩

theorem polyvalx0 (p : Array ℝ) (x : ℝ) : polyvalx 0 p x = Rs.idx p 0 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, polyvalx_eq 0 (by simp [Rs.loopFuel]), hornerSum_zero]; rfl

theorem polyvalx1 (p : Array ℝ) (x : ℝ) : polyvalx 1 p x = Rs.idx p 0 * x + Rs.idx p 1 := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, polyvalx_eq 1 (by simp [Rs.loopFuel]), hornerSum_succ, hornerSum_zero]

theorem polyvalx2 (p : Array ℝ) (x : ℝ) : polyvalx 2 p x = (Rs.idx p 0 * x + Rs.idx p 1) * x + Rs.idx p 2 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, polyvalx_eq 2 (by simp [Rs.loopFuel]), hornerSum_succ, hornerSum_succ,
    hornerSum_zero]; rfl

theorem polyvalx3 (p : Array ℝ) (x : ℝ) : polyvalx 3 p x = ((Rs.idx p 0 * x + Rs.idx p 1) * x + Rs.idx p 2) * x + Rs.idx p 3 := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, polyvalx_eq 3 (by simp [Rs.loopFuel]), hornerSum_succ, hornerSum_succ,
    hornerSum_succ, hornerSum_zero]; rfl

/-- `A1 - 1` of Karney's eq. 17, truncated after `eps⁶`. -/
theorem a1m1f_eq (e : ℝ) : a1m1f e = ((e ^ 6 + 4 * e ^ 4 + 64 * e ^ 2) / 256 + e) / (1 - e) := by
  have m : Int.tdiv (N_SERIES (α := ℝ)) 2 = 3 := by simp [N_SERIES]
  have r : (-(2 ^ 31) : ℤ) ≤ 3 ∧ (3 : ℤ) ≤ 2 ^ 31 - 1 := by norm_num
  have i (a b c d f : ℝ) : Rs.idx #[a, b, c, d, f] 4 = f := rfl
  simp only [a1m1f, m, r, and_self, if_true, Except.toOption, Option.getD_some, polyvalx3, show (3 : ℤ) + 1 = 4 from rfl, i, idx0,
    idx1, idx2, idx3, geod_sq', num_add, num_sub, num_div]
  norm_num
  ring

/-- `A2 - 1` of Karney's eq. 42, truncated after `eps⁶`. -/
theorem a2m1f_eq (e : ℝ) : a2m1f e = ((-11 * e ^ 6 - 28 * e ^ 4 - 192 * e ^ 2) / 256 - e) / (1 + e) := by
  have m : Int.tdiv (N_SERIES (α := ℝ)) 2 = 3 := by simp [N_SERIES]
  have r : (-(2 ^ 31) : ℤ) ≤ 3 ∧ (3 : ℤ) ≤ 2 ^ 31 - 1 := by norm_num
  have i (a b c d f : ℝ) : Rs.idx #[a, b, c, d, f] 4 = f := rfl
  simp only [a2m1f, m, r, and_self, if_true, Except.toOption, Option.getD_some, polyvalx3, show (3 : ℤ) + 1 = 4 from rfl, i, idx0,
    idx1, idx2, idx3, geod_sq', num_add, num_sub, num_div]
  norm_num
  ring

/-- `fourier` writes `c[l] = eps^l P_l(eps²) / d_l` in entries 1 to 6 and leaves entry 0: the degrees are 2, 2, 1,
1, 0, 0 and the 18 numbers of the table are each read once, in order. -/
theorem fourier_eq (e k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 k16 k17 c0 c1 c2 c3 c4 c5 c6 : ℝ) :
    fourier e #[k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17] #[c0, c1, c2, c3, c4, c5, c6] =
      #[c0, e ^ 1 * ((k0 * e ^ 2 + k1) * e ^ 2 + k2) / k3, e ^ 2 * ((k4 * e ^ 2 + k5) * e ^ 2 + k6) / k7, e ^ 3 * (k8 * e ^ 2 + k9) / k10, e ^ 4 * (k11 * e ^ 2 + k12) / k13, e ^ 5 * k14 / k15, e ^ 6 * k16 / k17] := by
  have r : Rs.rangeI 1 (N_SERIES (α := ℝ) + 1) = #[1, 2, 3, 4, 5, 6] := by
    apply Array.ext'; simp [N_SERIES, Rs.rangeI, List.range_succ]
  have n : (N_SERIES (α := ℝ)) = 6 := rfl
  unfold fourier
  rw [r]
  simp [n, Rs.slice, Rs.idx, Rs.setIdx, polyvalx0, polyvalx1, polyvalx2, geod_sq', id_bind, Except.toOption]
  repeat' apply And.intro
  all_goals ring

/-- The coefficients `c1f` writes, as polynomials in `eps`, through order 6. -/
theorem c1f_eq (e c0 c1 c2 c3 c4 c5 c6 : ℝ) : c1f e #[c0, c1, c2, c3, c4, c5, c6] =
    #[c0, ((-1) * e ^ 5 + (6) * e ^ 3 + (-16) * e ^ 1) / 32,
      ((-9) * e ^ 6 + (64) * e ^ 4 + (-128) * e ^ 2) / 2048,
      ((9) * e ^ 5 + (-16) * e ^ 3) / 768,
      ((3) * e ^ 6 + (-5) * e ^ 4) / 512,
      ((-7) * e ^ 5) / 1280,
      ((-7) * e ^ 6) / 2048] := by
  simp only [c1f, id_run, id_pure, fourier_eq]
  norm_num
  repeat' apply And.intro
  all_goals ring

/-- The coefficients `c2f` writes, as polynomials in `eps`, through order 6. -/
theorem c2f_eq (e c0 c1 c2 c3 c4 c5 c6 : ℝ) : c2f e #[c0, c1, c2, c3, c4, c5, c6] =
    #[c0, ((1) * e ^ 5 + (2) * e ^ 3 + (16) * e ^ 1) / 32,
      ((35) * e ^ 6 + (64) * e ^ 4 + (384) * e ^ 2) / 2048,
      ((15) * e ^ 5 + (80) * e ^ 3) / 768,
      ((7) * e ^ 6 + (35) * e ^ 4) / 512,
      ((63) * e ^ 5) / 1280,
      ((77) * e ^ 6) / 2048] := by
  simp only [c2f, id_run, id_pure, fourier_eq]
  norm_num
  repeat' apply And.intro
  all_goals ring

/-- The coefficients `c1pf` writes, as polynomials in `eps`, through order 6. -/
theorem c1pf_eq (e c0 c1 c2 c3 c4 c5 c6 : ℝ) : c1pf e #[c0, c1, c2, c3, c4, c5, c6] =
    #[c0, ((205) * e ^ 5 + (-432) * e ^ 3 + (768) * e ^ 1) / 1536,
      ((4005) * e ^ 6 + (-4736) * e ^ 4 + (3840) * e ^ 2) / 12288,
      ((-225) * e ^ 5 + (116) * e ^ 3) / 384,
      ((-7173) * e ^ 6 + (2695) * e ^ 4) / 7680,
      ((3467) * e ^ 5) / 7680,
      ((38081) * e ^ 6) / 61440] := by
  simp only [c1pf, id_run, id_pure, fourier_eq]
  norm_num
  repeat' apply And.intro
  all_goals ring

/-- The six numbers of `a3x`, polynomials in the third flattening `n`. -/
noncomputable def a3Table (n : ℝ) : Array ℝ :=
  #[-3 / 128, (-2 * n - 3) / 64, ((-n - 3) * n - 1) / 16, ((3 * n - 1) * n - 2) / 8, (n - 1) / 2, 1]

theorem a3_coefficients_eq (g : Geodesic ℝ) (x0 x1 x2 x3 x4 x5 : ℝ) (h : g.a3x = #[x0, x1, x2, x3, x4, x5]) :
    g.a3_coefficients = { g with a3x := a3Table g.n } := by
  have r : ((Rs.rangeI 0 (N_SERIES (α := ℝ))).reverse.mapIdx fun k x => ((k : ℤ), x)) =
      #[(0, 5), (1, 4), (2, 3), (3, 2), (4, 1), (5, 0)] := by
    have : Rs.rangeI 0 (N_SERIES (α := ℝ)) = #[0, 1, 2, 3, 4, 5] := by
      apply Array.ext'; simp [N_SERIES, Rs.rangeI, List.range_succ]
    rw [this]; apply Array.ext'; simp [List.mapIdx_cons]
  have n : (N_SERIES (α := ℝ)) = 6 := rfl
  unfold Geodesic.a3_coefficients
  rw [r]
  simp [a3Table, h, n, Rs.slice, Rs.idx, Rs.setIdx, polyvalx0, polyvalx1, polyvalx2, id_bind, Except.toOption]
  repeat' apply And.intro
  all_goals norm_num
  all_goals ring

theorem polyvalx4 (p : Array ℝ) (x : ℝ) : polyvalx 4 p x =
    (((Rs.idx p 0 * x + Rs.idx p 1) * x + Rs.idx p 2) * x + Rs.idx p 3) * x + Rs.idx p 4 := by
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, polyvalx_eq 4 (by simp [Rs.loopFuel])]
  simp only [hornerSum_succ, hornerSum_zero]; rfl

theorem polyvalx5 (p : Array ℝ) (x : ℝ) : polyvalx 5 p x =
    ((((Rs.idx p 0 * x + Rs.idx p 1) * x + Rs.idx p 2) * x + Rs.idx p 3) * x + Rs.idx p 4) * x + Rs.idx p 5 := by
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, polyvalx_eq 5 (by simp [Rs.loopFuel])]
  simp only [hornerSum_succ, hornerSum_zero]; rfl

/-- The 15 numbers of `c3x`, polynomials in the third flattening `n`. -/
noncomputable def c3Table (n : ℝ) : Array ℝ :=
  #[(3) / 128,
    ((2) * n + (5)) / 128,
    (((-1) * n + (3)) * n + (3)) / 64,
    (((-1) * n + (0)) * n + (1)) / 8,
    ((-1) * n + (1)) / 4,
    (5) / 256,
    ((1) * n + (3)) / 128,
    (((-3) * n + (-2)) * n + (3)) / 64,
    (((1) * n + (-3)) * n + (2)) / 32,
    (7) / 512,
    ((-10) * n + (9)) / 384,
    (((5) * n + (-9)) * n + (5)) / 192,
    (7) / 512,
    ((-14) * n + (7)) / 512,
    (21) / 2560]

set_option maxHeartbeats 1000000 in
theorem c3_coefficients_eq (g : Geodesic ℝ) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : ℝ) (h : g.c3x = #[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14]) :
    g.c3_coefficients = { g with c3x := c3Table g.n } := by
  have n : (N_SERIES (α := ℝ)) = 6 := rfl
  have r0 : (Rs.rangeI 0 6).toList = [0, 1, 2, 3, 4, 5] := by
    simp [Rs.rangeI, List.range_succ]
  have r1 : (Rs.rangeI 1 6).toList = [1, 2, 3, 4, 5] := by
    simp [Rs.rangeI, List.range_succ]
  have r2 : (Rs.rangeI 2 6).toList = [2, 3, 4, 5] := by
    simp [Rs.rangeI, List.range_succ]
  have r3 : (Rs.rangeI 3 6).toList = [3, 4, 5] := by
    simp [Rs.rangeI, List.range_succ]
  have r4 : (Rs.rangeI 4 6).toList = [4, 5] := by
    simp [Rs.rangeI, List.range_succ]
  have r5 : (Rs.rangeI 5 6).toList = [5] := by
    simp [Rs.rangeI, List.range_succ]
  have r6 : (Rs.rangeI 6 6).toList = [] := by
    simp [Rs.rangeI, List.range_succ]

  unfold Geodesic.c3_coefficients
  simp only [n, ← Array.forIn_toList, Array.toList_reverse, r0, r1, r2, r3, r4, r5, r6, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.forIn_cons, List.forIn_nil]
  simp [c3Table, h, Rs.slice, Rs.idx, Rs.setIdx, polyvalx0, polyvalx1, polyvalx2, polyvalx3, polyvalx4, polyvalx5, id_bind,
    Except.toOption]
  repeat' apply And.intro
  all_goals norm_num
  all_goals ring

/-- The 21 numbers of `c4x`, polynomials in the third flattening `n`. -/
noncomputable def c4Table (n : ℝ) : Array ℝ :=
  #[(97) / 15015,
    ((1088) * n + (156)) / 45045,
    (((-224) * n + (-4784)) * n + (1573)) / 45045,
    ((((-10656) * n + (14144)) * n + (-4576)) * n + (-858)) / 45045,
    (((((64) * n + (624)) * n + (-4576)) * n + (6864)) * n + (-3003)) / 15015,
    ((((((100) * n + (208)) * n + (572)) * n + (3432)) * n + (-12012)) * n + (30030)) / 45045,
    (1) / 9009,
    ((-2944) * n + (468)) / 135135,
    (((5792) * n + (1040)) * n + (-1287)) / 135135,
    ((((5952) * n + (-11648)) * n + (9152)) * n + (-2574)) / 135135,
    (((((-64) * n + (-624)) * n + (4576)) * n + (-6864)) * n + (3003)) / 135135,
    (8) / 10725,
    ((1856) * n + (-936)) / 225225,
    (((-8448) * n + (4992)) * n + (-1144)) / 225225,
    ((((-1440) * n + (4160)) * n + (-4576)) * n + (1716)) / 225225,
    (-136) / 63063,
    ((1024) * n + (-208)) / 105105,
    (((3584) * n + (-3328)) * n + (1144)) / 315315,
    (-128) / 135135,
    ((-2560) * n + (832)) / 405405,
    (128) / 99099]

set_option maxHeartbeats 1000000 in
theorem c4_coefficients_eq (g : Geodesic ℝ) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 : ℝ) (h : g.c4x = #[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20]) :
    g.c4_coefficients = { g with c4x := c4Table g.n } := by
  have n : (N_SERIES (α := ℝ)) = 6 := rfl
  have r0 : (Rs.rangeI 0 6).toList = [0, 1, 2, 3, 4, 5] := by
    simp [Rs.rangeI, List.range_succ]
  have r1 : (Rs.rangeI 1 6).toList = [1, 2, 3, 4, 5] := by
    simp [Rs.rangeI, List.range_succ]
  have r2 : (Rs.rangeI 2 6).toList = [2, 3, 4, 5] := by
    simp [Rs.rangeI, List.range_succ]
  have r3 : (Rs.rangeI 3 6).toList = [3, 4, 5] := by
    simp [Rs.rangeI, List.range_succ]
  have r4 : (Rs.rangeI 4 6).toList = [4, 5] := by
    simp [Rs.rangeI, List.range_succ]
  have r5 : (Rs.rangeI 5 6).toList = [5] := by
    simp [Rs.rangeI, List.range_succ]
  have r6 : (Rs.rangeI 6 6).toList = [] := by
    simp [Rs.rangeI, List.range_succ]

  unfold Geodesic.c4_coefficients
  simp only [n, ← Array.forIn_toList, Array.toList_reverse, r0, r1, r2, r3, r4, r5, r6, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.forIn_cons, List.forIn_nil]
  simp [c4Table, h, Rs.slice, Rs.idx, Rs.setIdx, polyvalx0, polyvalx1, polyvalx2, polyvalx3, polyvalx4, polyvalx5, id_bind,
    Except.toOption]
  repeat' apply And.intro
  all_goals norm_num
  all_goals ring

/-- `(atanh √e²)/√e²` for an oblate ellipsoid, `(atan √-e²)/√-e²` for a prolate one, 1 for the sphere. -/
noncomputable def authalicFactor (e2 : ℝ) : ℝ :=
  if e2 = 0 then 1 else (if 0 < e2 then Num.atanh (√e2) else Real.arctan (√(-e2))) / √|e2|

/-- Everything `Geodesic::new` puts in the structure: the constants of the ellipsoid and the three tables. -/
theorem geodesic_new_fields (a f : ℝ) :
    let g := Geodesic.new a f
    g.a = a ∧ g.f = f ∧ g.f1 = 1 - f ∧ g.e2 = f * (2 - f) ∧ g.ep2 = f * (2 - f) / (1 - f) ^ 2 ∧ g.n = f / (2 - f) ∧
      g.b = a * (1 - f) ∧ g.c2 = (a ^ 2 + (a * (1 - f)) ^ 2 * authalicFactor (f * (2 - f))) / 2 ∧
      g.a3x = a3Table (f / (2 - f)) ∧ g.c3x = c3Table (f / (2 - f)) ∧ g.c4x = c4Table (f / (2 - f)) := by
  have r6 : Array.replicate (Int.toNat (N_SERIES (α := ℝ))) (0.0 : ℝ) = #[0, 0, 0, 0, 0, 0] := by rw [zero_lit]; rfl
  have r15 : Array.replicate (Int.toNat (NC3X (α := ℝ))) (0.0 : ℝ) = #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    rw [zero_lit]; rfl
  have r21 : Array.replicate (Int.toNat (NC4X (α := ℝ))) (0.0 : ℝ) =
      #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by rw [zero_lit]; rfl
  intro g
  have e : g = Geodesic.new a f := rfl
  unfold Geodesic.new at e
  simp only [id_run, id_pure, id_bind, r6, r15, r21] at e
  rw [a3_coefficients_eq _ 0 0 0 0 0 0 rfl, c3_coefficients_eq _ 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 rfl,
    c4_coefficients_eq _ 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 rfl] at e
  have l1 : (1.0 : ℝ) = 1 := by norm_num
  have l2 : (2.0 : ℝ) = 2 := by norm_num
  rw [e]
  simp only [authalicFactor, geod_sq', l1, l2, zero_lit, num_mul, num_sub, num_div, num_add, num_neg, num_eq, num_gt, num_sqrt,
    num_abs, num_atan, and_self, true_and, and_true]

/-- On the sphere the authalic radius is `a`, the whole area `4πa²`, and `b = a`. -/
theorem geodesic_new_sphere (a : ℝ) :
    (Geodesic.new a 0).ellipsoid_area = 4 * Real.pi * a ^ 2 ∧ (Geodesic.new a 0).c2 = a ^ 2 ∧
      (Geodesic.new a 0).b = a ∧ (Geodesic.new a 0).n = 0 ∧ (Geodesic.new a 0).ep2 = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := geodesic_new_fields a 0
  have hc : (Geodesic.new a 0).c2 = a ^ 2 := by rw [h8]; simp [authalicFactor]
  have l4 : (4.0 : ℝ) = 4 := by norm_num
  refine ⟨?_, hc, by rw [h7]; ring, by rw [h6]; simp, by rw [h5]; simp⟩
  simp only [Geodesic.ellipsoid_area, num_mul, num_pi, l4, hc]

/-- `a3f` is the degree 5 polynomial in `eps` with the six numbers of `a3x`, highest first. -/
theorem a3f_eq (g : Geodesic ℝ) (eps : ℝ) : g.a3f eps = hornerSum g.a3x eps 5 := by
  have e : (N_SERIES (α := ℝ)) = 6 := rfl
  have r : (-(2 ^ 31) : ℤ) ≤ 6 ∧ (6 : ℤ) ≤ 2 ^ 31 - 1 := by norm_num
  simp only [Geodesic.a3f, e, r, and_self, if_true, Except.toOption, Option.getD_some]
  exact polyvalx_eq 5 (by simp [Rs.loopFuel]) _ _

/-- `a3f` of a new ellipsoid: `A3(eps)` through `eps⁵`, `1` at `eps = 0`. -/
theorem a3f_new (a f eps : ℝ) : (Geodesic.new a f).a3f eps =
    ((((-3 / 128) * eps + (-2 * (f / (2 - f)) - 3) / 64) * eps + ((-(f / (2 - f)) - 3) * (f / (2 - f)) - 1) / 16) * eps +
      ((3 * (f / (2 - f)) - 1) * (f / (2 - f)) - 2) / 8) * eps ^ 2 + (f / (2 - f) - 1) / 2 * eps + 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := geodesic_new_fields a f
  rw [a3f_eq, h]
  have i4 (a b c d e f : ℝ) : Rs.idx #[a, b, c, d, e, f] 4 = e := rfl
  have i5 (a b c d e g : ℝ) : Rs.idx #[a, b, c, d, e, g] 5 = g := rfl
  simp only [hornerSum_succ, hornerSum_zero, a3Table, Nat.cast_ofNat, Nat.cast_one, Nat.cast_add, Nat.reduceAdd, zero_add,
    idx0, idx1, idx2, idx3, i4, i5]
  ring

end ProjModel.Gen.geodesic

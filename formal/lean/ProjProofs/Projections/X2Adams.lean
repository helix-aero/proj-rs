import ProjProofs.Core.Projmath
import ProjProofs.LemmasA
import ProjModel.Gen.projections.guyou.s01
import ProjModel.Gen.projections.adams.s01
import ProjModel.Gen.projections.peirce.s01

/-! # `guyou`, `adams_hemi`, `adams_ws1`, `adams_ws2`, `peirce_q`: conformal maps of the sphere on a square -/

namespace ProjModel.X2Adams

open Real LemmasB Filter Topology

/-! ## The elliptic integral of the three files -/

def addL : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addL p q
def mulL : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: p, q => addL (q.map (a * ·)) (0 :: mulL p q)
def shiftL (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | a :: p => addL [a] (mulL [c, 1] (shiftL c p))
def boundL (r : ℚ) : List ℚ → ℚ
  | [] => 0
  | a :: p => |a| + r * boundL r p
noncomputable def ev (z : ℝ) : List ℚ → ℝ
  | [] => 0
  | a :: p => a + z * ev z p

theorem x2_addL (z : ℝ) : ∀ p q : List ℚ, ev z (addL p q) = ev z p + ev z q
  | [], q => by simp [addL, ev]
  | a :: p, [] => by simp [addL, ev]
  | a :: p, b :: q => by simp only [addL, ev, x2_addL z p q]; push_cast; ring

theorem x2_scaleL (z : ℝ) (a : ℚ) : ∀ q : List ℚ, ev z (q.map (a * ·)) = a * ev z q
  | [] => by simp [ev]
  | b :: q => by simp only [List.map_cons, ev, x2_scaleL z a q]; push_cast; ring

theorem x2_mulL (z : ℝ) : ∀ p q : List ℚ, ev z (mulL p q) = ev z p * ev z q
  | [], q => by simp [mulL, ev]
  | a :: p, q => by simp only [mulL, x2_addL, x2_scaleL, ev, x2_mulL z p q]; push_cast; ring

theorem x2_shiftL (z : ℝ) (c : ℚ) : ∀ p : List ℚ, ev z (shiftL c p) = ev (c + z) p
  | [] => by simp [shiftL, ev]
  | a :: p => by simp only [shiftL, x2_addL, x2_mulL, ev, x2_shiftL z c p]; push_cast; ring

theorem x2_boundL {z : ℝ} {r : ℚ} (h : |z| ≤ r) : ∀ p : List ℚ, |ev z p| ≤ boundL r p
  | [] => by simp [boundL, ev]
  | a :: p => by
    have i := x2_boundL h p
    simp only [boundL, ev]
    push_cast
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    gcongr
    exact (abs_nonneg _).trans h

/-- The integrand of the source, `Σ (2i+1) hᵢ zⁱ`, `z = (φ M_2_PI)²`. -/
def slopeL : List ℚ := [250000017930790546271/250000000000000000000, 3 * (102803513444178783141/500000000000000000000),
  5 * (322522324987373273/25000000000000000000), 7 * (-442287624670947049/15625000000000000000),
  9 * (-1072664402566321/122070312500000000), 11 * (-37255464591322983/1953125000000000000),
  13 * (12224366166564619/488281250000000000), 15 * (-171738200727299/24414062500000000)]
/-- `(2 / M_2_PI)²`. -/
def stepL : ℚ := (2 / 0.63661977236758134308) ^ 2
/-- `(3 + cos 2φ) / 4` cut at the power 18. -/
def radL : List ℚ := [1, -stepL / 2 / 4, stepL ^ 2 / 24 / 4, -stepL ^ 3 / 720 / 4, stepL ^ 4 / 40320 / 4,
  -stepL ^ 5 / 3628800 / 4, stepL ^ 6 / 479001600 / 4, -stepL ^ 7 / 87178291200 / 4, stepL ^ 8 / 20922789888000 / 4,
  -stepL ^ 9 / 6402373705728000 / 4]
def lawL : List ℚ := addL [-1] (mulL (mulL slopeL slopeL) radL)

/-- The defect `lawL`, its coefficients cut at twelve decimals. -/
def shortL : List ℚ := [143446, -58477295, 2210239694, -27322646040, 156259617354, -476511148693, 814675653174, -763892614865,
  348287806481, -83418447244, 133659206609, -265208882124, 368530398624, -393471313726, 291021002619, -140894751010, 43854272674,
  -8785293333, 1173777054, -109022571, 7333238, -370348, 14360, -386].map (· / 1000000000000)

theorem x2_law_check : ∀ j ∈ List.range 16,
    boundL (1 / 32) (shiftL (1 / 32 * (2 * j + 1)) shortL) ≤ 72 / 10000000 := by decide +kernel

theorem x2_end_check : boundL (1 / 1000000) (shiftL 1 shortL) ≤ 72 / 10000000 := by decide +kernel

theorem x2_cut_check : boundL (1000001 / 1000000) (addL lawL (shortL.map (-1 * ·))) ≤ 1 / 10000000 := by decide +kernel

theorem x2_slope_check : boundL (1000002 / 2000000) (shiftL (1 / 2) (addL [-6 / 5] slopeL)) ≤ 1 := by decide +kernel

theorem x2_law_short {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1000001 / 1000000) : |ev z shortL| ≤ 72 / 10000000 := by
  obtain ⟨c, r, hr, hz⟩ : ∃ c r : ℚ, boundL r (shiftL c shortL) ≤ 72 / 10000000 ∧ |z - c| ≤ r := by
    rcases le_or_gt z 1 with h2 | h2
    · obtain ⟨j, hj⟩ : ∃ j, j = ⌊z / (1 / 16)⌋₊ := ⟨_, rfl⟩
      have a := Nat.floor_le (show 0 ≤ z / (1 / 16) by positivity)
      have b := Nat.lt_floor_add_one (z / (1 / 16))
      rw [← hj] at a b
      rw [le_div_iff₀ (by norm_num)] at a
      rw [div_lt_iff₀ (by norm_num)] at b
      obtain ⟨i, hi, a, b⟩ : ∃ i : ℕ, i < 16 ∧ (i : ℝ) * (1 / 16) ≤ z ∧ z ≤ (i + 1) * (1 / 16) := by
        rcases lt_or_ge j 16 with h | h
        · exact ⟨j, h, a, b.le⟩
        · have : (16 : ℝ) ≤ j := by exact_mod_cast h
          exact ⟨15, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
      refine ⟨_, _, x2_law_check i (List.mem_range.mpr hi), ?_⟩
      push_cast
      rw [abs_le]; constructor <;> linarith
    · refine ⟨_, _, x2_end_check, ?_⟩
      push_cast
      rw [abs_le]; constructor <;> linarith
  have d := x2_boundL hz (shiftL c shortL)
  rw [x2_shiftL, add_sub_cancel] at d
  refine d.trans ?_
  have := (Rat.cast_le (K := ℝ)).mpr hr
  push_cast at this
  exact this

theorem x2_law {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1000001 / 1000000) : |ev z lawL| ≤ 73 / 10000000 := by
  have a := x2_law_short h0 h1
  have b := (x2_boundL (z := z) (r := 1000001 / 1000000) (by rw [abs_of_nonneg h0]; push_cast; exact h1) _).trans
    ((Rat.cast_le (K := ℝ)).mpr x2_cut_check)
  rw [x2_addL, x2_scaleL] at b
  push_cast at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem x2_cos_part (y : ℝ) : ∀ n : ℕ, (∑ m ∈ Finset.range (2 * n), (y * Complex.I) ^ m / (m.factorial : ℂ)).re =
    ∑ k ∈ Finset.range n, (-1) ^ k * y ^ (2 * k) / (2 * k).factorial
  | 0 => by simp
  | n + 1 => by
    have a : (y * Complex.I) ^ (2 * n) = (((-1) ^ n * y ^ (2 * n) : ℝ) : ℂ) := by
      rw [mul_pow, pow_mul Complex.I, Complex.I_sq]; push_cast; ring
    have b : (y * Complex.I) ^ (2 * n) / ((2 * n).factorial : ℂ) = (((-1) ^ n * y ^ (2 * n) / (2 * n).factorial : ℝ) : ℂ) := by
      rw [a]; push_cast; rfl
    have c : (y * Complex.I) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) =
        (((-1) ^ n * y ^ (2 * n) * y / (2 * n + 1).factorial : ℝ) : ℂ) * Complex.I := by
      rw [pow_succ, a]; push_cast; ring
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Complex.add_re, Complex.add_re, x2_cos_part y n, b, c, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero]

theorem x2_cos_cut {y : ℝ} (hy : |y| ≤ 4) : |cos y - ∑ k ∈ Finset.range 10, (-1) ^ k * y ^ (2 * k) / (2 * k).factorial| ≤
    |y| ^ 20 / (20 : ℕ).factorial * 2 := by
  have h := Complex.exp_bound' (x := y * Complex.I) (n := 20) (by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; push_cast; linarith)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans h)
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, x2_cos_part y 10]

noncomputable def ell (φ : ℝ) : ℝ := Gen.projections.guyou.ell_int_5 φ

def intL : List ℚ := [250000017930790546271/250000000000000000000, 102803513444178783141/500000000000000000000,
  322522324987373273/25000000000000000000, -442287624670947049/15625000000000000000, -1072664402566321/122070312500000000,
  -37255464591322983/1953125000000000000, 12224366166564619/488281250000000000, -171738200727299/24414062500000000]

theorem x2_ell_eq (φ : ℝ) : ell φ = φ * ev ((φ * 0.63661977236758134308) ^ 2) intL := by
  unfold ell Gen.projections.guyou.ell_int_5 Gen.projections.guyou.M_2_PI intL
  generalize hq : φ * (0.63661977236758134308 : ℝ) = q
  simp only [Id.run, List.forIn_toArray, List.forIn_cons, List.forIn_nil, ev]
  simp only [Pure.pure, Bind.bind]
  push_cast
  norm_num
  left
  ring

def derL : List ℚ → List ℚ
  | [] => []
  | _ :: p => addL p (0 :: derL p)

theorem x2_derL (z : ℝ) : ∀ p : List ℚ, HasDerivAt (fun z => ev z p) (ev z (derL p)) z
  | [] => by simp only [ev, derL]; exact hasDerivAt_const _ _
  | a :: p => by
    have h := ((hasDerivAt_id z).fun_mul (x2_derL z p)).const_add (a : ℝ)
    simp only [id] at h
    simp only [ev, derL, x2_addL]
    refine h.congr_deriv ?_
    push_cast; ring

theorem x2_ell_deriv (φ : ℝ) : HasDerivAt ell (ev ((φ * 0.63661977236758134308) ^ 2) slopeL) φ := by
  rw [show ell = _ from funext x2_ell_eq]
  have h := ((hasDerivAt_id φ).mul_const (0.63661977236758134308 : ℝ)).fun_pow 2
  simp only [id] at h
  have k := (hasDerivAt_id φ).fun_mul ((x2_derL _ intL).comp φ h)
  simp only [id, Function.comp_def] at k
  refine k.congr_deriv ?_
  simp only [intL, slopeL, derL, addL, ev]
  push_cast
  ring

/-- **The polynomial `ell_int_5` of `adams`, `guyou` and `peirce_q` has the slope of the elliptic integral**
`∫ dθ / √(1 - ½ sin² θ)` to `3.8e-6` of it, over the whole range of the kernels. -/
theorem x2_ell_slope {φ : ℝ} (h : |φ| ≤ π / 2) : ∃ δ, |δ| ≤ 38 / 10000000 ∧
    HasDerivAt ell ((1 + δ) / √(1 - 1 / 2 * sin φ ^ 2)) φ := by
  have w0 : 0 < 1 - 1 / 2 * sin φ ^ 2 := by nlinarith [sin_sq_le_one φ]
  have s0 := sqrt_pos.mpr w0
  have s2 := sq_sqrt w0.le
  obtain ⟨z, hz⟩ : ∃ z, z = (φ * 0.63661977236758134308) ^ 2 := ⟨_, rfl⟩
  have d := x2_ell_deriv φ
  rw [← hz] at d
  have hp : |φ| ≤ 1.5707963267948967 := h.trans (by linarith [pi_lt_d20])
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have z1 : z ≤ 1000001 / 1000000 := by
    rw [hz, ← sq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.63661977236758134308)]
    calc _ ≤ (1.5707963267948967 * 0.63661977236758134308 : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have a := x2_law z0 z1
  have y4 : |2 * φ| ≤ 3.15 := by rw [abs_mul, abs_two]; linarith
  have c := x2_cos_cut (y := 2 * φ) (y4.trans (by norm_num))
  have c' : |2 * φ| ^ 20 / (20 : ℕ).factorial * 2 ≤ 1 / 100000000 := by
    calc _ ≤ (3.15 : ℝ) ^ 20 / (20 : ℕ).factorial * 2 := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  have r : ev z radL = (3 + ∑ k ∈ Finset.range 10, (-1) ^ k * (2 * φ) ^ (2 * k) / (2 * k).factorial) / 4 := by
    rw [hz]
    simp only [radL, stepL, ev, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  have e : 1 - 1 / 2 * sin φ ^ 2 = (3 + cos (2 * φ)) / 4 := by rw [cos_two_mul, cos_sq']; ring
  have p0 := x2_boundL (z := z - (1 / 2 : ℚ)) (r := 1000002 / 2000000)
    (by push_cast; rw [abs_le]; constructor <;> linarith) (shiftL (1 / 2) (addL [-6 / 5] slopeL))
  rw [x2_shiftL, add_sub_cancel, x2_addL] at p0
  have p1 := (Rat.cast_le (K := ℝ)).mpr x2_slope_check
  have p2 := (abs_le.mp (p0.trans p1)).1
  rw [lawL, x2_addL, x2_mulL, x2_mulL, r] at a
  simp only [ev] at a p2
  push_cast at a p2
  have c := abs_le.mp (c.trans c')
  have cc := neg_one_le_cos (2 * φ)
  generalize ev z slopeL = S at *
  generalize ∑ k ∈ Finset.range 10, (-1 : ℝ) ^ k * (2 * φ) ^ (2 * k) / (2 * k).factorial = Q at *
  have S0 : 0 < S := by linarith
  obtain ⟨a1, a2⟩ := abs_le.mp a
  have c3 := mul_le_mul_of_nonneg_left c.1 (sq_nonneg S)
  have c4 := mul_le_mul_of_nonneg_left c.2 (sq_nonneg S)
  have c5 := mul_le_mul_of_nonneg_left cc (sq_nonneg S)
  have S3 : S ^ 2 ≤ 3 := by linarith
  have f : |S ^ 2 * (1 - 1 / 2 * sin φ ^ 2) - 1| ≤ 75 / 10000000 := by
    rw [e, abs_le]
    constructor <;> linarith
  generalize √(1 - 1 / 2 * sin φ ^ 2) = q at *
  rw [← s2, show S ^ 2 * q ^ 2 - 1 = (S * q - 1) * (S * q + 1) by ring, abs_mul] at f
  have P : 0 < S * q := by positivity
  rw [abs_of_pos (by linarith : 0 < S * q + 1)] at f
  have g : 99 / 100 ≤ S * q := by
    by_contra g
    push Not at g
    rw [abs_of_neg (by linarith)] at f
    have := mul_le_mul g.le g.le P.le (by norm_num)
    linarith
  refine ⟨S * q - 1, ?_, d.congr_deriv (by field_simp; ring)⟩
  have := mul_le_mul_of_nonneg_left (show 199 / 100 ≤ S * q + 1 by linarith) (abs_nonneg (S * q - 1))
  linarith

/-- **`ell_int_5` is the elliptic integral of the first kind of parameter `1/2`**, to `9e-6`, on `[-90°, 90°]`. -/
theorem x2_ell_int_5 {φ : ℝ} (h : |φ| ≤ π / 2) :
    |Gen.projections.guyou.ell_int_5 φ - ∫ θ in (0 : ℝ)..φ, 1 / √(1 - 1 / 2 * sin θ ^ 2)| ≤ 9 / 1000000 := by
  have w : ∀ θ : ℝ, 1 / 2 ≤ 1 - 1 / 2 * sin θ ^ 2 := fun θ => by linarith [sin_sq_le_one θ]
  have c : Continuous fun θ : ℝ => 1 / √(1 - 1 / 2 * sin θ ^ 2) := by
    refine continuous_const.div (by fun_prop) fun θ => (sqrt_pos.mpr (by linarith [w θ])).ne'
  have b : ∀ θ : ℝ, 1 / √(1 - 1 / 2 * sin θ ^ 2) ≤ 3 / 2 := fun θ => by
    have : (2 / 3 : ℝ) ≤ √(1 - 1 / 2 * sin θ ^ 2) := le_sqrt_of_sq_le (by norm_num; linarith [w θ])
    rw [div_le_iff₀ (by linarith)]; linarith
  choose! δ hδ hd using fun (θ : ℝ) (ht : |θ| ≤ π / 2) => x2_ell_slope ht
  have m := (convex_Icc (-(π / 2)) (π / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 38 / 10000000 * (3 / 2))
    (f := fun φ => ell φ - ∫ θ in (0 : ℝ)..φ, 1 / √(1 - 1 / 2 * sin θ ^ 2)) (f' := fun θ => δ θ / √(1 - 1 / 2 * sin θ ^ 2))
    (x := 0) (y := φ) (fun θ ht => (((hd θ (abs_le.mpr ht)).fun_sub (c.integral_hasStrictDerivAt 0 θ).hasDerivAt).congr_deriv
      (by ring)).hasDerivWithinAt) (fun θ ht => by
        rw [Real.norm_eq_abs, div_eq_mul_one_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / √(1 - 1 / 2 * sin θ ^ 2))]
        exact mul_le_mul (hδ θ (abs_le.mpr ht)) (b θ) (by positivity) (by norm_num))
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (abs_le.mp h)
  have z : ell 0 = 0 := by rw [x2_ell_eq, zero_mul]
  rw [intervalIntegral.integral_same, z, sub_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at m
  refine m.trans ?_
  have := pi_lt_d2
  nlinarith

/-- The three copies of `ell_int_5` are that integral, to `9e-6`. -/
theorem x2_ell_int_5_three {φ I : ℝ} (h : |φ| ≤ π / 2) (hI : I = ∫ θ in (0 : ℝ)..φ, 1 / √(1 - 1 / 2 * sin θ ^ 2)) :
    |Gen.projections.guyou.ell_int_5 φ - I| ≤ 9 / 1000000 ∧ |Gen.projections.adams.ell_int_5 φ - I| ≤ 9 / 1000000 ∧
      |Gen.projections.peirce.ell_int_5 φ - I| ≤ 9 / 1000000 := by
  have := x2_ell_int_5 h
  rw [← hI] at this
  exact ⟨this, this, this⟩

/-! ## The hemisphere on the square -/

/-- With `(u, s, w)` a point of the hemisphere `w > 0`: half the difference of the squares, and the distance to a corner. -/
noncomputable def tt (u s : ℝ) : ℝ := (u ^ 2 - s ^ 2) / 2
noncomputable def rr (u s : ℝ) : ℝ := √(1 - u ^ 2 - s ^ 2 + tt u s ^ 2)
/-- The amplitude of one coordinate on the square; that of the other one is `amp s u`. -/
noncomputable def amp (u s : ℝ) : ℝ := arcsin (√2 * u / √(1 + tt u s + rr u s))
/-- The rate of the exact elliptic integral of `amp u s` when `u` and `s` move at the rates `a` and `b`. -/
noncomputable def rate (u s a b : ℝ) : ℝ :=
  (√((1 + rr u s) ^ 2 - tt u s ^ 2) * a + 2 * u * s / √((1 + rr u s) ^ 2 - tt u s ^ 2) * b) /
    (2 * rr u s * √(rr u s - tt u s))

theorem x2_tt_swap (u s : ℝ) : tt s u = -tt u s := by unfold tt; ring
theorem x2_rr_swap (u s : ℝ) : rr s u = rr u s := by unfold rr; rw [x2_tt_swap]; congr 1; ring

theorem x2_rr {u s w : ℝ} (hw : 0 < w) (h : w ^ 2 = 1 - u ^ 2 - s ^ 2) :
    rr u s ^ 2 = w ^ 2 + tt u s ^ 2 ∧ 0 < rr u s ∧ 0 < rr u s - tt u s ∧ 0 < rr u s + tt u s ∧ |tt u s| ≤ 1 / 2 := by
  have p : 0 < 1 - u ^ 2 - s ^ 2 + tt u s ^ 2 := by rw [← h]; positivity
  have a := sq_sqrt p.le
  have b := sqrt_pos.mpr p
  have t : |tt u s| ≤ 1 / 2 := by unfold tt; rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, sq_nonneg s, sq_nonneg w]
  change rr u s ^ 2 = _ at a
  change 0 < rr u s at b
  refine ⟨by rw [a, h], b, ?_, ?_, t⟩ <;> nlinarith [sq_pos_of_pos hw]

theorem x2_amp_sin {u s w : ℝ} (hw : 0 < w) (h : w ^ 2 = 1 - u ^ 2 - s ^ 2) :
    (√2 * u / √(1 + tt u s + rr u s)) ^ 2 = 1 + tt u s - rr u s := by
  obtain ⟨r2, r0, m, p, t⟩ := x2_rr hw h
  have q : 0 < 1 + tt u s + rr u s := by linarith [(abs_le.mp t).1]
  rw [div_pow, mul_pow, sq_sqrt zero_le_two, sq_sqrt q.le, div_eq_iff q.ne']
  have : 2 * tt u s = u ^ 2 - s ^ 2 := by unfold tt; ring
  linear_combination r2 + h - this

theorem x2_amp_range {u s w : ℝ} (hw : 0 < w) (h : w ^ 2 = 1 - u ^ 2 - s ^ 2) :
    |amp u s| < π / 2 ∧ sin (amp u s) ^ 2 = 1 + tt u s - rr u s := by
  have a := x2_amp_sin hw h
  obtain ⟨r2, r0, m, p, t⟩ := x2_rr hw h
  have b : |√2 * u / √(1 + tt u s + rr u s)| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one, a]; linarith
  obtain ⟨b1, b2⟩ := abs_lt.mp b
  unfold amp
  refine ⟨abs_lt.mpr ⟨neg_pi_div_two_lt_arcsin.mpr b1, arcsin_lt_pi_div_two.mpr b2⟩, ?_⟩
  rw [sin_arcsin b1.le b2.le, a]

theorem x2_amp_deriv {u s : ℝ → ℝ} {t u' s' w : ℝ} (hu : HasDerivAt u u' t) (hs : HasDerivAt s s' t) (hw : 0 < w)
    (h : w ^ 2 = 1 - u t ^ 2 - s t ^ 2) :
    HasDerivAt (fun x => amp (u x) (s x)) (√(1 - 1 / 2 * sin (amp (u t) (s t)) ^ 2) * rate (u t) (s t) u' s') t := by
  obtain ⟨r2, r0, m, p, tb⟩ := x2_rr hw h
  have a := x2_amp_sin hw h
  have e := (x2_amp_range hw h).2
  have ht : HasDerivAt (fun x => tt (u x) (s x)) (u t * u' - s t * s') t := by
    unfold tt
    refine (((hu.fun_pow 2).sub (hs.fun_pow 2)).div_const 2).congr_deriv ?_
    push_cast; ring
  have hr : HasDerivAt (fun x => rr (u x) (s x))
      ((-(u t * (1 - tt (u t) (s t)) * u') - s t * (1 + tt (u t) (s t)) * s') / rr (u t) (s t)) t := by
    have q : 1 - u t ^ 2 - s t ^ 2 + tt (u t) (s t) ^ 2 ≠ 0 := by rw [← h, ← r2]; positivity
    unfold rr
    refine ((((hu.fun_pow 2).const_sub 1).fun_sub (hs.fun_pow 2)).fun_add (ht.fun_pow 2) |>.sqrt q).congr_deriv ?_
    change _ / (2 * rr (u t) (s t)) = _ / rr (u t) (s t)
    field_simp
    push_cast; ring
  have q : 0 < 1 + tt (u t) (s t) + rr (u t) (s t) := by linarith [(abs_le.mp tb).1]
  have hq := ((ht.const_add 1).fun_add hr).sqrt q.ne'
  have hM := (hu.const_mul √2).fun_div hq (sqrt_pos.mpr q).ne'
  have b : |√2 * u t / √(1 + tt (u t) (s t) + rr (u t) (s t))| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one, a]; linarith
  obtain ⟨b1, b2⟩ := abs_lt.mp b
  refine ((hasDerivAt_arcsin b1.ne' b2.ne).comp t hM).congr_deriv ?_
  rw [a, e]
  have h2 := sq_sqrt (zero_le_two (α := ℝ))
  have h20 := sqrt_pos.mpr (zero_lt_two (α := ℝ))
  have q' : 0 < 1 + rr (u t) (s t) - tt (u t) (s t) := by linarith [(abs_le.mp tb).2]
  have us : 2 * u t ^ 2 = (1 + tt (u t) (s t) + rr (u t) (s t)) * (1 + tt (u t) (s t) - rr (u t) (s t)) := by
    have : 2 * tt (u t) (s t) = u t ^ 2 - s t ^ 2 := by unfold tt; ring
    linear_combination r2 + h - this
  unfold rate
  generalize tt (u t) (s t) = T at *
  generalize rr (u t) (s t) = R at *
  rw [show 1 - (1 + T - R) = R - T by ring, show 1 - 1 / 2 * (1 + T - R) = (1 + R - T) / 2 by ring,
    show (1 + R) ^ 2 - T ^ 2 = (1 + T + R) * (1 + R - T) by ring, sqrt_mul q.le, sqrt_div q'.le]
  have w1 := sq_sqrt q.le
  have w2 := sq_sqrt q'.le
  have w10 := sqrt_pos.mpr q
  have w20 := sqrt_pos.mpr q'
  have m0 := sqrt_pos.mpr m
  generalize √(R - T) = μ at *
  generalize √(1 + T + R) = α at *
  generalize √(1 + R - T) = β at *
  generalize √2 = c at *
  generalize u t = U at *
  generalize s t = S at *
  have k1 : 2 * (α ^ 2 * u' - U * (U * u' - S * s' + (-(U * (1 - T) * u') - S * (1 + T) * s') / R) / 2) =
      α ^ 2 * (α ^ 2 * β ^ 2 * u' + 2 * U * S * s') / (2 * R) := by
    rw [w1, w2, eq_div_iff (by positivity)]
    have e := div_mul_cancel₀ (-(U * (1 - T) * u') - S * (1 + T) * s') r0.ne'
    linear_combination (-2 * U) * e + (-(R - 1 + T) * u') * us
  trans 2 * (α ^ 2 * u' - U * (U * u' - S * s' + (-(U * (1 - T) * u') - S * (1 + T) * s') / R) / 2) / (c * μ * α ^ 3)
  · rw [← h2]; field_simp
  · rw [k1]; field_simp

/-- The two coordinates satisfy the Cauchy-Riemann equations on the hemisphere: the quarter turn of the tangent vector
`(a, b)` is `(-(u s a + (1 - u²) b) / w, ((1 - s²) a + u s b) / w)`. The scale is `R⁻¹ᐟ²`. -/
theorem x2_rate_cr {u s w : ℝ} (a b : ℝ) (hw : 0 < w) (h : w ^ 2 = 1 - u ^ 2 - s ^ 2) :
    rate u s (-(u * s * a + (1 - u ^ 2) * b) / w) (((1 - s ^ 2) * a + u * s * b) / w) = -rate s u b a ∧
    rate s u (((1 - s ^ 2) * a + u * s * b) / w) (-(u * s * a + (1 - u ^ 2) * b) / w) = rate u s a b ∧
    rate u s a b ^ 2 + rate s u b a ^ 2 = (a ^ 2 + b ^ 2 + ((u * a + s * b) / w) ^ 2) / rr u s := by
  obtain ⟨r2, r0, m, p, tb⟩ := x2_rr hw h
  have us : 2 * tt u s = u ^ 2 - s ^ 2 := by unfold tt; ring
  have e0 : 0 < (1 + rr u s) ^ 2 - tt u s ^ 2 := by nlinarith [sq_pos_of_pos hw]
  unfold rate
  rw [x2_tt_swap u s, x2_rr_swap u s, neg_sq, sub_neg_eq_add]
  have ew : √(rr u s - tt u s) * √(rr u s + tt u s) = w := by
    rw [← sqrt_mul m.le, show (rr u s - tt u s) * (rr u s + tt u s) = w ^ 2 by linear_combination r2, sqrt_sq hw.le]
  have e1 := sq_sqrt m.le
  have e2 := sq_sqrt p.le
  have e3 := sq_sqrt e0.le
  have p1 := sqrt_pos.mpr m
  have p2 := sqrt_pos.mpr p
  have p3 := sqrt_pos.mpr e0
  generalize tt u s = T at *
  generalize rr u s = R at *
  generalize √(R - T) = α at *
  generalize √(R + T) = β at *
  generalize √((1 + R) ^ 2 - T ^ 2) = E at *
  have hu : u ^ 2 = (1 - w ^ 2) / 2 + T := by linarith
  have hs : s ^ 2 = (1 - w ^ 2) / 2 - T := by linarith
  have hE : E ^ 2 = 1 + w ^ 2 + 2 * R := by rw [e3]; linear_combination r2
  have hR : R = (α ^ 2 + β ^ 2) / 2 := by linarith
  have hT : T = (β ^ 2 - α ^ 2) / 2 := by linarith
  have K : (2 * u * s) ^ 2 = E ^ 2 * (1 + w ^ 2 - 2 * R) := by
    rw [hE, show (2 * u * s) ^ 2 = 4 * u ^ 2 * s ^ 2 by ring, hu, hs]; linear_combination 4 * r2
  have L : ∀ X Y γ : ℝ, 0 < γ → (E * (X / w) + 2 * u * s / E * (Y / w)) / (2 * R * γ) =
      (E ^ 2 * X + 2 * u * s * Y) / (2 * R * γ * E * w) := by intro X Y γ hγ; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [L _ _ _ p1, show E ^ 2 * -(u * s * a + (1 - u ^ 2) * b) + 2 * u * s * ((1 - s ^ 2) * a + u * s * b) =
      -(α ^ 2 * (E ^ 2 * b + 2 * u * s * a)) by
        rw [e1]
        linear_combination b / 2 * K + 2 * u * s * a * (-hE / 2 - hs) + E ^ 2 * b * hu, ← ew]
    rw [show 2 * s * u = 2 * u * s by ring]
    field_simp
  · rw [show 2 * s * u = 2 * u * s by ring, L _ _ _ p2, show E ^ 2 * ((1 - s ^ 2) * a + u * s * b) +
      2 * u * s * -(u * s * a + (1 - u ^ 2) * b) = β ^ 2 * (E ^ 2 * a + 2 * u * s * b) by
        rw [e2]
        linear_combination -a / 2 * K + 2 * u * s * b * (hE / 2 + hu) - E ^ 2 * a * hs, ← ew]
    field_simp
  · have : (E ^ 2 * a + 2 * u * s * b) ^ 2 * β ^ 2 + (E ^ 2 * b + 2 * u * s * a) ^ 2 * α ^ 2 =
        4 * R * E ^ 2 * (w ^ 2 * (a ^ 2 + b ^ 2) + (u * a + s * b) ^ 2) := by
      rw [e1, e2]
      linear_combination (b ^ 2 * (R + T) + a ^ 2 * (R - T)) * K + E ^ 2 * (a ^ 2 * (R + T) + b ^ 2 * (R - T)) * hE -
        4 * R * E ^ 2 * (a ^ 2 * hu + b ^ 2 * hs)
    rw [show 2 * s * u = 2 * u * s by ring]
    have l1 : (E * a + 2 * u * s / E * b) / (2 * R * α) = (E ^ 2 * a + 2 * u * s * b) * β / (2 * R * E * w) := by
      rw [← ew]; field_simp
    have l2 : (E * b + 2 * u * s / E * a) / (2 * R * β) = (E ^ 2 * b + 2 * u * s * a) * α / (2 * R * E * w) := by
      rw [← ew]; field_simp
    rw [l1, l2, div_pow, div_pow, ← add_div, mul_pow, mul_pow, this]
    field_simp
    ring

/-! ## What the constant `RSQRT2` and the polynomial cost -/

theorem x2_rate_sub (u s a b a' b' : ℝ) : rate u s (a - a') (b - b') = rate u s a b - rate u s a' b' := by unfold rate; ring

theorem x2_rate_smul (u s c a b : ℝ) : rate u s (c * a) (c * b) = c * rate u s a b := by unfold rate; ring

theorem x2_plus {u s w : ℝ} (h : w ^ 2 = 1 - u ^ 2 - s ^ 2) (a b : ℝ) :
    (u * s * a + (1 - u ^ 2) * b) ^ 2 + ((1 - s ^ 2) * a + u * s * b) ^ 2 ≤ a ^ 2 + b ^ 2 ∧
    (u * a + s * b) ^ 2 ≤ (u ^ 2 + s ^ 2) * (a ^ 2 + b ^ 2) ∧ (s * a - u * b) ^ 2 ≤ (u ^ 2 + s ^ 2) * (a ^ 2 + b ^ 2) := by
  refine ⟨?_, by linarith [sq_nonneg (s * a - u * b)], by linarith [sq_nonneg (u * a + s * b)]⟩
  have : a ^ 2 + b ^ 2 - ((u * s * a + (1 - u ^ 2) * b) ^ 2 + ((1 - s ^ 2) * a + u * s * b) ^ 2) =
      (1 + w ^ 2) * (s * a - u * b) ^ 2 := by rw [h]; ring
  linarith [mul_nonneg (by positivity : 0 ≤ 1 + w ^ 2) (sq_nonneg (s * a - u * b))]

theorem x2_tau {w w' δ : ℝ} (hw : 0 < w) (wle : w ≤ w') (δ0 : 0 ≤ δ) (h : (w' - w) * (w' + w) ≤ δ) :
    1 / w - 1 / w' ≤ δ / (2 * w ^ 3) := by
  have p := hw.trans_le wle
  have a : 2 * w * (w' - w) ≤ δ := by linarith [sq_nonneg (w' - w)]
  have b := mul_le_mul_of_nonneg_left a hw.le
  have c := mul_le_mul_of_nonneg_left wle δ0
  have d := mul_le_mul_of_nonneg_left (b.trans (by linarith : w * δ ≤ δ * w')) hw.le
  rw [div_sub_div _ _ hw.ne' p.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem x2_ratio_end {n N R R' r η : ℝ} (hR : 0 < R) (hR' : 0 < R') (n0 : 0 ≤ n) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 10)
    (r3 : 1 - η / 2 ≤ r) (a1 : r * R ≤ R') (a2 : R' ≤ R * (1 + η / 4)) (b1 : N ≤ r * n) (b2 : r ^ 2 * n ≤ N * (1 + η / 2)) :
    |N / R' - n / R| ≤ 2 * η * (n / R) := by
  have d1 : (1 - η / 2) ^ 2 * n ≤ r ^ 2 * n := by gcongr; linarith
  have d2 : (1 - 2 * η) * (1 + η / 4) * (1 + η / 2) ≤ (1 - η / 2) ^ 2 := by
    linarith [mul_nonneg h0 h0, mul_nonneg h0 (mul_nonneg h0 h0)]
  have d3 : (1 - 2 * η) * (1 + η / 4) * n ≤ N := by
    have := (mul_le_mul_of_nonneg_right d2 n0).trans (d1.trans b2)
    refine le_of_mul_le_mul_right ?_ (by linarith : 0 < 1 + η / 2)
    linarith
  have d : (1 - 2 * η) * (n / R) ≤ N / R' := by
    rw [← mul_div_assoc, div_le_div_iff₀ hR hR']
    calc (1 - 2 * η) * n * R' ≤ (1 - 2 * η) * n * (R * (1 + η / 4)) :=
          mul_le_mul_of_nonneg_left a2 (mul_nonneg (by linarith) n0)
      _ = (1 - 2 * η) * (1 + η / 4) * n * R := by ring
      _ ≤ N * R := by gcongr
  have e : N / R' ≤ n / R := by
    rw [div_le_div_iff₀ hR' hR]
    calc N * R ≤ r * n * R := by gcongr
      _ = n * (r * R) := by ring
      _ ≤ n * R' := by gcongr
  have f : 0 ≤ 2 * η * (n / R) := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem x2_ratio {S q w w' R R' r T η : ℝ} (hS : 0 ≤ S) (hq : 0 ≤ q) (hw : 0 < w) (hw' : 0 < w') (hR : 0 < R) (hR' : 0 < R')
    (hr : 0 < r) (hr1 : r ≤ 1)
    (w1 : w ^ 2 ≤ 1) (h0 : 0 ≤ η) (h1 : η ≤ 1 / 10) (hη : 2 * (1 - r) ≤ η * w ^ 4) (wle : w ≤ w')
    (g : w' ^ 2 ≤ w ^ 2 + (1 - r)) (e : R ^ 2 = w ^ 2 + T ^ 2) (e' : R' ^ 2 = w' ^ 2 + r ^ 2 * T ^ 2) :
    |(r * S + r ^ 2 * q / w' ^ 2) / R' - (S + q / w ^ 2) / R| ≤ 2 * η * ((S + q / w ^ 2) / R) := by
  have W : 0 < w ^ 2 := by positivity
  have W' : 0 < w' ^ 2 := by positivity
  have wl : w ^ 2 ≤ w' ^ 2 := by gcongr
  have r2 : 1 - r ≤ η / 2 * w ^ 2 := by
    have : η * w ^ 4 ≤ η * w ^ 2 := by
      have : w ^ 4 = w ^ 2 * w ^ 2 := by ring
      rw [this]; gcongr; nlinarith
    linarith
  have r3 : 1 - η / 2 ≤ r := by linarith [mul_nonneg h0 (sub_nonneg.mpr w1)]
  have g' : w' ^ 2 ≤ w ^ 2 * (1 + η / 2) := by linarith
  have a1 : r * R ≤ R' := by
    refine le_of_sq_le_sq ?_ hR'.le
    rw [e', mul_pow, e]
    linarith [mul_le_of_le_one_left W.le (pow_le_one₀ hr.le hr1 : r ^ 2 ≤ 1)]
  have a2 : R' ≤ R * (1 + η / 4) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [e', mul_pow, e]
    have : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
    have : r ^ 2 * T ^ 2 ≤ T ^ 2 := mul_le_of_le_one_left (sq_nonneg T) this
    linarith [sq_nonneg T, mul_nonneg h0 (sq_nonneg T), mul_nonneg (sq_nonneg η) (sq_nonneg T), mul_nonneg (sq_nonneg η) W.le]
  have n0 : 0 ≤ S + q / w ^ 2 := by positivity
  have b1 : r * S + r ^ 2 * q / w' ^ 2 ≤ r * (S + q / w ^ 2) := by
    have : r ^ 2 * q / w' ^ 2 ≤ r * (q / w ^ 2) := by
      rw [← mul_div_assoc]
      have : r ^ 2 ≤ r := by rw [sq]; exact mul_le_of_le_one_left hr.le hr1
      gcongr
    linarith
  have b2 : r ^ 2 * (S + q / w ^ 2) ≤ (r * S + r ^ 2 * q / w' ^ 2) * (1 + η / 2) := by
    have c1 : r ^ 2 * S ≤ r * S * (1 + η / 2) := by
      have : r ^ 2 ≤ r := by rw [sq]; exact mul_le_of_le_one_left hr.le hr1
      have : r ^ 2 * S ≤ r * S := by gcongr
      linarith [mul_nonneg (mul_nonneg hr.le hS) h0]
    have c2 : r ^ 2 * (q / w ^ 2) ≤ r ^ 2 * q / w' ^ 2 * (1 + η / 2) := by
      rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff₀ W W']
      have := mul_le_mul_of_nonneg_left g' (by positivity : 0 ≤ r ^ 2 * q)
      linarith
    linarith
  exact x2_ratio_end hR hR' n0 h0 h1 r3 a1 a2 b1 b2

theorem x2_err {u s w w' ρ δ η a b e1 e2 : ℝ} (hw : 0 < w) (p' : 0 < w') (h : w ^ 2 = 1 - u ^ 2 - s ^ 2) (wle : w ≤ w')
    (hδ : δ = 1 - ρ ^ 2) (δ0 : 0 ≤ δ) (hη : 2 * δ ≤ η * w ^ 4) (w1 : w ^ 2 ≤ 1)
    (τ1 : 0 ≤ 1 / w - 1 / w') (τ2 : 1 / w - 1 / w' ≤ δ / (2 * w ^ 3))
    (he1 : e1 = ρ * (-(u * s * a + (1 - u ^ 2) * b) / w) -
      -(ρ * u * (ρ * s) * (ρ * a) + (1 - (ρ * u) ^ 2) * (ρ * b)) / w')
    (he2 : e2 = ρ * (((1 - s ^ 2) * a + u * s * b) / w) -
      ((1 - (ρ * s) ^ 2) * (ρ * a) + ρ * u * (ρ * s) * (ρ * b)) / w') :
    e1 ^ 2 + e2 ^ 2 ≤ η ^ 2 * w' ^ 2 * (ρ ^ 2 * (a ^ 2 + b ^ 2)) := by
  obtain ⟨k1, k2, k3⟩ := x2_plus h a b
  have us : u ^ 2 + s ^ 2 ≤ 1 := by linarith [sq_nonneg w]
  have x1 : e1 = -ρ * ((u * s * a + (1 - u ^ 2) * b) * (1 / w - 1 / w') + δ * u * (s * a - u * b) / w') := by
    rw [he1, hδ]; field_simp; ring
  have x2 : e2 = ρ * (((1 - s ^ 2) * a + u * s * b) * (1 / w - 1 / w') - δ * s * (s * a - u * b) / w') := by
    rw [he2, hδ]; field_simp; ring
  have x3 : e1 ^ 2 + e2 ^ 2 = ρ ^ 2 * (((u * s * a + (1 - u ^ 2) * b) ^ 2 + ((1 - s ^ 2) * a + u * s * b) ^ 2) *
      (1 / w - 1 / w') ^ 2 + δ ^ 2 * (u ^ 2 + s ^ 2) * (s * a - u * b) ^ 2 / w' ^ 2 -
      2 * (1 / w - 1 / w') * δ * w ^ 2 * (s * a - u * b) ^ 2 / w') := by
    rw [x1, x2, h]; ring
  have x4 : 0 ≤ 2 * (1 / w - 1 / w') * δ * w ^ 2 * (s * a - u * b) ^ 2 / w' := by positivity
  have x5 : (1 / w - 1 / w') ^ 2 ≤ δ ^ 2 / (4 * w ^ 6) := by
    calc _ ≤ (δ / (2 * w ^ 3)) ^ 2 := by gcongr
      _ = _ := by ring
  have x6 : δ ^ 2 * (u ^ 2 + s ^ 2) * (s * a - u * b) ^ 2 / w' ^ 2 ≤ δ ^ 2 / w ^ 6 * (a ^ 2 + b ^ 2) := by
    have : (u ^ 2 + s ^ 2) * (s * a - u * b) ^ 2 ≤ a ^ 2 + b ^ 2 := by
      have y := us
      calc _ ≤ 1 * (1 * (a ^ 2 + b ^ 2)) := by gcongr; exact k3.trans (by gcongr)
        _ = _ := by ring
    have y : w ^ 6 ≤ w' ^ 2 := by
      have : w ^ 4 ≤ 1 := by calc w ^ 4 = (w ^ 2) ^ 2 := by ring
                              _ ≤ 1 ^ 2 := by gcongr
                              _ = 1 := one_pow 2
      calc w ^ 6 = w ^ 4 * w ^ 2 := by ring
        _ ≤ 1 * w ^ 2 := by gcongr
        _ ≤ w' ^ 2 := by rw [one_mul]; gcongr
    rw [mul_assoc, div_mul_eq_mul_div]
    gcongr
  have x7 : δ ^ 2 / (4 * w ^ 6) + δ ^ 2 / w ^ 6 ≤ η ^ 2 * w' ^ 2 := by
    have : (2 * δ) ^ 2 ≤ (η * w ^ 4) ^ 2 := by gcongr
    have : δ ^ 2 / (4 * w ^ 6) + δ ^ 2 / w ^ 6 ≤ η ^ 2 * w ^ 2 := by
      rw [show δ ^ 2 / (4 * w ^ 6) + δ ^ 2 / w ^ 6 = 5 * δ ^ 2 / (4 * w ^ 6) by field_simp; ring,
        div_le_iff₀ (by positivity)]
      have : 4 * δ ^ 2 ≤ η ^ 2 * w ^ 8 := by linarith
      have : 0 ≤ η ^ 2 * w ^ 8 := by positivity
      linarith
    exact this.trans (by gcongr)
  rw [x3]
  have x8 := mul_le_mul k1 x5 (sq_nonneg _) (by positivity)
  have x9 := mul_le_mul_of_nonneg_right x7 (by positivity : 0 ≤ a ^ 2 + b ^ 2)
  calc _ ≤ ρ ^ 2 * (η ^ 2 * w' ^ 2 * (a ^ 2 + b ^ 2)) := by gcongr; linarith
    _ = _ := by ring

theorem x2_disk {u s w e1 e2 : ℝ} (p : 0 < w) (h : w ^ 2 = 1 - u ^ 2 - s ^ 2) :
    e1 ^ 2 + e2 ^ 2 + ((u * e1 + s * e2) / w) ^ 2 ≤ (e1 ^ 2 + e2 ^ 2) / w ^ 2 := by
  have g1 := (x2_plus h e1 e2).2.1
  have g2 : u ^ 2 + s ^ 2 = 1 - w ^ 2 := by linarith
  rw [div_pow, ← sub_nonneg]
  have : (e1 ^ 2 + e2 ^ 2) / w ^ 2 - (e1 ^ 2 + e2 ^ 2 + (u * e1 + s * e2) ^ 2 / w ^ 2) =
    ((1 - w ^ 2) * (e1 ^ 2 + e2 ^ 2) - (u * e1 + s * e2) ^ 2) / w ^ 2 := by field_simp; ring
  rw [this, ← g2]
  exact div_nonneg (by linarith) (by positivity)

/-- The square drawn after a shrink `ρ` of the hemisphere's disk: still conformal, to `η`. `(a, b)` is a tangent vector and
`σ` the side of the quarter turn. -/
theorem x2_shrunk {u s w ρ η σ : ℝ} (a b : ℝ) (hw : 0 < w) (h : w ^ 2 = 1 - u ^ 2 - s ^ 2) (r0 : 0 < ρ) (r1 : ρ ≤ 1)
    (h0 : 0 ≤ η) (h1 : η ≤ 1 / 10) (hη : 2 * (1 - ρ ^ 2) ≤ η * w ^ 4) (hσ : σ ^ 2 = 1) :
    (rate (ρ * u) (ρ * s) (ρ * (σ * (-(u * s * a + (1 - u ^ 2) * b) / w))) (ρ * (σ * (((1 - s ^ 2) * a + u * s * b) / w))) +
        σ * rate (ρ * s) (ρ * u) (ρ * b) (ρ * a)) ^ 2 +
      (rate (ρ * s) (ρ * u) (ρ * (σ * (((1 - s ^ 2) * a + u * s * b) / w))) (ρ * (σ * (-(u * s * a + (1 - u ^ 2) * b) / w))) -
        σ * rate (ρ * u) (ρ * s) (ρ * a) (ρ * b)) ^ 2 ≤
      η ^ 2 * (rate (ρ * u) (ρ * s) (ρ * a) (ρ * b) ^ 2 + rate (ρ * s) (ρ * u) (ρ * b) (ρ * a) ^ 2) ∧
    |rate (ρ * u) (ρ * s) (ρ * a) (ρ * b) ^ 2 + rate (ρ * s) (ρ * u) (ρ * b) (ρ * a) ^ 2 -
      (a ^ 2 + b ^ 2 + ((u * a + s * b) / w) ^ 2) / rr u s| ≤
      2 * η * ((a ^ 2 + b ^ 2 + ((u * a + s * b) / w) ^ 2) / rr u s) := by
  have w1 : w ^ 2 ≤ 1 := by linarith [sq_nonneg u, sq_nonneg s]
  have us : u ^ 2 + s ^ 2 = 1 - w ^ 2 := by linarith
  have δ0 : 0 ≤ 1 - ρ ^ 2 := sub_nonneg.mpr (pow_le_one₀ r0.le r1)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 - ρ ^ 2 := ⟨_, rfl⟩
  rw [← hδ] at hη δ0
  have q0 : 0 < 1 - (ρ * u) ^ 2 - (ρ * s) ^ 2 := by linarith [mul_nonneg (hδ ▸ δ0 : 0 ≤ 1 - ρ ^ 2) (add_nonneg (sq_nonneg u) (sq_nonneg s)), sq_pos_of_pos hw]
  obtain ⟨w', hw'⟩ : ∃ w', w' = √(1 - (ρ * u) ^ 2 - (ρ * s) ^ 2) := ⟨_, rfl⟩
  have p' : 0 < w' := by rw [hw']; exact sqrt_pos.mpr q0
  have h' : w' ^ 2 = 1 - (ρ * u) ^ 2 - (ρ * s) ^ 2 := by rw [hw', sq_sqrt q0.le]
  have g : w' ^ 2 = w ^ 2 + δ * (1 - w ^ 2) := by rw [h', hδ]; linear_combination -ρ ^ 2 * us
  have wle : w ≤ w' := by
    refine le_of_sq_le_sq ?_ p'.le
    rw [g]; linarith [mul_nonneg δ0 (sub_nonneg.mpr w1)]
  obtain ⟨c1, c2, c3⟩ := x2_rate_cr (ρ * a) (ρ * b) p' h'
  obtain ⟨r2, R0, m, p, tb⟩ := x2_rr hw h
  obtain ⟨r2', R0', m', p', tb'⟩ := x2_rr (u := ρ * u) (s := ρ * s) ‹0 < w'› h'
  have τ1 : 0 ≤ 1 / w - 1 / w' := sub_nonneg.mpr (one_div_le_one_div_of_le hw wle)
  have τ2 := x2_tau hw wle δ0 (show (w' - w) * (w' + w) ≤ δ by linarith [mul_nonneg δ0 (sq_nonneg w)])
  constructor
  · obtain ⟨k1, k2, k3⟩ := x2_plus h a b
    obtain ⟨e1, he1⟩ : ∃ e1, e1 = ρ * (-(u * s * a + (1 - u ^ 2) * b) / w) -
      -(ρ * u * (ρ * s) * (ρ * a) + (1 - (ρ * u) ^ 2) * (ρ * b)) / w' := ⟨_, rfl⟩
    obtain ⟨e2, he2⟩ : ∃ e2, e2 = ρ * (((1 - s ^ 2) * a + u * s * b) / w) -
      ((1 - (ρ * s) ^ 2) * (ρ * a) + ρ * u * (ρ * s) * (ρ * b)) / w' := ⟨_, rfl⟩
    have P1 : rate (ρ * u) (ρ * s) (ρ * (-(u * s * a + (1 - u ^ 2) * b) / w)) (ρ * (((1 - s ^ 2) * a + u * s * b) / w)) +
        rate (ρ * s) (ρ * u) (ρ * b) (ρ * a) = rate (ρ * u) (ρ * s) e1 e2 := by
      rw [he1, he2, x2_rate_sub, c1, sub_neg_eq_add]
    have P2 : rate (ρ * s) (ρ * u) (ρ * (((1 - s ^ 2) * a + u * s * b) / w)) (ρ * (-(u * s * a + (1 - u ^ 2) * b) / w)) -
        rate (ρ * u) (ρ * s) (ρ * a) (ρ * b) = rate (ρ * s) (ρ * u) e2 e1 := by
      rw [he1, he2, x2_rate_sub, c2]
    rw [mul_left_comm ρ σ, mul_left_comm ρ σ, x2_rate_smul _ _ σ, x2_rate_smul _ _ σ, ← mul_add, ← mul_sub, mul_pow,
      mul_pow, hσ, one_mul, one_mul, P1, P2]
    rw [c3, (x2_rate_cr e1 e2 ‹0 < w'› h').2.2, ← mul_div_assoc]
    gcongr
    have f := x2_err hw ‹0 < w'› h wle hδ δ0 hη w1 τ1 τ2 he1 he2
    refine (x2_disk ‹0 < w'› h').trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine f.trans ?_
    have : 0 ≤ ((ρ * u * (ρ * a) + ρ * s * (ρ * b)) / w') ^ 2 := by positivity
    have : 0 ≤ η ^ 2 * w' ^ 2 * ((ρ * u * (ρ * a) + ρ * s * (ρ * b)) / w') ^ 2 := by positivity
    generalize ((ρ * u * (ρ * a) + ρ * s * (ρ * b)) / w') ^ 2 = X at *
    linarith
  · rw [c3]
    have e := x2_ratio (S := a ^ 2 + b ^ 2) (q := (u * a + s * b) ^ 2) (r := ρ ^ 2) (η := η) (by positivity) (by positivity) hw
      ‹0 < w'› R0 R0' (by positivity) (pow_le_one₀ r0.le r1) w1 h0 h1 (by rw [← hδ]; linarith) wle (by rw [g, ← hδ]; linarith [mul_nonneg δ0 (sq_nonneg w)])
      (r2.trans rfl) (by rw [r2']; unfold tt; ring)
    convert e using 4 <;> ring

/-- Two factors near 1 on the two coordinates of a map conformal to `1e-7`. -/
theorem x2_factors {A1 A2 B1 B2 σ δ1 δ2 K : ℝ} (hσ : σ ^ 2 = 1) (h1 : |δ1| ≤ 38 / 10000000) (h2 : |δ2| ≤ 38 / 10000000)
    (hK : 0 < K) (h : (B1 + σ * A2) ^ 2 + (B2 - σ * A1) ^ 2 ≤ (1 / 10000000) ^ 2 * (A1 ^ 2 + A2 ^ 2))
    (hk : |A1 ^ 2 + A2 ^ 2 - K ^ 2| ≤ 2 * (1 / 10000000) * K ^ 2) :
    ∃ k, |k - K| ≤ 9 / 1000000 * K ∧ ((1 + δ1) * A1) ^ 2 + ((1 + δ2) * A2) ^ 2 = k ^ 2 ∧
      ((1 + δ1) * B1 + σ * ((1 + δ2) * A2)) ^ 2 + ((1 + δ2) * B2 - σ * ((1 + δ1) * A1)) ^ 2 ≤ (1 / 100000 * k) ^ 2 := by
  have fac : ∀ δ x : ℝ, |δ| ≤ 38 / 10000000 → (1 - 77 / 10000000) * x ^ 2 ≤ ((1 + δ) * x) ^ 2 ∧
      ((1 + δ) * x) ^ 2 ≤ (1 + 77 / 10000000) * x ^ 2 := by
    intro δ x hd
    obtain ⟨d1, d2⟩ := abs_le.mp hd
    rw [mul_pow]
    have d3 : δ ^ 2 ≤ (38 / 10000000) ^ 2 := by rw [← sq_abs]; gcongr
    constructor <;> refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg x) <;> linarith [sq_nonneg δ]
  obtain ⟨a1, a2⟩ := fac δ1 A1 h1
  obtain ⟨a3, a4⟩ := fac δ2 A2 h2
  obtain ⟨k1, k2⟩ := abs_le.mp hk
  have K2 : 0 < K ^ 2 := by positivity
  refine ⟨√(((1 + δ1) * A1) ^ 2 + ((1 + δ2) * A2) ^ 2), ?_, (sq_sqrt (by positivity)).symm, ?_⟩
  · have r0 := sqrt_nonneg (((1 + δ1) * A1) ^ 2 + ((1 + δ2) * A2) ^ 2)
    have r2 := sq_sqrt (show 0 ≤ ((1 + δ1) * A1) ^ 2 + ((1 + δ2) * A2) ^ 2 by positivity)
    rw [abs_le]
    constructor
    · have : (1 - 9 / 1000000) * K ≤ √(((1 + δ1) * A1) ^ 2 + ((1 + δ2) * A2) ^ 2) :=
        le_sqrt_of_sq_le (by rw [mul_pow]; linarith)
      linarith
    · have : √(((1 + δ1) * A1) ^ 2 + ((1 + δ2) * A2) ^ 2) ≤ (1 + 9 / 1000000) * K :=
        sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow]; linarith⟩
      linarith
  · rw [mul_pow (1 / 100000 : ℝ), sq_sqrt (by positivity)]
    have split : ∀ x y : ℝ, (x + y) ^ 2 ≤ 11 * x ^ 2 + 11 / 10 * y ^ 2 := fun x y => by linarith [sq_nonneg (10 * x - y)]
    have s1 := split ((1 + δ1) * (B1 + σ * A2)) (σ * (δ2 - δ1) * A2)
    have s2 := split ((1 + δ2) * (B2 - σ * A1)) (σ * (δ2 - δ1) * A1)
    have s3 := (fac δ1 (B1 + σ * A2) h1).2
    have s4 := (fac δ2 (B2 - σ * A1) h2).2
    have s5 : (δ2 - δ1) ^ 2 ≤ (76 / 10000000) ^ 2 := by
      rw [← sq_abs]
      have := (abs_sub δ2 δ1).trans (by linarith : |δ2| + |δ1| ≤ 76 / 10000000)
      gcongr
    have s6 := mul_le_mul_of_nonneg_right s5 (sq_nonneg A1)
    have s7 := mul_le_mul_of_nonneg_right s5 (sq_nonneg A2)
    have e1 : (1 + δ1) * B1 + σ * ((1 + δ2) * A2) = (1 + δ1) * (B1 + σ * A2) + σ * (δ2 - δ1) * A2 := by ring
    have e2 : (1 + δ2) * B2 - σ * ((1 + δ1) * A1) = (1 + δ2) * (B2 - σ * A1) + σ * (δ2 - δ1) * A1 := by ring
    rw [e1, e2]
    have q : ∀ z, (σ * (δ2 - δ1) * z) ^ 2 = (δ2 - δ1) ^ 2 * z ^ 2 := by
      intro z; rw [mul_assoc, mul_pow, hσ, one_mul, mul_pow]
    rw [q] at s1 s2
    have p1 := sq_nonneg A1
    have p2 := sq_nonneg A2
    linarith

/-- Near `(lam, phi)` the kernel answers; there `u`, the image of the parallel, and `v`, that of the meridian, both for one
unit of length on the unit sphere, are such that `v` is the quarter turn of `u` up to `ε |u|`, and `|u|` is `k0` up to
`ε k0`. -/
def NearConformal {ε' : Type} (f : ℝ → ℝ → Except ε' (ℝ × ℝ)) (lam phi k0 ε : ℝ) : Prop :=
  0 < k0 ∧ ∃ X Y : ℝ → ℝ → ℝ, (∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok (X z.1 z.2, Y z.1 z.2)) ∧
    ∃ ux uy vx vy k : ℝ,
      HasDerivAt (fun l => X l phi) ux lam ∧ HasDerivAt (fun l => Y l phi) uy lam ∧
      HasDerivAt (fun p => X lam p) vx phi ∧ HasDerivAt (fun p => Y lam p) vy phi ∧
      |k - k0| ≤ ε * k0 ∧ (ux / cos phi) ^ 2 + (uy / cos phi) ^ 2 = k ^ 2 ∧
      (vx + uy / cos phi) ^ 2 + (vy - ux / cos phi) ^ 2 ≤ (ε * k) ^ 2

theorem x2_ell_amp {u s w : ℝ} (hw : 0 < w) (h : w ^ 2 = 1 - u ^ 2 - s ^ 2) : ∃ δ, |δ| ≤ 38 / 10000000 ∧
    ∀ (U S : ℝ → ℝ) (t U' S' : ℝ), U t = u → S t = s → HasDerivAt U U' t → HasDerivAt S S' t →
      HasDerivAt (fun x => ell (amp (U x) (S x))) ((1 + δ) * rate u s U' S') t := by
  obtain ⟨δ, h1, h2⟩ := x2_ell_slope (x2_amp_range hw h).1.le
  refine ⟨δ, h1, fun U S t U' S' eU eS dU dS => ?_⟩
  subst eU eS
  refine (h2.comp t (x2_amp_deriv dU dS hw h)).congr_deriv ?_
  have : 0 < √(1 - 1 / 2 * sin (amp (U t) (S t)) ^ 2) :=
    sqrt_pos.mpr (by nlinarith [sin_sq_le_one (amp (U t) (S t))])
  generalize √(1 - 1 / 2 * sin (amp (U t) (S t)) ^ 2) = q at *
  field_simp

theorem x2_gk {g k K : ℝ} (hK : 0 < K) (g0 : 1 - 1 / 10000000 ≤ g) (g1 : g ≤ 1) (h : |k - K| ≤ 9 / 1000000 * K) :
    |g * k - K| ≤ 1 / 100000 * K := by
  obtain ⟨a1, a2⟩ := abs_le.mp h
  have k0 : 0 ≤ k := by linarith
  have b1 := mul_le_mul_of_nonneg_right g0 k0
  have b2 := mul_le_mul_of_nonneg_right g1 k0
  rw [abs_le]
  constructor <;> linarith

/-- From a map of the sphere to the hemisphere that keeps (`σ = 1`) or mirrors (`σ = -1`) angles, to the square. -/
theorem x2_square {ε' : Type} {f : ℝ → ℝ → Except ε' (ℝ × ℝ)} {u s : ℝ → ℝ → ℝ}
    {lam phi w ρ σ c d g x0 y0 ul sl up sp K : ℝ} (hc : 0 < cos phi) (hw : 0 < w)
    (h : w ^ 2 = 1 - u lam phi ^ 2 - s lam phi ^ 2) (r0 : 0 < ρ) (r1 : ρ ≤ 1)
    (hη : 2 * (1 - ρ ^ 2) ≤ 1 / 10000000 * w ^ 4) (hσ : σ ^ 2 = 1) (hg : c ^ 2 + d ^ 2 = g ^ 2)
    (g0 : 1 - 1 / 10000000 ≤ g) (g1 : g ≤ 1) (hul : HasDerivAt (fun l => u l phi) ul lam)
    (hsl : HasDerivAt (fun l => s l phi) sl lam) (hup : HasDerivAt (fun p => u lam p) up phi)
    (hsp : HasDerivAt (fun p => s lam p) sp phi)
    (e1 : up = σ * (-(u lam phi * s lam phi * (ul / cos phi) + (1 - u lam phi ^ 2) * (sl / cos phi)) / w))
    (e2 : sp = σ * (((1 - s lam phi ^ 2) * (ul / cos phi) + u lam phi * s lam phi * (sl / cos phi)) / w)) (hK : 0 < K)
    (e3 : ((ul / cos phi) ^ 2 + (sl / cos phi) ^ 2 +
      ((u lam phi * (ul / cos phi) + s lam phi * (sl / cos phi)) / w) ^ 2) / rr (u lam phi) (s lam phi) = K ^ 2)
    (hf : ∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok
      (x0 + (c * ell (amp (ρ * u z.1 z.2) (ρ * s z.1 z.2)) - σ * d * ell (amp (ρ * s z.1 z.2) (ρ * u z.1 z.2))),
       y0 + (d * ell (amp (ρ * u z.1 z.2) (ρ * s z.1 z.2)) + σ * c * ell (amp (ρ * s z.1 z.2) (ρ * u z.1 z.2))))) :
    NearConformal f lam phi K (1 / 100000) := by
  obtain ⟨a, ha⟩ : ∃ a, a = ul / cos phi := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = sl / cos phi := ⟨_, rfl⟩
  have ha' : ρ * ul = cos phi * (ρ * a) := by rw [ha]; field_simp
  have hb' : ρ * sl = cos phi * (ρ * b) := by rw [hb]; field_simp
  rw [← ha, ← hb] at e1 e2 e3
  have q0 : 0 < 1 - (ρ * u lam phi) ^ 2 - (ρ * s lam phi) ^ 2 := by
    have : ρ ^ 2 ≤ 1 := pow_le_one₀ r0.le r1
    linarith [mul_nonneg (sub_nonneg.mpr this) (add_nonneg (sq_nonneg (u lam phi)) (sq_nonneg (s lam phi))), sq_pos_of_pos hw]
  have p' := sqrt_pos.mpr q0
  have h' := sq_sqrt q0.le
  obtain ⟨δ1, d1, D1⟩ := x2_ell_amp p' h'
  obtain ⟨δ2, d2, D2⟩ := x2_ell_amp (u := ρ * s lam phi) (s := ρ * u lam phi) p' (h'.trans (by ring))
  obtain ⟨N1, N2⟩ := x2_shrunk a b hw h r0 r1 (by norm_num) (by norm_num) hη hσ
  rw [e3] at N2
  obtain ⟨k, k1, k2, k3⟩ := x2_factors hσ d1 d2 hK N1 N2
  rw [← e1, ← e2] at k3
  have L1 := D1 _ _ lam _ _ rfl rfl (hul.const_mul ρ) (hsl.const_mul ρ)
  have L2 := D2 _ _ lam _ _ rfl rfl (hsl.const_mul ρ) (hul.const_mul ρ)
  have P1 := D1 _ _ phi _ _ rfl rfl (hup.const_mul ρ) (hsp.const_mul ρ)
  have P2 := D2 _ _ phi _ _ rfl rfl (hsp.const_mul ρ) (hup.const_mul ρ)
  rw [ha', hb', x2_rate_smul] at L1 L2
  refine ⟨hK, fun l p => x0 + (c * ell (amp (ρ * u l p) (ρ * s l p)) - σ * d * ell (amp (ρ * s l p) (ρ * u l p))),
    fun l p => y0 + (d * ell (amp (ρ * u l p) (ρ * s l p)) + σ * c * ell (amp (ρ * s l p) (ρ * u l p))), hf, _, _, _, _, g * k, ((L1.const_mul c).fun_sub (L2.const_mul (σ * d))).const_add x0,
    ((L1.const_mul d).fun_add (L2.const_mul (σ * c))).const_add y0,
    ((P1.const_mul c).fun_sub (P2.const_mul (σ * d))).const_add x0,
    ((P1.const_mul d).fun_add (P2.const_mul (σ * c))).const_add y0, ?_, ?_, ?_⟩
  · exact x2_gk hK g0 g1 k1
  all_goals
    generalize rate (ρ * u lam phi) (ρ * s lam phi) (ρ * a) (ρ * b) = A1 at *
    generalize rate (ρ * s lam phi) (ρ * u lam phi) (ρ * b) (ρ * a) = A2 at *
    generalize rate (ρ * u lam phi) (ρ * s lam phi) (ρ * up) (ρ * sp) = B1 at *
    generalize rate (ρ * s lam phi) (ρ * u lam phi) (ρ * sp) (ρ * up) = B2 at *
    generalize cos phi = C at *
  · have z1 : (c * ((1 + δ1) * (C * A1)) - σ * d * ((1 + δ2) * (C * A2))) / C =
        c * ((1 + δ1) * A1) - σ * d * ((1 + δ2) * A2) := by field_simp
    have z2 : (d * ((1 + δ1) * (C * A1)) + σ * c * ((1 + δ2) * (C * A2))) / C =
        d * ((1 + δ1) * A1) + σ * c * ((1 + δ2) * A2) := by field_simp
    rw [z1, z2, mul_pow, ← k2, ← hg]
    linear_combination (c ^ 2 + d ^ 2) * ((1 + δ2) * A2) ^ 2 * hσ
  · have z1 : (c * ((1 + δ1) * (C * A1)) - σ * d * ((1 + δ2) * (C * A2))) / C =
        c * ((1 + δ1) * A1) - σ * d * ((1 + δ2) * A2) := by field_simp
    have z2 : (d * ((1 + δ1) * (C * A1)) + σ * c * ((1 + δ2) * (C * A2))) / C =
        d * ((1 + δ1) * A1) + σ * c * ((1 + δ2) * A2) := by field_simp
    rw [z1, z2, show 1 / 100000 * (g * k) = g * (1 / 100000 * k) by ring, mul_pow g, ← hg]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left k3 (by positivity))
    have z3 : c * ((1 + δ1) * B1) - σ * d * ((1 + δ2) * B2) + (d * ((1 + δ1) * A1) + σ * c * ((1 + δ2) * A2)) =
        c * ((1 + δ1) * B1 + σ * ((1 + δ2) * A2)) - σ * d * ((1 + δ2) * B2 - σ * ((1 + δ1) * A1)) := by
      linear_combination (-(d * ((1 + δ1) * A1))) * hσ
    have z4 : d * ((1 + δ1) * B1) + σ * c * ((1 + δ2) * B2) - (c * ((1 + δ1) * A1) - σ * d * ((1 + δ2) * A2)) =
        d * ((1 + δ1) * B1 + σ * ((1 + δ2) * A2)) + σ * c * ((1 + δ2) * B2 - σ * ((1 + δ1) * A1)) := by
      linear_combination (c * ((1 + δ1) * A1)) * hσ
    rw [z3, z4]
    linear_combination (c ^ 2 + d ^ 2) * ((1 + δ2) * B2 - σ * ((1 + δ1) * A1)) ^ 2 * hσ

/-! ## The arcs of the source -/

theorem x2_ell_guyou (φ : ℝ) : Gen.projections.guyou.ell_int_5 φ = ell φ := rfl

theorem x2_arcs {U S w : ℝ} (hw : 0 < w) (h : w ^ 2 = 1 - U ^ 2 - S ^ 2) :
    cos (arccos ((U - S) / √2) + arccos ((U + S) / √2)) = tt U S - rr U S ∧
    cos (arccos ((U - S) / √2) - arccos ((U + S) / √2)) = tt U S + rr U S ∧
    |(U - S) / √2| ≤ 1 ∧ |(U + S) / √2| ≤ 1 := by
  have h2 := sq_sqrt (zero_le_two (α := ℝ))
  have a : ((U - S) / √2) ^ 2 = (U - S) ^ 2 / 2 := by rw [div_pow, h2]
  have b : ((U + S) / √2) ^ 2 = (U + S) ^ 2 / 2 := by rw [div_pow, h2]
  have p : (U - S) / √2 * ((U + S) / √2) = tt U S := by
    rw [div_mul_div_comm, mul_self_sqrt zero_le_two]; unfold tt; ring
  have a1 : ((U - S) / √2) ^ 2 ≤ 1 := by rw [a]; nlinarith [sq_nonneg (U + S), sq_pos_of_pos hw]
  have b1 : ((U + S) / √2) ^ 2 ≤ 1 := by rw [b]; nlinarith [sq_nonneg (U - S), sq_pos_of_pos hw]
  have a2 := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp a1)
  have b2 := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp b1)
  have q : √(1 - ((U - S) / √2) ^ 2) * √(1 - ((U + S) / √2) ^ 2) = rr U S := by
    rw [← sqrt_mul (by linarith), a, b]; unfold rr tt; congr 1; ring
  refine ⟨?_, ?_, abs_le.mpr a2, abs_le.mpr b2⟩
  · rw [cos_add, cos_arccos a2.1 a2.2, cos_arccos b2.1 b2.2, sin_arccos, sin_arccos, p, q]
  · rw [cos_sub, cos_arccos a2.1 a2.2, cos_arccos b2.1 b2.2, sin_arccos, sin_arccos, p, q]

theorem x2_signed {U S w v : ℝ} (hw : 0 < w) (h : w ^ 2 = 1 - U ^ 2 - S ^ 2) (hv : v = 1 + tt U S - rr U S) {p : Prop}
    [Decidable p] (hp : p ↔ U < 0) : (if p then -arcsin √v else arcsin √v) = amp U S := by
  have a := x2_amp_sin hw h
  obtain ⟨r2, r0, m, q, t⟩ := x2_rr hw h
  have q : 0 < √(1 + tt U S + rr U S) := sqrt_pos.mpr (by linarith [(abs_le.mp t).1])
  have e : √v = |√2 * U / √(1 + tt U S + rr U S)| := by rw [hv, ← a, sqrt_sq_eq_abs]
  unfold amp
  rw [e]
  by_cases u : U < 0
  · rw [ite_eq_left (hp.mpr u), abs_of_neg (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) u) q), arcsin_neg,
      neg_neg]
  · rw [ite_eq_right (fun k => u (hp.mp k)), abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (not_lt.mp u)) q.le)]

/-- Twice the square of the constant `RSQRT2`: a hair under 1. -/
noncomputable def shr : ℝ := √2 * 0.7071067811865475244008443620

theorem x2_shr : 0 < shr ∧ shr ≤ 1 ∧ 2 * (1 - shr ^ 2) ≤ 1 / 10000000 * (1 / 100000) ^ 4 ∧ 1 - 1 / 10000000 ≤ shr := by
  have e : shr ^ 2 = 2 * 0.7071067811865475244008443620 ^ 2 := by unfold shr; rw [mul_pow, sq_sqrt zero_le_two]
  have p : 0 < shr := by unfold shr; positivity
  refine ⟨p, ?_, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ zero_le_one
    rw [e]; norm_num
  · rw [e]; norm_num
  · refine le_of_sq_le_sq ?_ p.le
    rw [e]; norm_num

theorem x2_shr_arc (x : ℝ) : x * 0.7071067811865475244008443620 = shr * x / √2 := by
  have : √2 ≠ 0 := by positivity
  unfold shr; field_simp

/-- The point of the disk after the shrink is still inside it. -/
theorem x2_inside {u s w ρ : ℝ} (hw : 0 < w) (h : w ^ 2 = 1 - u ^ 2 - s ^ 2) (r0 : 0 < ρ) (r1 : ρ ≤ 1) :
    0 < √(1 - (ρ * u) ^ 2 - (ρ * s) ^ 2) ∧
      √(1 - (ρ * u) ^ 2 - (ρ * s) ^ 2) ^ 2 = 1 - (ρ * u) ^ 2 - (ρ * s) ^ 2 := by
  have : 0 < 1 - (ρ * u) ^ 2 - (ρ * s) ^ 2 := by
    have : ρ ^ 2 ≤ 1 := pow_le_one₀ r0.le r1
    linarith [mul_nonneg (sub_nonneg.mpr this) (add_nonneg (sq_nonneg u) (sq_nonneg s)), sq_pos_of_pos hw]
  exact ⟨sqrt_pos.mpr this, sq_sqrt this.le⟩

theorem x2_neg {r x : ℝ} (h : 0 < r) : r * x < 0 ↔ x < 0 :=
  ⟨fun k => by by_contra q; exact absurd (mul_nonneg h.le (not_lt.mp q)) (not_le.mpr k), fun k => mul_neg_of_pos_of_neg h k⟩

theorem x2_sin_neg {x : ℝ} (h : |x| < π) : x < 0 ↔ sin x < 0 :=
  ⟨fun k => sin_neg_of_neg_of_neg_pi_lt k (abs_lt.mp h).1, fun k => by
    by_contra q
    exact absurd (sin_nonneg_of_nonneg_of_le_pi (not_lt.mp q) (abs_lt.mp h).2.le) (not_le.mpr k)⟩

/-- The last stage of the three kernels. -/
theorem x2_stage {U S w : ℝ} (hw : 0 < w) (h : w ^ 2 = 1 - U ^ 2 - S ^ 2) :
    1 + (if tt U S - rr U S < 0 then tt U S - rr U S else 0) = 1 + tt U S - rr U S ∧
    |1 - (if 0 < tt U S + rr U S then tt U S + rr U S else 0)| = 1 + tt S U - rr S U ∧
    |√(1 + tt U S - rr U S)| ≤ 1 ∧ |√(1 + tt S U - rr S U)| ≤ 1 := by
  obtain ⟨r2, r0, m, q, t⟩ := x2_rr hw h
  have n1 := sq_nonneg (√2 * U / √(1 + tt U S + rr U S))
  have n2 := sq_nonneg (√2 * S / √(1 + tt S U + rr S U))
  have h' : w ^ 2 = 1 - S ^ 2 - U ^ 2 := by linarith
  rw [x2_amp_sin hw h] at n1
  rw [x2_amp_sin hw h'] at n2
  rw [x2_tt_swap U S, x2_rr_swap U S] at n2 ⊢
  rw [ite_eq_left (by linarith), ite_eq_left (show 0 < tt U S + rr U S by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (sqrt_nonneg _)]
  exact ⟨by ring, by ring, sqrt_le_one.mpr (by linarith), sqrt_le_one.mpr (by linarith)⟩

/-! ## `guyou` -/

open Gen.projections.guyou in
theorem x2_guyou_form {lam phi : ℝ} (hl : |lam| < π / 2) (hp : |phi| < π / 2 - 1.0e-9) :
    Guyou.forward ⟨⟩ lam phi = .ok
      (ell (amp (shr * (cos phi * sin lam)) (shr * sin phi)), ell (amp (shr * sin phi) (shr * (cos phi * sin lam)))) := by
  have hp' : |phi| < π / 2 := by linarith [(by norm_num : (0 : ℝ) < 1.0e-9)]
  have cp := cos_pos' hp'
  have cl := cos_pos' hl
  obtain ⟨p, p2⟩ := x2_inside (u := cos phi * sin lam) (s := sin phi) (w := cos phi * cos lam) (by positivity)
    (by linear_combination (cos phi ^ 2) * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq phi) x2_shr.1 x2_shr.2.1
  obtain ⟨a1, a2, a3, a4⟩ := x2_arcs p p2
  obtain ⟨b1, b2, b3, b4⟩ := x2_stage p p2
  have s1 := x2_signed (p := lam < 0) (U := shr * (cos phi * sin lam)) (S := shr * sin phi) p p2 rfl (by
    rw [x2_neg x2_shr.1, x2_neg cp]; exact x2_sin_neg (by linarith [pi_pos]))
  have s2 := x2_signed (p := phi < 0) (U := shr * sin phi) (S := shr * (cos phi * sin lam)) p (p2.trans (by ring)) rfl (by
    rw [x2_neg x2_shr.1]; exact x2_sin_neg (by linarith [pi_pos]))
  rw [← mul_sub, ← x2_shr_arc] at a1 a2 a3
  rw [← mul_add, ← x2_shr_arc] at a1 a2 a4
  have c1 : ¬ |lam| - 1.0e-9 > π / 2 := by linarith [(by norm_num : (0 : ℝ) < 1.0e-9)]
  have c2 : ¬ |(|phi| - π / 2)| < 1.0e-9 := by rw [abs_of_neg (by linarith)]; linarith
  have z0 : (0.0 : ℝ) = 0 := by norm_num
  have z1 : (1.0 : ℝ) = 1 := by norm_num
  unfold Guyou.forward TOL RSQRT2 acos_proj asin_proj
  simp only [num_abs, num_sin, num_cos, num_sqrt, fracPi2_real, z0, z1, ite_eq_right c1, ite_eq_right c2]
  rw [LotA.aacos_ok (a3.trans (by norm_num)), LotA.aacos_ok (a4.trans (by norm_num))]
  simp only [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, a1, a2, b1, b2]
  rw [LotA.aasin_ok (b3.trans (by norm_num)), LotA.aasin_ok (b4.trans (by norm_num))]
  simp only [decide_eq_true_eq, x2_ell_guyou]
  rw [← s1, ← s2]
  by_cases h1 : lam < 0 <;> by_cases h2 : phi < 0 <;> simp only [h1, h2, ite_true, ite_false]

/-- The hemisphere drawn by the longitude `κ lam` and a latitude of sine `Z` and cosine `R`, its disk turned by the angle of
cosine `C` and sine `D`. -/
theorem x2_azimuth {ε' : Type} {f : ℝ → ℝ → Except ε' (ℝ × ℝ)} {R Z : ℝ → ℝ} {κ C D lam phi ρ c d g : ℝ}
    (hc : 0 < cos phi) (hκ : 0 < κ) (hCD : C ^ 2 + D ^ 2 = 1) (hR : 0 < R phi) (hRZ : R phi ^ 2 + Z phi ^ 2 = 1)
    (dR : HasDerivAt R (-κ * Z phi * R phi / cos phi) phi) (dZ : HasDerivAt Z (κ * R phi ^ 2 / cos phi) phi)
    (hw : 0 < cos (κ * lam)) (r0 : 0 < ρ) (r1 : ρ ≤ 1)
    (hη : 2 * (1 - ρ ^ 2) ≤ 1 / 10000000 * (R phi * cos (κ * lam)) ^ 4) (hg : c ^ 2 + d ^ 2 = g ^ 2)
    (g0 : 1 - 1 / 10000000 ≤ g) (g1 : g ≤ 1)
    (hf : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), f z.1 z.2 = .ok
      (c * ell (amp (ρ * (C * (R z.2 * sin (κ * z.1)) + D * Z z.2)) (ρ * (C * Z z.2 - D * (R z.2 * sin (κ * z.1))))) -
        d * ell (amp (ρ * (C * Z z.2 - D * (R z.2 * sin (κ * z.1)))) (ρ * (C * (R z.2 * sin (κ * z.1)) + D * Z z.2))),
       d * ell (amp (ρ * (C * (R z.2 * sin (κ * z.1)) + D * Z z.2)) (ρ * (C * Z z.2 - D * (R z.2 * sin (κ * z.1))))) +
        c * ell (amp (ρ * (C * Z z.2 - D * (R z.2 * sin (κ * z.1)))) (ρ * (C * (R z.2 * sin (κ * z.1)) + D * Z z.2))))) :
    NearConformal f lam phi (κ * R phi / cos phi / √(rr (C * (R phi * sin (κ * lam)) + D * Z phi)
      (C * Z phi - D * (R phi * sin (κ * lam))))) (1 / 100000) := by
  have ds : HasDerivAt (fun l => sin (κ * l)) (κ * cos (κ * lam)) lam :=
    (((hasDerivAt_id lam).const_mul κ).sin).congr_deriv (by simp only [id]; ring)
  have sc := sin_sq_add_cos_sq (κ * lam)
  have w0 : 0 < R phi * cos (κ * lam) := mul_pos hR hw
  have hh : (R phi * cos (κ * lam)) ^ 2 = 1 - (C * (R phi * sin (κ * lam)) + D * Z phi) ^ 2 -
      (C * Z phi - D * (R phi * sin (κ * lam))) ^ 2 := by
    linear_combination R phi ^ 2 * sc - (R phi ^ 2 * sin (κ * lam) ^ 2 + Z phi ^ 2) * (1 - hCD) + hRZ
  obtain ⟨-, rp, -⟩ := x2_rr w0 hh
  refine x2_square (u := fun l p => C * (R p * sin (κ * l)) + D * Z p) (s := fun l p => C * Z p - D * (R p * sin (κ * l)))
    (w := R phi * cos (κ * lam)) (ρ := ρ) (σ := 1) (c := c) (d := d) (g := g) (x0 := 0) (y0 := 0)
    hc w0 hh r0 r1 hη (one_pow 2) hg g0 g1 (((ds.const_mul (R phi)).const_mul C).add_const _)
    (((ds.const_mul (R phi)).const_mul D).const_sub _) (((dR.mul_const _).const_mul C).fun_add (dZ.const_mul D))
    ((dZ.const_mul C).fun_sub ((dR.mul_const _).const_mul D)) ?_ ?_ (by positivity) ?_ ?_
  · obtain ⟨P, hP⟩ : ∃ P, P = R phi * sin (κ * lam) := ⟨_, rfl⟩
    obtain ⟨w, hw'⟩ : ∃ w, w = R phi * cos (κ * lam) := ⟨_, rfl⟩
    rw [show R phi * (κ * cos (κ * lam)) = κ * w by rw [hw']; ring,
      show -κ * Z phi * R phi / cos phi * sin (κ * lam) = -κ * Z phi * P / cos phi by rw [hP]; ring]
    simp only [← hP, ← hw'] at w0 ⊢
    rw [show ∀ u s : ℝ, 1 * (-(u * s * (C * (κ * w) / cos phi) + (1 - u ^ 2) * (-(D * (κ * w)) / cos phi)) / w) =
      κ / cos phi * (D * (1 - u ^ 2) - C * u * s) by intro u s; field_simp; ring]
    linear_combination κ / cos phi * (D * hRZ + (C * P + D * Z phi) * Z phi * hCD)
  · obtain ⟨P, hP⟩ : ∃ P, P = R phi * sin (κ * lam) := ⟨_, rfl⟩
    obtain ⟨w, hw'⟩ : ∃ w, w = R phi * cos (κ * lam) := ⟨_, rfl⟩
    rw [show R phi * (κ * cos (κ * lam)) = κ * w by rw [hw']; ring,
      show -κ * Z phi * R phi / cos phi * sin (κ * lam) = -κ * Z phi * P / cos phi by rw [hP]; ring]
    simp only [← hP, ← hw'] at w0 ⊢
    rw [show ∀ u s : ℝ, 1 * (((1 - s ^ 2) * (C * (κ * w) / cos phi) + u * s * (-(D * (κ * w)) / cos phi)) / w) =
      κ / cos phi * (C * (1 - s ^ 2) - D * u * s) by intro u s; field_simp; ring]
    linear_combination κ / cos phi * (C * hRZ + (C * Z phi - D * P) * Z phi * hCD)
  · obtain ⟨P, hP⟩ : ∃ P, P = R phi * sin (κ * lam) := ⟨_, rfl⟩
    obtain ⟨w, hw'⟩ : ∃ w, w = R phi * cos (κ * lam) := ⟨_, rfl⟩
    have e : w ^ 2 + P ^ 2 = R phi ^ 2 := by rw [hP, hw']; linear_combination R phi ^ 2 * sc
    rw [show R phi * (κ * cos (κ * lam)) = κ * w by rw [hw']; ring]
    simp only [← hP, ← hw'] at w0 rp ⊢
    rw [div_pow (κ * R phi / cos phi), sq_sqrt rp.le]
    congr 1
    rw [show (C * P + D * Z phi) * (C * (κ * w) / cos phi) + (C * Z phi - D * P) * (-(D * (κ * w)) / cos phi) =
      w * (κ * P / cos phi * (C ^ 2 + D ^ 2)) by ring, mul_div_cancel_left₀ _ w0.ne', hCD]
    linear_combination (κ / cos phi) ^ 2 * (w ^ 2 * hCD + e)
  · filter_upwards [hf] with z hz
    rw [hz]
    simp only [zero_add, one_mul]

open Gen.projections.guyou in
/-- **Guyou's hemisphere in a square is conformal**, to `1e-5` and up to `1e-5` rad of the edge: the image of the meridian is
the quarter turn of that of the parallel, one scale on both, `(cos² phi cos² lam + (cos² phi sin² lam - sin² phi)² / 4)^(-1/4)`. -/
theorem x2_guyou_conformal {lam phi : ℝ} (hl : |lam| < π / 2) (hp : |phi| < π / 2 - 1.0e-9)
    (hw : 1 / 100000 ≤ cos phi * cos lam) :
    NearConformal (Guyou.forward ⟨⟩) lam phi (1 / √√((cos phi * cos lam) ^ 2 + ((cos phi * sin lam) ^ 2 - sin phi ^ 2) ^ 2 / 4))
      (1 / 100000) := by
  have hc := cos_pos' (hp.trans (by linarith [(by norm_num : (0 : ℝ) < 1.0e-9)]))
  have hd := cos_pos' hl
  have e : √((cos phi * cos lam) ^ 2 + ((cos phi * sin lam) ^ 2 - sin phi ^ 2) ^ 2 / 4) =
      rr (1 * (cos phi * sin (1 * lam)) + 0 * sin phi) (1 * sin phi - 0 * (cos phi * sin (1 * lam))) := by
    unfold rr tt
    congr 1
    simp only [one_mul, zero_mul, add_zero, sub_zero]
    linear_combination cos phi ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq phi
  rw [e, show (1 : ℝ) = 1 * cos phi / cos phi by field_simp]
  have h := x2_azimuth (f := Guyou.forward ⟨⟩) (R := cos) (Z := sin) (κ := 1) (C := 1) (D := 0) (lam := lam) (phi := phi) (ρ := shr)
    (c := 1) (d := 0) (g := 1) hc one_pos (by norm_num) hc (by linarith [sin_sq_add_cos_sq phi])
    ((hasDerivAt_cos phi).congr_deriv (by field_simp)) ((hasDerivAt_sin phi).congr_deriv (by field_simp))
    (by rwa [one_mul]) x2_shr.1 x2_shr.2.1 (x2_shr.2.2.1.trans (by rw [one_mul]; gcongr)) (by norm_num) (by norm_num) le_rfl ?_
  · simpa only [one_mul, mul_one, div_self hc.ne'] using h
  · have o1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), |z.1| < π / 2 := (continuous_fst.abs.isOpen_preimage _ isOpen_Iio).mem_nhds hl
    have o2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), |z.2| < π / 2 - 1.0e-9 :=
      (continuous_snd.abs.isOpen_preimage _ isOpen_Iio).mem_nhds hp
    filter_upwards [o1, o2] with z h1 h2
    rw [x2_guyou_form h1 h2]
    simp only [one_mul, zero_mul, add_zero, sub_zero, zero_add]

/-! ## `adams_hemi`, `adams_ws1`, `adams_ws2` -/

namespace A
open Gen.projections.adams

theorem x2_aacos (v : ℝ) : aacos v = ⟨arccos v, decide (|v| > 1.00000000000001)⟩ := by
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

theorem x2_aasin (v : ℝ) : aasin v = ⟨arcsin v, decide (|v| > 1.00000000000001)⟩ := by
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

theorem x2_cpp_max (a b : ℝ) : cpp_max a b = max a b := by
  unfold cpp_max
  split
  · next h => rw [max_eq_right (le_of_lt h)]
  · next h => rw [max_eq_left (not_lt.mp h)]

theorem x2_cpp_min (a b : ℝ) : cpp_min a b = min a b := by
  unfold cpp_min
  split
  · next h => rw [min_eq_right (le_of_lt h)]
  · next h => rw [min_eq_left (not_lt.mp h)]

/-! ## The last stage, shared by the three modes -/

noncomputable def ampA (c : ℝ) : ℝ := arcsin √(1 + min 0 c)
noncomputable def bmpA (c : ℝ) : ℝ := arcsin √|1 - max 0 c|

theorem x2_sqrt_flag {v : ℝ} (h : v ≤ 1) : decide (|√v| > 1.00000000000001) = false := by
  rw [decide_eq_false_iff_not, abs_of_nonneg (sqrt_nonneg v), not_lt]
  exact (sqrt_le_one.mpr h).trans (by norm_num)

theorem x2_amp_flag (c : ℝ) : decide (|√(1 + min 0 c)| > 1.00000000000001) = false :=
  x2_sqrt_flag (by linarith [min_le_left 0 c])

theorem x2_bmp_flag {c : ℝ} (hc : |c| ≤ 1) : decide (|(√|1 - max 0 c|)| > 1.00000000000001) = false := by
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  refine x2_sqrt_flag (abs_le.mpr ⟨?_, ?_⟩)
  · linarith [max_le (zero_le_one) h2]
  · linarith [le_max_left 0 c]

noncomputable def stage (rot : Bool) (a b : ℝ) (nm nn out : Bool) : Raw ℝ :=
  let X := ell_int_5 (if nm then -ampA (cos (a + b)) else ampA (cos (a + b)))
  let Y := ell_int_5 (if nn then -bmpA (cos (a - b)) else bmpA (cos (a - b)))
  ⟨if rot then (RSQRT2 : ℝ) * (X - Y) else X, if rot then (RSQRT2 : ℝ) * (X + Y) else Y, out⟩

theorem x2_half : (0.5 : ℝ) = 1 / 2 := by norm_num
theorem x2_zero : (0.0 : ℝ) = 0 := by norm_num
theorem x2_one : (1.0 : ℝ) = 1 := by norm_num

noncomputable def far (v : ℝ) : Bool := decide (|v| > 1.00000000000001)

theorem x2_ws1_form (lam phi : ℝ) : adams_forward .Ws1 lam phi = .ok
    (let sp := tan (1 / 2 * phi)
     let b := cos (arcsin sp) * sin (1 / 2 * lam)
     let p := (b - sp) * RSQRT2
     let q := (b + sp) * RSQRT2
     stage false (arccos p) (arccos q) (decide (lam < 0)) (decide (phi < 0)) (far sp || far p || far q)) := by
  unfold adams_forward take
  simp only [x2_aasin, x2_aacos, x2_cpp_max, x2_cpp_min, Id.run, x2_half, x2_zero, x2_one, num_tan, num_cos, num_sin, num_sqrt,
    num_abs, Pure.pure, Bind.bind, Except.bind, Except.pure, Bool.false_or, Bool.false_eq_true, ite_false, x2_amp_flag, x2_bmp_flag (abs_cos_le_one _), Bool.or_false]
  unfold stage ampA bmpA far
  by_cases h1 : lam < 0 <;> by_cases h2 : phi < 0 <;> simp [h1, h2]

theorem x2_ws2_form (lam phi : ℝ) : adams_forward .Ws2 lam phi = .ok
    (let sp := tan (1 / 2 * phi)
     let a := cos (arcsin sp) * sin (1 / 2 * lam)
     stage true (arccos a) (arccos sp) (decide (sp + a < 0)) (decide (sp - a < 0)) (far sp || far sp || far a)) := by
  unfold adams_forward take
  simp only [x2_aasin, x2_aacos, x2_cpp_max, x2_cpp_min, Id.run, x2_half, x2_zero, x2_one, num_tan, num_cos, num_sin, num_sqrt,
    num_abs, Pure.pure, Bind.bind, Except.bind, Except.pure, Bool.false_or, Bool.false_eq_true, ite_false, x2_amp_flag, x2_bmp_flag (abs_cos_le_one _), Bool.or_false]
  unfold stage ampA bmpA far
  generalize cos (arcsin (tan (1 / 2 * phi))) * sin (1 / 2 * lam) = a
  generalize tan (1 / 2 * phi) = sp
  by_cases h1 : sp + a < 0 <;> by_cases h2 : sp - a < 0 <;> simp [h1, h2]

theorem x2_hemi_form (lam phi : ℝ) (h : |lam| ≤ π / 2 + 1.0e-9) : adams_forward .Hemi lam phi = .ok
    (let a := cos phi * sin lam
     stage true (arccos a) (π / 2 - phi) (decide (sin phi + a < 0)) (decide (sin phi - a < 0)) (far a)) := by
  unfold adams_forward take TOL
  have h' : ¬ |lam| - 1.0e-9 > π / 2 := by intro h2; linarith
  simp only [x2_aasin, x2_aacos, x2_cpp_max, x2_cpp_min, Id.run, x2_half, x2_zero, x2_one, num_tan, num_cos, num_sin, num_sqrt,
    num_abs, fracPi2_real, Pure.pure, Bind.bind, Except.bind, Except.pure, Bool.false_or, Bool.false_eq_true, ite_false, x2_amp_flag, x2_bmp_flag (abs_cos_le_one _), Bool.or_false, h']
  unfold stage ampA bmpA far
  generalize cos phi * sin lam = a
  by_cases h1 : sin phi + a < 0 <;> by_cases h2 : sin phi - a < 0 <;> simp [h1, h2]

theorem x2_stage_draw {U S w : ℝ} (hw : 0 < w) (h : w ^ 2 = 1 - U ^ 2 - S ^ 2) (rot nm nn out : Bool)
    (hm : nm = true ↔ U < 0) (hn : nn = true ↔ S < 0) :
    stage rot (arccos ((U - S) / √2)) (arccos ((U + S) / √2)) nm nn out =
      ⟨if rot then (RSQRT2 : ℝ) * (ell (amp U S) - ell (amp S U)) else ell (amp U S),
       if rot then (RSQRT2 : ℝ) * (ell (amp U S) + ell (amp S U)) else ell (amp S U), out⟩ := by
  obtain ⟨a1, a2, -, -⟩ := x2_arcs hw h
  obtain ⟨r2, r0, m, q, t⟩ := x2_rr hw h
  obtain ⟨-, b2, -, -⟩ := x2_stage hw h
  have q' : 0 < tt U S + rr U S := by linarith
  rw [ite_eq_left q'] at b2
  unfold stage ampA bmpA
  rw [a1, a2, min_eq_right (by linarith), max_eq_right q'.le, b2, show 1 + (tt U S - rr U S) = 1 + tt U S - rr U S by ring,
    x2_signed hw h rfl hm, x2_signed hw (h.trans (by ring)) rfl hn]
  rfl

theorem x2_far {v : ℝ} (h : |v| ≤ 1) : far v = false := by
  unfold far
  rw [decide_eq_false_iff_not, not_lt]
  exact h.trans (by norm_num)

theorem x2_half_lat {phi : ℝ} (hp : |phi| < π / 2) : |tan (1 / 2 * phi)| < 1 ∧
    cos phi = (1 - tan (1 / 2 * phi) ^ 2) / (1 + tan (1 / 2 * phi) ^ 2) ∧ 0 < √(1 - tan (1 / 2 * phi) ^ 2) := by
  have c := cos_pos' (φ := 1 / 2 * phi) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [abs_nonneg phi])
  have e : cos phi = 2 * cos (1 / 2 * phi) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
  have f : cos phi = (1 - tan (1 / 2 * phi) ^ 2) / (1 + tan (1 / 2 * phi) ^ 2) := by
    rw [e, show tan (1 / 2 * phi) ^ 2 = 1 / cos (1 / 2 * phi) ^ 2 - 1 by
      rw [tan_eq_sin_div_cos, div_pow, sin_sq, sub_div, div_self (pow_ne_zero 2 c.ne')]]
    generalize cos (1 / 2 * phi) = C at *
    field_simp
    ring
  have k := cos_pos' hp
  have g : 0 < 1 - tan (1 / 2 * phi) ^ 2 := by
    rw [f] at k
    exact (div_pos_iff_of_pos_right (by positivity)).mp k
  exact ⟨by rw [← sq_lt_one_iff_abs_lt_one]; linarith, f, sqrt_pos.mpr g⟩

theorem x2_half_deriv {phi : ℝ} (hp : |phi| < π / 2) :
    HasDerivAt (fun p => tan (1 / 2 * p)) (1 / 2 * √(1 - tan (1 / 2 * phi) ^ 2) ^ 2 / cos phi) phi ∧
    HasDerivAt (fun p => √(1 - tan (1 / 2 * p) ^ 2))
      (-(1 / 2) * tan (1 / 2 * phi) * √(1 - tan (1 / 2 * phi) ^ 2) / cos phi) phi := by
  obtain ⟨a, b, c⟩ := x2_half_lat hp
  have k := cos_pos' hp
  have c0 := cos_pos' (φ := 1 / 2 * phi) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [abs_nonneg phi])
  have g := sqrt_pos.mp c
  have s := sq_sqrt g.le
  have d : HasDerivAt (fun p => tan (1 / 2 * p)) (1 / 2 * √(1 - tan (1 / 2 * phi) ^ 2) ^ 2 / cos phi) phi := by
    refine ((hasDerivAt_tan c0.ne').comp phi ((hasDerivAt_id phi).const_mul (1 / 2))).congr_deriv ?_
    rw [s, b, ← inv_one_add_tan_sq c0.ne']
    generalize tan (1 / 2 * phi) = T at *
    have := g.ne'
    field_simp
  refine ⟨d, (((d.fun_pow 2).const_sub 1).sqrt g.ne').congr_deriv ?_⟩
  generalize √(1 - tan (1 / 2 * phi) ^ 2) = q at *
  field_simp
  push_cast; ring

theorem x2_turn_draw {a z w : ℝ} (hw : 0 < w) (h : w ^ 2 = 1 - a ^ 2 - z ^ 2) :
    stage true (arccos a) (arccos z) (decide (z + a < 0)) (decide (z - a < 0)) false =
      ⟨(RSQRT2 : ℝ) * (ell (amp (1 / √2 * a + 1 / √2 * z) (1 / √2 * z - 1 / √2 * a)) -
          ell (amp (1 / √2 * z - 1 / √2 * a) (1 / √2 * a + 1 / √2 * z))),
       (RSQRT2 : ℝ) * (ell (amp (1 / √2 * a + 1 / √2 * z) (1 / √2 * z - 1 / √2 * a)) +
          ell (amp (1 / √2 * z - 1 / √2 * a) (1 / √2 * a + 1 / √2 * z))), false⟩ ∧ |a| ≤ 1 ∧ |z| ≤ 1 := by
  have q : (0 : ℝ) < √2 := by positivity
  have q2 := sq_sqrt (zero_le_two (α := ℝ))
  obtain ⟨U, hU⟩ : ∃ U, U = 1 / √2 * a + 1 / √2 * z := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1 / √2 * z - 1 / √2 * a := ⟨_, rfl⟩
  have e1 : a = (U - S) / √2 := by rw [hU, hS]; field_simp; rw [q2]; ring
  have e2 : z = (U + S) / √2 := by rw [hU, hS]; field_simp; rw [q2]; ring
  have h' : w ^ 2 = 1 - U ^ 2 - S ^ 2 := by
    have : U ^ 2 + S ^ 2 = a ^ 2 + z ^ 2 := by
      rw [e1, e2, div_pow, div_pow, q2]; ring
    linarith
  have s := x2_stage_draw hw h' true (decide (z + a < 0)) (decide (z - a < 0)) false
    (by rw [decide_eq_true_eq, show z + a = √2 * U by rw [hU]; field_simp; ring, x2_neg q])
    (by rw [decide_eq_true_eq, show z - a = √2 * S by rw [hS]; field_simp, x2_neg q])
  rw [← e1, ← e2] at s
  rw [s, ← hU, ← hS]
  refine ⟨rfl, ?_, ?_⟩ <;> rw [← sq_le_one_iff_abs_le_one] <;> nlinarith [sq_nonneg a, sq_nonneg z, sq_nonneg w]

/-- What the two turned kernels draw at the longitude and latitude of the hemisphere `(l, Z)`. -/
noncomputable def turned (P Z : ℝ) : ℝ × ℝ :=
  ((RSQRT2 : ℝ) * (ell (amp (1 / √2 * P + 1 / √2 * Z) (1 / √2 * Z - 1 / √2 * P)) -
      ell (amp (1 / √2 * Z - 1 / √2 * P) (1 / √2 * P + 1 / √2 * Z))),
   (RSQRT2 : ℝ) * (ell (amp (1 / √2 * P + 1 / √2 * Z) (1 / √2 * Z - 1 / √2 * P)) +
      ell (amp (1 / √2 * Z - 1 / √2 * P) (1 / √2 * P + 1 / √2 * Z))))

theorem x2_hemi_draw {lam phi : ℝ} (hl : |lam| < π / 2) (hp : |phi| < π / 2) :
    Adams.forward ⟨.Hemi⟩ lam phi = .ok (turned (cos phi * sin lam) (sin phi)) := by
  have cp := cos_pos' hp
  have cl := cos_pos' hl
  have h := x2_turn_draw (a := cos phi * sin lam) (z := sin phi) (w := cos phi * cos lam) (by positivity)
    (by linear_combination cos phi ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq phi)
  have b : π / 2 - phi = arccos (sin phi) := by
    rw [← cos_pi_div_two_sub, arccos_cos (by linarith [(abs_lt.mp hp).2]) (by linarith [(abs_lt.mp hp).1, pi_pos])]
  unfold Adams.forward
  simp only [x2_hemi_form lam phi (by linarith [(by norm_num : (0 : ℝ) < 1.0e-9)]), b]
  rw [x2_far h.2.1, h.1]
  rfl

theorem x2_ws2_draw {lam phi : ℝ} (hl : |lam| < π) (hp : |phi| < π / 2) :
    Adams.forward ⟨.Ws2⟩ lam phi =
      .ok (turned (√(1 - tan (1 / 2 * phi) ^ 2) * sin (1 / 2 * lam)) (tan (1 / 2 * phi))) := by
  obtain ⟨a, -, c⟩ := x2_half_lat hp
  have cl := cos_pos' (φ := 1 / 2 * lam) (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)
  have s := sq_sqrt (sqrt_pos.mp c).le
  have h := x2_turn_draw (a := √(1 - tan (1 / 2 * phi) ^ 2) * sin (1 / 2 * lam)) (z := tan (1 / 2 * phi))
    (w := √(1 - tan (1 / 2 * phi) ^ 2) * cos (1 / 2 * lam)) (by positivity)
    (by linear_combination √(1 - tan (1 / 2 * phi) ^ 2) ^ 2 * sin_sq_add_cos_sq (1 / 2 * lam) + s)
  unfold Adams.forward
  simp only [x2_ws2_form, cos_arcsin]
  rw [x2_far h.2.1, x2_far h.2.2, Bool.or_false, Bool.or_false, h.1]
  rfl

theorem x2_ws1_draw {lam phi : ℝ} (hl : |lam| < π) (hp : |phi| < π / 2) :
    Adams.forward ⟨.Ws1⟩ lam phi =
      .ok (ell (amp (shr * (√(1 - tan (1 / 2 * phi) ^ 2) * sin (1 / 2 * lam))) (shr * tan (1 / 2 * phi))),
        ell (amp (shr * tan (1 / 2 * phi)) (shr * (√(1 - tan (1 / 2 * phi) ^ 2) * sin (1 / 2 * lam))))) := by
  obtain ⟨a, -, c⟩ := x2_half_lat hp
  have hl' : |1 / 2 * lam| < π / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hp' : |1 / 2 * phi| < π / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [abs_nonneg phi]
  have cl := cos_pos' hl'
  have cq := cos_pos' hp'
  have s := sq_sqrt (sqrt_pos.mp c).le
  obtain ⟨p, p2⟩ := x2_inside (u := √(1 - tan (1 / 2 * phi) ^ 2) * sin (1 / 2 * lam)) (s := tan (1 / 2 * phi))
    (w := √(1 - tan (1 / 2 * phi) ^ 2) * cos (1 / 2 * lam)) (by positivity)
    (by linear_combination √(1 - tan (1 / 2 * phi) ^ 2) ^ 2 * sin_sq_add_cos_sq (1 / 2 * lam) + s) x2_shr.1 x2_shr.2.1
  obtain ⟨-, -, a3, a4⟩ := x2_arcs p p2
  have d := x2_stage_draw p p2 false (decide (lam < 0)) (decide (phi < 0)) false
    (by rw [decide_eq_true_eq, x2_neg x2_shr.1, x2_neg c, ← x2_sin_neg (by linarith [pi_pos]), x2_neg one_half_pos])
    (by rw [decide_eq_true_eq, x2_neg x2_shr.1, tan_eq_sin_div_cos, div_eq_inv_mul, x2_neg (inv_pos.mpr cq),
          ← x2_sin_neg (by linarith [pi_pos]), x2_neg one_half_pos])
  rw [← mul_sub, ← x2_shr_arc] at a3 d
  rw [← mul_add, ← x2_shr_arc] at a4 d
  have r : (RSQRT2 : ℝ) = 0.7071067811865475244008443620 := rfl
  unfold Adams.forward
  simp only [x2_ws1_form, cos_arcsin, r]
  rw [x2_far a3, x2_far a4, x2_far a.le, Bool.or_false, Bool.or_false, d]
  rfl

end A

theorem x2_eighth_turn : (1 / √2 : ℝ) ^ 2 + (1 / √2) ^ 2 = 1 := by
  rw [div_pow, sq_sqrt zero_le_two]; norm_num

theorem x2_near_abs {lam phi a b : ℝ} (hl : |lam| < a) (hp : |phi| < b) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), |z.1| < a ∧ |z.2| < b := by
  have o1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), |z.1| < a := (continuous_fst.abs.isOpen_preimage _ isOpen_Iio).mem_nhds hl
  have o2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), |z.2| < b := (continuous_snd.abs.isOpen_preimage _ isOpen_Iio).mem_nhds hp
  exact o1.and o2

theorem x2_turned_scale {P Z w q : ℝ} (h : w ^ 2 = 1 - P ^ 2 - Z ^ 2) (hq : q = 1 / √2) :
    rr (q * P + q * Z) (q * Z - q * P) = √(w ^ 2 + (P * Z) ^ 2) := by
  have : q ^ 2 = 1 / 2 := by rw [hq, div_pow, sq_sqrt zero_le_two, one_pow]
  unfold rr tt
  congr 1
  rw [h]
  linear_combination (-2 * (P ^ 2 + Z ^ 2) + (4 * q ^ 2 + 2) * (P * Z) ^ 2) * this

open Gen.projections.adams in
/-- **`adams_hemi` is conformal on the whole open hemisphere**, to `1e-5`, with the point scale
`(cos² phi cos² lam + cos² phi sin² lam sin² phi)^(-1/4)`. -/
theorem x2_adams_hemi_conformal {lam phi : ℝ} (hl : |lam| < π / 2) (hp : |phi| < π / 2) :
    NearConformal (Adams.forward ⟨.Hemi⟩) lam phi
      (1 / √√((cos phi * cos lam) ^ 2 + (cos phi * sin lam * sin phi) ^ 2)) (1 / 100000) := by
  have hc := cos_pos' hp
  have hd := cos_pos' hl
  have e := x2_turned_scale (P := cos phi * sin lam) (Z := sin phi) (w := cos phi * cos lam)
    (by linear_combination cos phi ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq phi) rfl
  have r : (RSQRT2 : ℝ) = 0.7071067811865475244008443620 := rfl
  have h := x2_azimuth (f := Adams.forward ⟨.Hemi⟩) (R := cos) (Z := sin) (κ := 1) (C := 1 / √2) (D := 1 / √2) (lam := lam)
    (phi := phi) (ρ := 1) (c := RSQRT2) (d := RSQRT2) (g := shr) hc one_pos x2_eighth_turn hc
    (by linarith [sin_sq_add_cos_sq phi])
    ((hasDerivAt_cos phi).congr_deriv (by field_simp)) ((hasDerivAt_sin phi).congr_deriv (by field_simp))
    (by rwa [one_mul]) one_pos le_rfl (by rw [one_pow, sub_self, mul_zero]; positivity)
    (by rw [r]; unfold shr; rw [mul_pow, sq_sqrt zero_le_two]; ring) x2_shr.2.2.2 x2_shr.2.1 ?_
  · rw [← e]
    simpa only [one_mul, div_self hc.ne'] using h
  · filter_upwards [x2_near_abs hl hp] with z hz
    rw [A.x2_hemi_draw hz.1 hz.2]
    simp only [A.turned, one_mul, mul_sub, mul_add]

open Gen.projections.adams in
/-- **`adams_ws2` is conformal on the whole sphere but its two poles and the antimeridian**, to `1e-5`. With `t = tan(phi/2)`
and `(P, W) = √(1 - t²) (sin(lam/2), cos(lam/2))` the point scale is `√(1 - t²) / (2 cos phi) (W² + P² t²)^(-1/4)`. -/
theorem x2_adams_ws2_conformal {lam phi : ℝ} (hl : |lam| < π) (hp : |phi| < π / 2) :
    NearConformal (Adams.forward ⟨.Ws2⟩) lam phi
      (1 / 2 * √(1 - tan (1 / 2 * phi) ^ 2) / cos phi / √√((√(1 - tan (1 / 2 * phi) ^ 2) * cos (1 / 2 * lam)) ^ 2 +
        (√(1 - tan (1 / 2 * phi) ^ 2) * sin (1 / 2 * lam) * tan (1 / 2 * phi)) ^ 2)) (1 / 100000) := by
  have hc := cos_pos' hp
  have hd := cos_pos' (φ := 1 / 2 * lam) (by rw [abs_mul, abs_of_pos one_half_pos]; linarith)
  obtain ⟨-, -, c⟩ := A.x2_half_lat hp
  have s := sq_sqrt (sqrt_pos.mp c).le
  rw [← x2_turned_scale (by
    linear_combination √(1 - tan (1 / 2 * phi) ^ 2) ^ 2 * sin_sq_add_cos_sq (1 / 2 * lam) + s) rfl]
  have r : (RSQRT2 : ℝ) = 0.7071067811865475244008443620 := rfl
  refine x2_azimuth (f := Adams.forward ⟨.Ws2⟩) (R := fun p => √(1 - tan (1 / 2 * p) ^ 2)) (Z := fun p => tan (1 / 2 * p))
    (κ := 1 / 2) (C := 1 / √2) (D := 1 / √2) (lam := lam)
    (phi := phi) (ρ := 1) (c := RSQRT2) (d := RSQRT2) (g := shr) hc one_half_pos x2_eighth_turn c (by linarith)
    (A.x2_half_deriv hp).2 (A.x2_half_deriv hp).1 hd one_pos le_rfl (by rw [one_pow, sub_self, mul_zero]; positivity)
    (by rw [r]; unfold shr; rw [mul_pow, sq_sqrt zero_le_two]; ring) x2_shr.2.2.2 x2_shr.2.1 ?_
  filter_upwards [x2_near_abs hl hp] with z hz
  rw [A.x2_ws2_draw hz.1 hz.2]
  simp only [A.turned, one_mul, mul_sub, mul_add]

open Gen.projections.adams in
/-- **`adams_ws1` is conformal**, to `1e-5`, on the whole sphere but a neighbourhood of the poles and of the antimeridian,
where `√(1 - tan²(phi/2)) cos(lam/2) < 1e-5`. -/
theorem x2_adams_ws1_conformal {lam phi : ℝ} (hl : |lam| < π) (hp : |phi| < π / 2)
    (hw : 1 / 100000 ≤ √(1 - tan (1 / 2 * phi) ^ 2) * cos (1 / 2 * lam)) :
    NearConformal (Adams.forward ⟨.Ws1⟩) lam phi
      (1 / 2 * √(1 - tan (1 / 2 * phi) ^ 2) / cos phi / √√((√(1 - tan (1 / 2 * phi) ^ 2) * cos (1 / 2 * lam)) ^ 2 +
        ((√(1 - tan (1 / 2 * phi) ^ 2) * sin (1 / 2 * lam)) ^ 2 - tan (1 / 2 * phi) ^ 2) ^ 2 / 4)) (1 / 100000) := by
  have hc := cos_pos' hp
  have hd := cos_pos' (φ := 1 / 2 * lam) (by rw [abs_mul, abs_of_pos one_half_pos]; linarith)
  obtain ⟨-, -, c⟩ := A.x2_half_lat hp
  have s := sq_sqrt (sqrt_pos.mp c).le
  have h := x2_azimuth (f := Adams.forward ⟨.Ws1⟩) (R := fun p => √(1 - tan (1 / 2 * p) ^ 2)) (Z := fun p => tan (1 / 2 * p))
    (κ := 1 / 2) (C := 1) (D := 0) (lam := lam) (phi := phi) (ρ := shr) (c := 1) (d := 0) (g := 1) hc one_half_pos
    (by norm_num) c (by linarith) (A.x2_half_deriv hp).2 (A.x2_half_deriv hp).1 hd x2_shr.1 x2_shr.2.1
    (x2_shr.2.2.1.trans (by gcongr)) (by norm_num) (by norm_num) le_rfl ?_
  · convert h using 4
    unfold rr tt
    congr 1
    simp only [one_mul, zero_mul, add_zero, sub_zero]
    linear_combination √(1 - tan (1 / 2 * phi) ^ 2) ^ 2 * sin_sq_add_cos_sq (1 / 2 * lam) + s
  · filter_upwards [x2_near_abs hl hp] with z hz
    rw [A.x2_ws1_draw hz.1 hz.2]
    simp only [one_mul, zero_mul, add_zero, sub_zero, zero_add]

/-! ## `peirce_q` -/

namespace P
open Gen.projections.peirce

theorem x2_zero : (0.0 : ℝ) = 0 := by norm_num
theorem x2_one : (1.0 : ℝ) = 1 := by norm_num
noncomputable def far (v : ℝ) : Bool := decide (|v| > 1.00000000000001)

theorem x2_aacos (v : ℝ) : aacos v = (arccos v, decide (|v| > 1.00000000000001)) := by
  unfold aacos ONE_TOL
  simp only [num_abs, num_pi, num_acos, x2_zero, x2_one]
  by_cases h : 1 ≤ |v|
  · rw [ite_eq_left h]
    congr 1
    by_cases h0 : v < 0
    · rw [ite_eq_left h0, arccos_of_le_neg_one (by rw [abs_of_neg h0] at h; linarith)]
    · rw [ite_eq_right h0, arccos_of_one_le (by rwa [abs_of_nonneg (not_lt.mp h0)] at h)]
  · rw [ite_eq_right h]
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    intro h2
    exact h (le_of_lt (lt_trans (by norm_num) h2))

/-- `aasin` is the arc sine; its flag is up exactly beyond the tolerance. -/
theorem x2_aasin (v : ℝ) : aasin v = (arcsin v, decide (|v| > 1.00000000000001)) := by
  unfold aasin ONE_TOL
  simp only [num_abs, fracPi2_real, num_asin, x2_zero, x2_one]
  by_cases h : 1 ≤ |v|
  · rw [ite_eq_left h]
    congr 1
    by_cases h0 : v < 0
    · rw [ite_eq_left h0, arcsin_of_le_neg_one (by rw [abs_of_neg h0] at h; linarith)]
    · rw [ite_eq_right h0, arcsin_of_one_le (by rwa [abs_of_nonneg (not_lt.mp h0)] at h)]
  · rw [ite_eq_right h]
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    intro h2
    exact h (le_of_lt (lt_trans (by norm_num) h2))

theorem x2_cpp_max (a b : ℝ) : cpp_max a b = max a b := by
  unfold cpp_max
  split
  · next h => rw [max_eq_right (le_of_lt h)]
  · next h => rw [max_eq_left (not_lt.mp h)]

theorem x2_cpp_min (a b : ℝ) : cpp_min a b = min a b := by
  unfold cpp_min
  split
  · next h => rw [min_eq_right (le_of_lt h)]
  · next h => rw [min_eq_left (not_lt.mp h)]

/-! ## `conformal`, in closed form -/

noncomputable def ampA (c : ℝ) : ℝ := arcsin √(1 + min 0 c)
noncomputable def bmpA (c : ℝ) : ℝ := arcsin √|1 - max 0 c|

theorem x2_sqrt_flag {v : ℝ} (h : v ≤ 1) : decide (|√v| > 1.00000000000001) = false := by
  rw [decide_eq_false_iff_not, abs_of_nonneg (sqrt_nonneg v), not_lt]
  exact (sqrt_le_one.mpr h).trans (by norm_num)

theorem x2_amp_flag (c : ℝ) : decide (|√(1 + min 0 c)| > 1.00000000000001) = false :=
  x2_sqrt_flag (by linarith [min_le_left 0 c])

theorem x2_bmp_flag {c : ℝ} (hc : |c| ≤ 1) : decide (|(√|1 - max 0 c|)| > 1.00000000000001) = false := by
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  refine x2_sqrt_flag (abs_le.mpr ⟨?_, ?_⟩)
  · linarith [max_le (zero_le_one) h2]
  · linarith [le_max_left 0 c]

theorem x2_arc_flag (cp s c : ℝ) (h1 : cp ^ 2 ≤ 1) (h2 : s ^ 2 + c ^ 2 = 1) :
    decide (|cp * (s + c) * RSQRT2| > 1.00000000000001) = false := by
  rw [decide_eq_false_iff_not, not_lt, abs_mul]
  have hR : |(RSQRT2 : ℝ)| = 0.7071067811865475244008443620 := by unfold RSQRT2; norm_num [abs_of_pos]
  have hb : |cp * (s + c)| ≤ 1.4142135623730951 := by
    refine abs_le_of_sq_le_sq (le_trans (b := 2) ?_ (by norm_num)) (by norm_num)
    rw [mul_pow]
    nlinarith [sq_nonneg (s - c), sq_nonneg (s + c), sq_nonneg cp]
  rw [hR]
  calc |cp * (s + c)| * 0.7071067811865475244008443620 ≤ 1.4142135623730951 * 0.7071067811865475244008443620 := by gcongr
    _ ≤ _ := by norm_num

noncomputable def sg (b : Bool) (v : ℝ) : ℝ := if b then -v else v

theorem x2_conformal_form (lam phi : ℝ) : conformal lam phi =
    (let a := arccos (cos phi * (sin lam + cos lam) * RSQRT2)
     let b := arccos (cos phi * (sin lam - cos lam) * RSQRT2)
     (ell_int_5 (sg (decide (sin lam < 0)) (ampA (cos (a + b)))), ell_int_5 (sg (decide (cos lam > 0)) (bmpA (cos (a - b)))), false)) := by
  unfold conformal
  have f1 := x2_arc_flag (cos phi) (sin lam) (cos lam) (cos_sq_le_one phi) (sin_sq_add_cos_sq lam)
  have f2 := x2_arc_flag (cos phi) (sin lam) (-cos lam) (cos_sq_le_one phi) (by rw [neg_sq]; exact sin_sq_add_cos_sq lam)
  rw [← sub_eq_add_neg] at f2
  simp only [x2_aasin, x2_aacos, x2_cpp_max, x2_cpp_min, Id.run, x2_zero, x2_one, num_cos, num_sin, num_sqrt,
    num_abs, Pure.pure, Bool.or_false, x2_amp_flag, x2_bmp_flag (abs_cos_le_one _), f1, f2]
  unfold sg ampA bmpA
  by_cases h1 : sin lam < 0 <;> by_cases h2 : cos lam > 0 <;> simp [h1, h2]

theorem x2_conformal_draw {lam phi : ℝ} (h0 : sin phi ≠ 0) :
    conformal lam phi = (ell (amp (shr * (cos phi * sin lam)) (shr * -(cos phi * cos lam))),
      ell (amp (shr * -(cos phi * cos lam)) (shr * (cos phi * sin lam))), false) ∨ cos phi ≤ 0 := by
  rcases le_or_gt (cos phi) 0 with cp | cp
  · exact .inr cp
  left
  obtain ⟨p, p2⟩ := x2_inside (u := cos phi * sin lam) (s := -(cos phi * cos lam)) (w := |sin phi|) (abs_pos.mpr h0)
    (by rw [sq_abs]; linear_combination cos phi ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq phi) x2_shr.1 x2_shr.2.1
  obtain ⟨a1, a2, -, -⟩ := x2_arcs p p2
  obtain ⟨r2, r0, m, q, t⟩ := x2_rr p p2
  obtain ⟨-, b2, -, -⟩ := x2_stage p p2
  have q' := q
  rw [add_comm] at q'
  rw [ite_eq_left q'] at b2
  have s1 := x2_signed (p := sin lam < 0) (U := shr * (cos phi * sin lam)) (S := shr * -(cos phi * cos lam)) p p2 rfl
    (by rw [x2_neg x2_shr.1, x2_neg cp])
  have s2 := x2_signed (p := cos lam > 0) (U := shr * -(cos phi * cos lam)) (S := shr * (cos phi * sin lam)) p
    (p2.trans (by ring)) rfl (by rw [x2_neg x2_shr.1, neg_lt_zero]; exact ⟨mul_pos cp, (pos_iff_pos_of_mul_pos · |>.mp cp)⟩)
  rw [← mul_sub, ← x2_shr_arc, ← mul_add, ← x2_shr_arc, sub_neg_eq_add, ← sub_eq_add_neg, ← mul_add, ← mul_sub] at a1 a2
  have r : (RSQRT2 : ℝ) = 0.7071067811865475244008443620 := rfl
  rw [x2_conformal_form]
  simp only [r, a1, a2]
  unfold sg ampA bmpA
  rw [min_eq_right (by linarith), max_eq_right q'.le, b2, ← add_sub_assoc, ← s1, ← s2]
  simp only [decide_eq_true_eq]
  rfl

noncomputable def half : ℝ := 1.8540746773013719

theorem x2_arrange_north {sh : Shape} {l p : ℝ} (hp : 0 < p) (X Y : ℝ) : PeirceQ.arrange ⟨sh, 0, 0⟩ l p X Y =
    match sh with
    | .Square => ((RSQRT2 : ℝ) * (X - Y), (RSQRT2 : ℝ) * (X + Y))
    | .Horizontal => (X - half, Y)
    | .Vertical => (X, Y - half)
    | _ => (X, Y) := by
  have n : ¬ p < 0 := not_lt.mpr hp.le
  have e : Num.eq (0 : ℝ) 0 := by simp
  have z : half * 2 / 2 = half := by ring
  unfold PeirceQ.arrange ELLIPTIC_SHIFT
  rw [show (1.8540746773013719 : ℝ) = half from rfl, show (2.0 : ℝ) = 2 by norm_num, x2_zero]
  cases sh <;> simp [Id.run, n, e, z] <;> rfl

theorem x2_arrange_south {sh : Shape} (h : sh ≠ .Square) (h' : sh ≠ .Diamond) {l p : ℝ} (hp : p < 0) (X Y : ℝ) :
    PeirceQ.arrange ⟨sh, 0, 0⟩ l p X Y =
    match sh with
    | .Horizontal => (half - X, Y)
    | .Vertical => (X, half - Y)
    | _ => (X, Y) := by
  have e : Num.eq (0 : ℝ) 0 := by simp
  have z : ∀ x, half * 2 - x - half = half - x := by intro x; ring
  unfold PeirceQ.arrange ELLIPTIC_SHIFT
  rw [show (1.8540746773013719 : ℝ) = half from rfl, show (2.0 : ℝ) = 2 by norm_num, x2_zero]
  cases sh
  · exact absurd rfl h
  · exact absurd rfl h'
  all_goals simp [Id.run, hp, e, z] <;> rfl

set_option maxHeartbeats 1000000 in
theorem x2_sheet {l p X Y : ℝ} (hp : p < 0) {sh : Shape} (hs : sh = .Diamond ∨ sh = .Square) : PeirceQ.arrange ⟨sh, 0, 0⟩ l p X Y =
    let v := if l < -(3 * π / 4) then (X, half * 2 - Y) else if l < -(π / 4) then (-(half * 2) - X, Y) else
      if l < π / 4 then (X, -(half * 2) - Y) else if l < 3 * π / 4 then (half * 2 - X, Y) else (X, half * 2 - Y)
    if sh = .Square then ((RSQRT2 : ℝ) * (v.1 - v.2), (RSQRT2 : ℝ) * (v.1 + v.2)) else v := by
  have pp := pi_pos
  have c1 : (-0.75 : ℝ) * π = -(3 * π / 4) := by ring
  have c2 : (-0.25 : ℝ) * π = -(π / 4) := by ring
  have c3 : (0.25 : ℝ) * π = π / 4 := by ring
  have c4 : (0.75 : ℝ) * π = 3 * π / 4 := by ring
  have e : Num.eq (0 : ℝ) 0 := by simp
  unfold PeirceQ.arrange ELLIPTIC_SHIFT
  rw [show (1.8540746773013719 : ℝ) = half from rfl, show (2.0 : ℝ) = 2 by norm_num, x2_zero]
  simp only [num_pi, c1, c2, c3, c4, Id.run]
  rcases lt_or_ge l (-(3 * π / 4)) with k | k
  · have a1 : l < -(π / 4) := by linarith
    have a2 : l < π / 4 := by linarith
    have a3 : l < 3 * π / 4 := by linarith
    rcases hs with rfl | rfl <;>
      simp [hp, e, k, a1, a2, a3, not_le.mpr k, not_le.mpr a1, not_le.mpr a2, not_le.mpr a3] <;> rfl
  rcases lt_or_ge l (-(π / 4)) with a1 | a1
  · have a2 : l < π / 4 := by linarith
    have a3 : l < 3 * π / 4 := by linarith
    rcases hs with rfl | rfl <;>
      simp [hp, e, k, a1, a2, a3, not_lt.mpr k, not_le.mpr a1, not_le.mpr a2, not_le.mpr a3] <;> rfl
  rcases lt_or_ge l (π / 4) with a2 | a2
  · have a3 : l < 3 * π / 4 := by linarith
    rcases hs with rfl | rfl <;>
      simp [hp, e, k, a1, a2, a3, not_lt.mpr k, not_lt.mpr a1, not_le.mpr a2, not_le.mpr a3] <;> rfl
  rcases lt_or_ge l (3 * π / 4) with a3 | a3
  · rcases hs with rfl | rfl <;>
      simp [hp, e, k, a1, a2, a3, not_lt.mpr k, not_lt.mpr a1, not_lt.mpr a2, not_le.mpr a3] <;> rfl
  · rcases hs with rfl | rfl <;>
      simp [hp, e, k, a1, a2, a3, not_lt.mpr k, not_lt.mpr a1, not_lt.mpr a2, not_lt.mpr a3] <;> rfl

/-- Off the four cuts, the sheet of the southern hemisphere is the mirror image of the raw drawing, moved. -/
theorem x2_arrange_sheet {lam : ℝ} (h1 : |lam| ≠ π / 4) (h2 : |lam| ≠ 3 * π / 4) : ∃ c x0 y0 : ℝ, c ^ 2 = 1 ∧
    ∀ᶠ l in 𝓝 lam, ∀ p < 0, ∀ X Y : ℝ, PeirceQ.arrange ⟨.Diamond, 0, 0⟩ l p X Y = (x0 + c * X, y0 - c * Y) ∧
      PeirceQ.arrange ⟨.Square, 0, 0⟩ l p X Y =
        ((RSQRT2 : ℝ) * ((x0 + c * X) - (y0 - c * Y)), (RSQRT2 : ℝ) * ((x0 + c * X) + (y0 - c * Y))) := by
  have pp := pi_pos
  have q1 : lam ≠ π / 4 := by rintro rfl; exact h1 (abs_of_pos (by positivity))
  have q2 : lam ≠ -(π / 4) := by rintro rfl; exact h1 (by rw [abs_neg, abs_of_pos (by positivity)])
  have q3 : lam ≠ 3 * π / 4 := by rintro rfl; exact h2 (abs_of_pos (by positivity))
  have q4 : lam ≠ -(3 * π / 4) := by rintro rfl; exact h2 (by rw [abs_neg, abs_of_pos (by positivity)])
  have fin : ∀ (c x0 y0 : ℝ) (I : Set ℝ), IsOpen I → lam ∈ I → c ^ 2 = 1 →
      (∀ l ∈ I, ∀ X Y : ℝ, (if l < -(3 * π / 4) then (X, half * 2 - Y) else if l < -(π / 4) then (-(half * 2) - X, Y) else
        if l < π / 4 then (X, -(half * 2) - Y) else if l < 3 * π / 4 then (half * 2 - X, Y) else (X, half * 2 - Y)) =
        (x0 + c * X, y0 - c * Y)) → ∃ c x0 y0 : ℝ, c ^ 2 = 1 ∧
      ∀ᶠ l in 𝓝 lam, ∀ p < 0, ∀ X Y : ℝ, PeirceQ.arrange ⟨.Diamond, 0, 0⟩ l p X Y = (x0 + c * X, y0 - c * Y) ∧
        PeirceQ.arrange ⟨.Square, 0, 0⟩ l p X Y =
          ((RSQRT2 : ℝ) * ((x0 + c * X) - (y0 - c * Y)), (RSQRT2 : ℝ) * ((x0 + c * X) + (y0 - c * Y))) := by
    intro c x0 y0 I hI hm hc h
    refine ⟨c, x0, y0, hc, ?_⟩
    filter_upwards [hI.mem_nhds hm] with l hl p hp X Y
    rw [x2_sheet hp (.inl rfl), x2_sheet hp (.inr rfl)]
    simp only [h l hl X Y]
    exact ⟨rfl, rfl⟩
  rcases lt_or_gt_of_ne q4 with k | k
  · refine fin 1 0 (half * 2) _ isOpen_Iio k (by norm_num) fun l hl X Y => ?_
    rw [ite_eq_left (show l < _ from hl)]; ext <;> simp
  rcases lt_or_gt_of_ne q2 with a1 | a1
  · refine fin (-1) (-(half * 2)) 0 _ isOpen_Ioo ⟨k, a1⟩ (by norm_num) fun l hl X Y => ?_
    rw [ite_eq_right (not_lt.mpr hl.1.le), ite_eq_left hl.2]; ext <;> simp <;> ring
  rcases lt_or_gt_of_ne q1 with a2 | a2
  · refine fin 1 0 (-(half * 2)) _ isOpen_Ioo ⟨a1, a2⟩ (by norm_num) fun l hl X Y => ?_
    have := hl.1
    rw [ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr hl.1.le), ite_eq_left hl.2]; ext <;> simp
  rcases lt_or_gt_of_ne q3 with a3 | a3
  · refine fin (-1) (half * 2) 0 _ isOpen_Ioo ⟨a2, a3⟩ (by norm_num) fun l hl X Y => ?_
    have := hl.1
    rw [ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr hl.1.le),
      ite_eq_left hl.2]; ext <;> simp <;> ring
  · refine fin 1 0 (half * 2) _ isOpen_Ioi a3 (by norm_num) fun l hl X Y => ?_
    have : 3 * π / 4 < l := hl
    rw [ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr (by linarith)),
      ite_eq_right (not_lt.mpr (by linarith)), ite_eq_right (not_lt.mpr (by linarith))]; ext <;> simp

/-- The sphere to the raw drawing and to any of its similar copies, moved, turned or mirrored. -/
theorem x2_piece {f : ℝ → ℝ → Except Gen.engine.TransformError (ℝ × ℝ)} {lam phi σ c d g x0 y0 : ℝ} (hp : |phi| < π / 2)
    (hσ : σ ^ 2 = 1) (hw : 1 / 100000 ≤ σ * sin phi) (hg : c ^ 2 + d ^ 2 = g ^ 2) (g0 : 1 - 1 / 10000000 ≤ g) (g1 : g ≤ 1)
    (hf : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), ∀ X Y : ℝ, conformal z.1 z.2 = (X, Y, false) →
      f z.1 z.2 = .ok (x0 + (c * X - σ * d * Y), y0 + (d * X + σ * c * Y))) :
    NearConformal f lam phi (1 / √√(sin phi ^ 2 + (cos phi ^ 2 * cos (2 * lam)) ^ 2 / 4)) (1 / 100000) := by
  have hc := cos_pos' hp
  have w0 : 0 < σ * sin phi := by linarith
  have s0 : sin phi ≠ 0 := fun h => by rw [h, mul_zero] at w0; exact lt_irrefl _ w0
  have sl := sin_sq_add_cos_sq lam
  have sp := sin_sq_add_cos_sq phi
  have hh : (σ * sin phi) ^ 2 = 1 - (cos phi * sin lam) ^ 2 - (-(cos phi * cos lam)) ^ 2 := by
    linear_combination sin phi ^ 2 * hσ + cos phi ^ 2 * sl + sp
  obtain ⟨-, rp, -⟩ := x2_rr w0 hh
  have e : √(sin phi ^ 2 + (cos phi ^ 2 * cos (2 * lam)) ^ 2 / 4) = rr (cos phi * sin lam) (-(cos phi * cos lam)) := by
    unfold rr tt
    congr 1
    rw [cos_two_mul']
    linear_combination cos phi ^ 2 * sl + sp
  rw [e]
  refine x2_square (u := fun l p => cos p * sin l) (s := fun l p => -(cos p * cos l)) (w := σ * sin phi) (ρ := shr) (σ := σ)
    (c := c) (d := d) (g := g) (x0 := x0) (y0 := y0) hc w0 hh x2_shr.1 x2_shr.2.1 (x2_shr.2.2.1.trans (by gcongr)) hσ hg
    g0 g1 ((hasDerivAt_sin lam).const_mul _) (((hasDerivAt_cos lam).const_mul _).fun_neg)
    ((hasDerivAt_cos phi).mul_const _) (((hasDerivAt_cos phi).mul_const _).fun_neg) ?_ ?_ (by positivity) ?_ ?_
  · rw [mul_div_cancel_left₀ _ hc.ne', show -(cos phi * -sin lam) / cos phi = sin lam by field_simp]
    have : -(cos phi * sin lam * -(cos phi * cos lam) * cos lam + (1 - (cos phi * sin lam) ^ 2) * sin lam) =
        -(sin phi ^ 2 * sin lam) := by linear_combination sin lam * cos phi ^ 2 * sl + sin lam * sp
    rw [this]
    have σ0 : σ ≠ 0 := fun h => by rw [h, zero_mul] at w0; exact lt_irrefl _ w0
    field_simp
  · rw [mul_div_cancel_left₀ _ hc.ne', show -(cos phi * -sin lam) / cos phi = sin lam by field_simp]
    have : (1 - (-(cos phi * cos lam)) ^ 2) * cos lam + cos phi * sin lam * -(cos phi * cos lam) * sin lam =
        sin phi ^ 2 * cos lam := by linear_combination -cos lam * cos phi ^ 2 * sl - cos lam * sp
    rw [this]
    have σ0 : σ ≠ 0 := fun h => by rw [h, zero_mul] at w0; exact lt_irrefl _ w0
    field_simp
  · rw [mul_div_cancel_left₀ _ hc.ne', show -(cos phi * -sin lam) / cos phi = sin lam by field_simp]
    rw [show cos phi * sin lam * cos lam + -(cos phi * cos lam) * sin lam = 0 by ring, zero_div, div_pow, sq_sqrt rp.le]
    congr 1
    linear_combination sl
  · have o1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), sin z.2 ≠ 0 :=
      (continuous_sin.comp continuous_snd).continuousAt.eventually_ne s0
    have o2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), 0 < cos z.2 :=
      (continuous_cos.comp continuous_snd).continuousAt.eventually_const_lt hc
    filter_upwards [hf, o1, o2] with z hz h1 h2
    exact hz _ _ ((x2_conformal_draw h1).resolve_right (not_le.mpr h2))

theorem x2_forward {self : PeirceQ ℝ} {l p X Y : ℝ} (h : hemisphere_rejected self.shape p = false)
    (hc : conformal l p = (X, Y, false)) : PeirceQ.forward self l p = .ok (PeirceQ.arrange self l p X Y) := by
  unfold PeirceQ.forward PeirceQ.project
  simp only [h, hc]
  rfl

theorem x2_sign_near {lam phi : ℝ} : (0 < phi → ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), 0 < z.2) ∧
    (phi < 0 → ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), z.2 < 0) :=
  ⟨fun h => continuous_snd.continuousAt.eventually_const_lt h, fun h => continuous_snd.continuousAt.eventually_lt_const h⟩

/-- **Peirce's quincuncial projection is conformal** in its shapes `square`, `diamond`, `horizontal` and `vertical` (no
scroll) on both hemispheres, and `nhemisphere` on the northern one, to `1e-5`: `1e-5` rad at least from the equator and from the poles
(`|phi| < 90°`), and for the square and the diamond off the four cuts of the southern sheet. The point scale is
`(sin² phi + cos⁴ phi cos² 2 lam / 4)^(-1/4)`. -/
theorem x2_peirce_conformal {sh : Shape} {lam phi : ℝ} (hS : sh ≠ .South) (hN : sh = .North → 0 < phi)
    (hp : |phi| < π / 2) (hw : 1 / 100000 ≤ |sin phi|)
    (hcut : sh = .Square ∨ sh = .Diamond → phi < 0 → |lam| ≠ π / 4 ∧ |lam| ≠ 3 * π / 4) :
    NearConformal (PeirceQ.forward ⟨sh, 0, 0⟩) lam phi (1 / √√(sin phi ^ 2 + (cos phi ^ 2 * cos (2 * lam)) ^ 2 / 4))
      (1 / 100000) := by
  have r : (RSQRT2 : ℝ) = 0.7071067811865475244008443620 := rfl
  have rs : (RSQRT2 : ℝ) ^ 2 + RSQRT2 ^ 2 = shr ^ 2 := by
    rw [r]; unfold shr; rw [mul_pow, sq_sqrt zero_le_two]; ring
  have t0 : (0 : ℝ) < TOL := by unfold TOL; norm_num
  have p0 : phi ≠ 0 := by rintro rfl; rw [sin_zero, abs_zero] at hw; norm_num at hw
  rcases lt_or_gt_of_ne p0 with k | k
  · have sn : sin phi < 0 := (x2_sin_neg (by linarith [pi_pos])).mp k
    rw [abs_of_neg sn, ← neg_one_mul] at hw
    have ev := (x2_sign_near (lam := lam)).2 k
    have rej : ∀ p : ℝ, hemisphere_rejected sh p = false := by
      intro p
      cases sh with
      | North => exact absurd (hN rfl) (not_lt.mpr k.le)
      | South => exact absurd rfl hS
      | _ => rfl
    cases sh with
    | North => exact absurd (hN rfl) (not_lt.mpr k.le)
    | South => exact absurd rfl hS
    | Horizontal =>
      refine x2_piece (c := -1) (d := 0) (g := 1) (x0 := half) (y0 := 0) hp (by norm_num) hw (by norm_num) (by norm_num) le_rfl ?_
      filter_upwards [ev] with z hz X Y h
      rw [x2_forward (rej _) h, x2_arrange_south (by decide) (by decide) hz]
      congr 2 <;> ring
    | Vertical =>
      refine x2_piece (c := 1) (d := 0) (g := 1) (x0 := 0) (y0 := half) hp (by norm_num) hw (by norm_num) (by norm_num) le_rfl ?_
      filter_upwards [ev] with z hz X Y h
      rw [x2_forward (rej _) h, x2_arrange_south (by decide) (by decide) hz]
      congr 2 <;> ring
    | Diamond =>
      obtain ⟨h1, h2⟩ := hcut (.inr rfl) k
      obtain ⟨c, x0, y0, hc, hs⟩ := x2_arrange_sheet h1 h2
      refine x2_piece (c := c) (d := 0) (g := 1) (x0 := x0) (y0 := y0) hp (by norm_num) hw (by rw [hc]; norm_num)
        (by norm_num) le_rfl ?_
      filter_upwards [ev, continuous_fst.continuousAt.eventually hs] with z hz ha X Y h
      rw [x2_forward (rej _) h, (ha z.2 hz X Y).1]
      congr 2 <;> ring
    | Square =>
      obtain ⟨h1, h2⟩ := hcut (.inl rfl) k
      obtain ⟨c, x0, y0, hc, hs⟩ := x2_arrange_sheet h1 h2
      refine x2_piece (c := RSQRT2 * c) (d := RSQRT2 * c) (g := shr) (x0 := RSQRT2 * (x0 - y0)) (y0 := RSQRT2 * (x0 + y0)) hp
        (by norm_num) hw (by rw [mul_pow, hc, mul_one, rs]) x2_shr.2.2.2 x2_shr.2.1 ?_
      filter_upwards [ev, continuous_fst.continuousAt.eventually hs] with z hz ha X Y h
      rw [x2_forward (rej _) h, (ha z.2 hz X Y).2]
      congr 2 <;> ring
  · have sn : 0 < sin phi := sin_pos_of_pos_of_lt_pi k (by linarith [(abs_lt.mp hp).2, pi_pos])
    rw [abs_of_pos sn, ← one_mul (sin phi)] at hw
    have ev := (x2_sign_near (lam := lam)).1 k
    have rej : ∀ p : ℝ, 0 < p → hemisphere_rejected sh p = false := by
      intro p h
      cases sh with
      | North => exact decide_eq_false (not_lt.mpr (by linarith))
      | South => exact absurd rfl hS
      | _ => rfl
    cases sh with
    | South => exact absurd rfl hS
    | Square =>
      refine x2_piece (c := RSQRT2) (d := RSQRT2) (g := shr) (x0 := 0) (y0 := 0) hp (one_pow 2) hw rs x2_shr.2.2.2 x2_shr.2.1 ?_
      filter_upwards [ev] with z hz X Y h
      rw [x2_forward (rej _ hz) h, x2_arrange_north hz]
      congr 2 <;> ring
    | Horizontal =>
      refine x2_piece (c := 1) (d := 0) (g := 1) (x0 := -half) (y0 := 0) hp (one_pow 2) hw (by norm_num) (by norm_num) le_rfl ?_
      filter_upwards [ev] with z hz X Y h
      rw [x2_forward (rej _ hz) h, x2_arrange_north hz]
      congr 2 <;> ring
    | Vertical =>
      refine x2_piece (c := 1) (d := 0) (g := 1) (x0 := 0) (y0 := -half) hp (one_pow 2) hw (by norm_num) (by norm_num) le_rfl ?_
      filter_upwards [ev] with z hz X Y h
      rw [x2_forward (rej _ hz) h, x2_arrange_north hz]
      congr 2 <;> ring
    | _ =>
      refine x2_piece (c := 1) (d := 0) (g := 1) (x0 := 0) (y0 := 0) hp (one_pow 2) hw (by norm_num) (by norm_num) le_rfl ?_
      filter_upwards [ev] with z hz X Y h
      rw [x2_forward (rej _ hz) h, x2_arrange_north hz]
      congr 2 <;> ring

/-- **The shape `shemisphere` draws a mirror image**: turned over (`y` for `-y`) it is conformal, to `1e-5`, on the southern
hemisphere `1e-5` rad from the equator and off the pole. -/
theorem x2_peirce_south_mirror {lam phi : ℝ} (hp : |phi| < π / 2) (hw : 1 / 100000 ≤ -sin phi) :
    NearConformal (fun l p => (PeirceQ.forward ⟨.South, 0, 0⟩ l p).map (fun q => (q.1, -q.2))) lam phi
      (1 / √√(sin phi ^ 2 + (cos phi ^ 2 * cos (2 * lam)) ^ 2 / 4)) (1 / 100000) := by
  have t0 : (TOL : ℝ) = 1.0e-9 := rfl
  have h0 : phi < -TOL := by
    have a : phi < 0 := by
      by_contra h
      have := sin_nonneg_of_nonneg_of_le_pi (not_lt.mp h) (by linarith [(abs_lt.mp hp).2, pi_pos])
      linarith
    have b := sin_lt (neg_pos.mpr a)
    rw [sin_neg] at b
    rw [t0]
    norm_num
    linarith
  refine x2_piece (σ := -1) (c := 1) (d := 0) (g := 1) (x0 := 0) (y0 := 0) hp (by norm_num) (by linarith) (by norm_num)
    (by norm_num) le_rfl ?_
  have ev : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), z.2 < -TOL := continuous_snd.continuousAt.eventually_lt_const h0
  filter_upwards [ev] with z hz X Y h
  have n : z.2 < 0 := by rw [t0] at hz; linarith [(by norm_num : (0 : ℝ) < 1.0e-9)]
  rw [x2_forward (self := ⟨.South, 0, 0⟩) (decide_eq_false (not_lt.mpr hz.le)) h, x2_arrange_south (by decide) (by decide) n]
  show Except.ok _ = _
  congr 2 <;> ring

end P

end ProjModel.X2Adams

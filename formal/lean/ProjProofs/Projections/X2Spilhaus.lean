import ProjProofs.Core.Projmath
import ProjProofs.LemmasA
import ProjModel.Gen.projections.spilhaus.s01

/-! # `spilhaus`: a conformal map of the ellipsoid on a square -/

namespace ProjModel.X2Spilhaus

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

noncomputable def ell (φ : ℝ) : ℝ := Gen.projections.spilhaus.ell_int_5 φ

def intL : List ℚ := [250000017930790546271/250000000000000000000, 102803513444178783141/500000000000000000000,
  322522324987373273/25000000000000000000, -442287624670947049/15625000000000000000, -1072664402566321/122070312500000000,
  -37255464591322983/1953125000000000000, 12224366166564619/488281250000000000, -171738200727299/24414062500000000]

theorem x2_ell_eq (φ : ℝ) : ell φ = φ * ev ((φ * (2 / π)) ^ 2) intL := by
  unfold ell Gen.projections.spilhaus.ell_int_5 intL Gen.projections.spilhaus.ELL_C Gen.projections.spilhaus.ELL_C0
  rw [show (Rs.frac2Pi : ℝ) = 2 / π by show (2.0 : ℝ) / π = _; norm_num]
  generalize hq : φ * (2 / π) = q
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

theorem x2_ell_deriv (φ : ℝ) : HasDerivAt ell (ev ((φ * (2 / π)) ^ 2) slopeL) φ := by
  rw [show ell = _ from funext x2_ell_eq]
  have h := ((hasDerivAt_id φ).mul_const (2 / π)).fun_pow 2
  simp only [id] at h
  have k := (hasDerivAt_id φ).fun_mul ((x2_derL _ intL).comp φ h)
  simp only [id, Function.comp_def] at k
  refine k.congr_deriv ?_
  simp only [intL, slopeL, derL, addL, ev]
  push_cast
  ring

/-- How far apart two values of a polynomial are. -/
def lipL (r : ℚ) : List ℚ → ℚ
  | [] => 0
  | _ :: p => boundL r p + r * lipL r p

theorem x2_lipL {z z' : ℝ} {r : ℚ} (h : |z| ≤ r) (h' : |z'| ≤ r) : ∀ p : List ℚ, |ev z p - ev z' p| ≤ |z - z'| * lipL r p
  | [] => by simp [lipL, ev]
  | a :: p => by
    have i := x2_lipL h h' p
    have b := x2_boundL h p
    have r0 : (0 : ℝ) ≤ r := (abs_nonneg _).trans h
    simp only [lipL, ev]
    rw [show (a : ℝ) + z * ev z p - (a + z' * ev z' p) = (z - z') * ev z p + z' * (ev z p - ev z' p) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    push_cast
    calc |z - z'| * |ev z p| + |z'| * |ev z p - ev z' p| ≤ |z - z'| * boundL r p + r * (|z - z'| * lipL r p) := by gcongr
      _ = _ := by ring

theorem x2_lip_check : lipL (1000001 / 1000000) slopeL ≤ 10 := by decide +kernel

set_option maxHeartbeats 600000 in
/-- **The polynomial `ell_int_5` of `spilhaus` has the slope of the elliptic integral**
`∫ dθ / √(1 - ½ sin² θ)` to `3.8e-6` of it, over the whole range of the kernels. -/
theorem x2_ell_slope {φ : ℝ} (h : |φ| ≤ π / 2) : ∃ δ, |δ| ≤ 38 / 10000000 ∧
    HasDerivAt ell ((1 + δ) / √(1 - 1 / 2 * sin φ ^ 2)) φ := by
  have w0 : 0 < 1 - 1 / 2 * sin φ ^ 2 := by nlinarith [sin_sq_le_one φ]
  have s0 := sqrt_pos.mpr w0
  have s2 := sq_sqrt w0.le
  obtain ⟨z, hz⟩ : ∃ z, z = (φ * 0.63661977236758134308) ^ 2 := ⟨_, rfl⟩
  have d := x2_ell_deriv φ
  obtain ⟨z', hz'⟩ : ∃ z', z' = (φ * (2 / π)) ^ 2 := ⟨_, rfl⟩
  rw [← hz'] at d
  have hp : |φ| ≤ 1.5707963267948967 := h.trans (by linarith [pi_lt_d20])
  have z0 : 0 ≤ z := by rw [hz]; positivity
  have z1 : z ≤ 1000001 / 1000000 := by
    rw [hz, ← sq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.63661977236758134308)]
    calc _ ≤ (1.5707963267948967 * 0.63661977236758134308 : ℝ) ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  have a := x2_law z0 z1
  have zz : |z' - z| ≤ 1 / 1000000000 := by
    have p1 := pi_gt_d20
    have p2 := pi_lt_d20
    have p3 : |2 / π - 0.63661977236758134308| ≤ 1 / 100000000000 := by
      rw [abs_le]
      constructor
      · have : (0.6366197723675 : ℝ) ≤ 2 / π := by rw [le_div_iff₀ pi_pos]; nlinarith
        linarith
      · have : 2 / π ≤ (0.6366197723676 : ℝ) := by rw [div_le_iff₀ pi_pos]; nlinarith
        linarith
    have p4 : 0 ≤ 2 / π := by positivity
    have p5 := (abs_le.mp p3).2
    rw [hz', hz, show (φ * (2 / π)) ^ 2 - (φ * 0.63661977236758134308) ^ 2 =
      φ * φ * ((2 / π - 0.63661977236758134308) * (2 / π + 0.63661977236758134308)) by ring, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 / π + 0.63661977236758134308)]
    refine le_trans (b := 1.5707963267948967 * 1.5707963267948967 * (1 / 100000000000 * 2)) ?_ (by norm_num)
    gcongr
    linarith
  have zz' := abs_le.mp zz
  have z0' : 0 ≤ z' := by rw [hz']; positivity
  have z1' : z' ≤ 1 := by
    have : |φ * (2 / π)| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
      calc _ ≤ π / 2 * (2 / π) := by gcongr
        _ = 1 := by field_simp
    rw [hz', ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
  have dS := (x2_lipL (z := z') (z' := z) (r := 1000001 / 1000000) (by rw [abs_of_nonneg z0']; push_cast; linarith)
    (by rw [abs_of_nonneg z0]; push_cast; exact z1) slopeL).trans
    (mul_le_mul zz ((Rat.cast_le (K := ℝ)).mpr x2_lip_check) (by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ lipL (1000001 / 1000000) slopeL)) (by norm_num))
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
  generalize ev z' slopeL = S' at *
  push_cast at dS
  have dS' := abs_le.mp dS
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
  have e1 : |S * q - 1| ≤ 378 / 100000000 := by
    have := mul_le_mul_of_nonneg_left (show 199 / 100 ≤ S * q + 1 by linarith) (abs_nonneg (S * q - 1))
    linarith
  have q1 : q ≤ 1 := le_of_sq_le_sq (by rw [s2, one_pow]; linarith [sq_nonneg (sin φ)]) zero_le_one
  refine ⟨S' * q - 1, ?_, d.congr_deriv (by field_simp; ring)⟩
  rw [show S' * q - 1 = (S * q - 1) + (S' - S) * q by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos s0]
  have : |S' - S| * q ≤ 1 / 1000000000 * 10 * 1 := by gcongr
  linarith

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
unit of length on the ground, are such that `v` is the quarter turn of `u` up to `ε |u|`, and `|u|` is `k0` up to
`ε k0`. `P` and `M` are the lengths on the ground of one radian of longitude and of one radian of latitude, in semi-major
axes. -/
def NearConformal {ε' : Type} (f : ℝ → ℝ → Except ε' (ℝ × ℝ)) (P M lam phi k0 ε : ℝ) : Prop :=
  0 < k0 ∧ ∃ X Y : ℝ → ℝ → ℝ, (∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok (X z.1 z.2, Y z.1 z.2)) ∧
    ∃ ux uy vx vy k : ℝ,
      HasDerivAt (fun l => X l phi) ux lam ∧ HasDerivAt (fun l => Y l phi) uy lam ∧
      HasDerivAt (fun p => X lam p) vx phi ∧ HasDerivAt (fun p => Y lam p) vy phi ∧
      |k - k0| ≤ ε * k0 ∧ (ux / P) ^ 2 + (uy / P) ^ 2 = k ^ 2 ∧
      (vx / M + uy / P) ^ 2 + (vy / M - ux / P) ^ 2 ≤ (ε * k) ^ 2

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

theorem x2_gk {g k K : ℝ} (hK : 0 < K) (g0 : 1 - 1 / 10000000 ≤ g) (g1 : g ≤ 1 + 1 / 10000000) (h : |k - K| ≤ 9 / 1000000 * K) :
    |g * k - K| ≤ 1 / 100000 * K := by
  obtain ⟨a1, a2⟩ := abs_le.mp h
  have k0 : 0 ≤ k := by linarith
  have b1 := mul_le_mul_of_nonneg_right g0 k0
  have b2 := mul_le_mul_of_nonneg_right g1 k0
  rw [abs_le]
  constructor <;> linarith

/-- From a map of the sphere to the hemisphere that keeps (`σ = 1`) or mirrors (`σ = -1`) angles, to the square. -/
theorem x2_square {ε' : Type} {f : ℝ → ℝ → Except ε' (ℝ × ℝ)} {u s : ℝ → ℝ → ℝ}
    {lam phi w ρ σ c d g x0 y0 ul sl up sp K P M F : ℝ} (hc : 0 < P) (hM : 0 < M) (hF : 0 < F) (hw : 0 < w)
    (h : w ^ 2 = 1 - u lam phi ^ 2 - s lam phi ^ 2) (r0 : 0 < ρ) (r1 : ρ ≤ 1)
    (hη : 2 * (1 - ρ ^ 2) ≤ 1 / 10000000 * w ^ 4) (hσ : σ ^ 2 = 1) (hg : c ^ 2 + d ^ 2 = (F * g) ^ 2)
    (g0 : 1 - 1 / 10000000 ≤ g) (g1 : g ≤ 1 + 1 / 10000000) (hul : HasDerivAt (fun l => u l phi) ul lam)
    (hsl : HasDerivAt (fun l => s l phi) sl lam) (hup : HasDerivAt (fun p => u lam p) up phi)
    (hsp : HasDerivAt (fun p => s lam p) sp phi)
    (e1 : up / M = σ * (-(u lam phi * s lam phi * (ul / P) + (1 - u lam phi ^ 2) * (sl / P)) / w))
    (e2 : sp / M = σ * (((1 - s lam phi ^ 2) * (ul / P) + u lam phi * s lam phi * (sl / P)) / w)) (hK : 0 < K)
    (e3 : ((ul / P) ^ 2 + (sl / P) ^ 2 +
      ((u lam phi * (ul / P) + s lam phi * (sl / P)) / w) ^ 2) / rr (u lam phi) (s lam phi) = K ^ 2)
    (hf : ∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok
      (x0 + (c * ell (amp (ρ * u z.1 z.2) (ρ * s z.1 z.2)) - σ * d * ell (amp (ρ * s z.1 z.2) (ρ * u z.1 z.2))),
       y0 + (d * ell (amp (ρ * u z.1 z.2) (ρ * s z.1 z.2)) + σ * c * ell (amp (ρ * s z.1 z.2) (ρ * u z.1 z.2))))) :
    NearConformal f P M lam phi (F * K) (1 / 100000) := by
  obtain ⟨a, ha⟩ : ∃ a, a = ul / P := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = sl / P := ⟨_, rfl⟩
  have ha' : ρ * ul = P * (ρ * a) := by rw [ha]; field_simp
  have hu' : ρ * up = M * (ρ * (up / M)) := by field_simp
  have hs' : ρ * sp = M * (ρ * (sp / M)) := by field_simp
  have hb' : ρ * sl = P * (ρ * b) := by rw [hb]; field_simp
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
  rw [hu', hs', x2_rate_smul] at P1 P2
  refine ⟨mul_pos hF hK, fun l p => x0 + (c * ell (amp (ρ * u l p) (ρ * s l p)) - σ * d * ell (amp (ρ * s l p) (ρ * u l p))),
    fun l p => y0 + (d * ell (amp (ρ * u l p) (ρ * s l p)) + σ * c * ell (amp (ρ * s l p) (ρ * u l p))), hf, _, _, _, _, F * (g * k), ((L1.const_mul c).fun_sub (L2.const_mul (σ * d))).const_add x0,
    ((L1.const_mul d).fun_add (L2.const_mul (σ * c))).const_add y0,
    ((P1.const_mul c).fun_sub (P2.const_mul (σ * d))).const_add x0,
    ((P1.const_mul d).fun_add (P2.const_mul (σ * c))).const_add y0, ?_, ?_, ?_⟩
  · rw [← mul_sub, abs_mul, abs_of_pos hF, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (x2_gk hK g0 g1 k1) hF.le
  all_goals
    generalize rate (ρ * u lam phi) (ρ * s lam phi) (ρ * a) (ρ * b) = A1 at *
    generalize rate (ρ * s lam phi) (ρ * u lam phi) (ρ * b) (ρ * a) = A2 at *
    generalize rate (ρ * u lam phi) (ρ * s lam phi) (ρ * (up / M)) (ρ * (sp / M)) = B1 at *
    generalize rate (ρ * s lam phi) (ρ * u lam phi) (ρ * (sp / M)) (ρ * (up / M)) = B2 at *
  · have z1 : (c * ((1 + δ1) * (P * A1)) - σ * d * ((1 + δ2) * (P * A2))) / P =
        c * ((1 + δ1) * A1) - σ * d * ((1 + δ2) * A2) := by field_simp
    have z2 : (d * ((1 + δ1) * (P * A1)) + σ * c * ((1 + δ2) * (P * A2))) / P =
        d * ((1 + δ1) * A1) + σ * c * ((1 + δ2) * A2) := by field_simp
    rw [z1, z2, show F * (g * k) = F * g * k by ring, mul_pow, ← k2, ← hg]
    linear_combination (c ^ 2 + d ^ 2) * ((1 + δ2) * A2) ^ 2 * hσ
  · have z1 : (c * ((1 + δ1) * (P * A1)) - σ * d * ((1 + δ2) * (P * A2))) / P =
        c * ((1 + δ1) * A1) - σ * d * ((1 + δ2) * A2) := by field_simp
    have z2 : (d * ((1 + δ1) * (P * A1)) + σ * c * ((1 + δ2) * (P * A2))) / P =
        d * ((1 + δ1) * A1) + σ * c * ((1 + δ2) * A2) := by field_simp
    have z5 : (c * ((1 + δ1) * (M * B1)) - σ * d * ((1 + δ2) * (M * B2))) / M =
        c * ((1 + δ1) * B1) - σ * d * ((1 + δ2) * B2) := by field_simp
    have z6 : (d * ((1 + δ1) * (M * B1)) + σ * c * ((1 + δ2) * (M * B2))) / M =
        d * ((1 + δ1) * B1) + σ * c * ((1 + δ2) * B2) := by field_simp
    rw [z1, z2, z5, z6, show 1 / 100000 * (F * (g * k)) = F * g * (1 / 100000 * k) by ring, mul_pow (F * g), ← hg]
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

theorem x2_neg {r x : ℝ} (h : 0 < r) : r * x < 0 ↔ x < 0 :=
  ⟨fun k => by by_contra q; exact absurd (mul_nonneg h.le (not_lt.mp q)) (not_le.mpr k), fun k => mul_neg_of_pos_of_neg h k⟩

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

/-! ## The square seen from the isometric latitude -/

theorem x2_half_tanh (y : ℝ) : tan (1 / 2 * arcsin (tanh y)) = tanh (y / 2) := by
  obtain ⟨T, hT⟩ : ∃ T, T = tanh (y / 2) := ⟨_, rfl⟩
  have c := cosh_pos (y / 2)
  have e : tanh y = 2 * T / (1 + T ^ 2) := by
    rw [hT, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, show y = 2 * (y / 2) by ring, sinh_two_mul, cosh_two_mul,
      show 2 * (y / 2) / 2 = y / 2 by ring]
    field_simp
  have b : |T| < 1 := by
    rw [hT, tanh_eq_sinh_div_cosh, ← sq_lt_one_iff_abs_lt_one, div_pow, div_lt_one (by positivity)]
    linarith [cosh_sq (y / 2)]
  have a1 : arctan T < π / 4 := by rw [← arctan_one]; exact arctan_strictMono (abs_lt.mp b).2
  have a2 : -(π / 4) < arctan T := by rw [← arctan_one, ← arctan_neg]; exact arctan_strictMono (abs_lt.mp b).1
  have s : sin (2 * arctan T) = tanh y := by
    have q : 0 < 1 + T ^ 2 := by positivity
    rw [sin_two_mul, sin_arctan, cos_arctan, e, show ∀ a b : ℝ, 2 * (T / a) * (1 / b) = 2 * T / (a * b) by intros; ring,
      mul_self_sqrt q.le]
  rw [← s, arcsin_sin (by linarith) (by linarith), show 1 / 2 * (2 * arctan T) = arctan T by ring, tan_arctan, hT]

/-- What the kernel of the square draws at the longitude and latitude of the hemisphere of sines `P`, `Z`. -/
noncomputable def turned (P Z : ℝ) : ℝ × ℝ :=
  ((Gen.projections.spilhaus.RSQRT2 : ℝ) * (ell (amp (1 / √2 * P + 1 / √2 * Z) (1 / √2 * Z - 1 / √2 * P)) -
      ell (amp (1 / √2 * Z - 1 / √2 * P) (1 / √2 * P + 1 / √2 * Z))),
   (Gen.projections.spilhaus.RSQRT2 : ℝ) * (ell (amp (1 / √2 * P + 1 / √2 * Z) (1 / √2 * Z - 1 / √2 * P)) +
      ell (amp (1 / √2 * Z - 1 / √2 * P) (1 / √2 * P + 1 / √2 * Z))))

theorem x2_ell_spilhaus (φ : ℝ) : Gen.projections.spilhaus.ell_int_5 φ = ell φ := rfl

theorem x2_sech (y : ℝ) : tanh y ^ 2 + (1 / cosh y) ^ 2 = 1 := by
  have := cosh_pos y
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  linarith [cosh_sq y]

open Gen.projections.spilhaus in
theorem x2_ws2_draw {L y : ℝ} (hL : |L| < π) : adams_ws2_forward L (arcsin (tanh y)) =
    .ok (turned (1 / cosh (y / 2) * sin (1 / 2 * L)) (tanh (y / 2))) := by
  have cl := cos_pos' (φ := 1 / 2 * L) (by rw [abs_mul, abs_of_pos one_half_pos]; linarith)
  have cy := cosh_pos (y / 2)
  have se := x2_sech (y / 2)
  obtain ⟨z, hz⟩ : ∃ z, z = tanh (y / 2) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 1 / cosh (y / 2) * sin (1 / 2 * L) := ⟨_, rfl⟩
  have hw : 0 < 1 / cosh (y / 2) * cos (1 / 2 * L) := by positivity
  have h : (1 / cosh (y / 2) * cos (1 / 2 * L)) ^ 2 = 1 - a ^ 2 - z ^ 2 := by
    rw [ha, hz]; linear_combination (1 / cosh (y / 2)) ^ 2 * sin_sq_add_cos_sq (1 / 2 * L) + se
  have q : (0 : ℝ) < √2 := by positivity
  have q2 := sq_sqrt (zero_le_two (α := ℝ))
  obtain ⟨U, hU⟩ : ∃ U, U = 1 / √2 * a + 1 / √2 * z := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1 / √2 * z - 1 / √2 * a := ⟨_, rfl⟩
  have e1 : a = (U - S) / √2 := by rw [hU, hS]; field_simp; rw [q2]; ring
  have e2 : z = (U + S) / √2 := by rw [hU, hS]; field_simp; rw [q2]; ring
  have h' : (1 / cosh (y / 2) * cos (1 / 2 * L)) ^ 2 = 1 - U ^ 2 - S ^ 2 := by
    have : U ^ 2 + S ^ 2 = a ^ 2 + z ^ 2 := by rw [e1, e2, div_pow, div_pow, q2]; ring
    linarith
  obtain ⟨a1, a2, a3, a4⟩ := x2_arcs hw h'
  obtain ⟨r2, r0, m, p, t⟩ := x2_rr hw h'
  obtain ⟨-, b2, b3, b4⟩ := x2_stage hw h'
  have p' : 0 < tt U S + rr U S := by linarith
  rw [ite_eq_left p'] at b2
  rw [← e1, ← e2] at a1 a2
  rw [← e1] at a3
  rw [← e2] at a4
  have s1 := x2_signed (p := z + a < 0) (U := U) (S := S) hw h' rfl
    (by rw [show z + a = √2 * U by rw [hU]; field_simp; ring, x2_neg q])
  have s2 := x2_signed (p := z - a < 0) (U := S) (S := U) hw (h'.trans (by ring)) rfl
    (by rw [show z - a = √2 * S by rw [hS]; field_simp, x2_neg q])
  have ca : cos (arcsin z) = 1 / cosh (y / 2) := by
    rw [cos_arcsin, hz, show 1 - tanh (y / 2) ^ 2 = (1 / cosh (y / 2)) ^ 2 by linarith, sqrt_sq (by positivity)]
  unfold adams_ws2_forward domain_err turned
  rw [← ha, ← hz, ← hU, ← hS, ← s1, ← s2]
  simp only [num_tan, num_cos, num_sin, num_sqrt, num_abs, num_min, num_max, show (0.5 : ℝ) = 1 / 2 by norm_num,
    show (0.0 : ℝ) = 0 by norm_num, show (1.0 : ℝ) = 1 by norm_num, x2_half_tanh, ← hz]
  rw [LotA.aasin_ok (a4.trans (by norm_num)), LotA.aacos_ok (a4.trans (by norm_num))]
  simp only [Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, ca, ← ha]
  rw [LotA.aacos_ok (a3.trans (by norm_num))]
  simp only [a1, a2]
  rw [min_eq_left (by linarith), max_eq_left p'.le, b2, ← add_sub_assoc, LotA.aasin_ok (b3.trans (by norm_num)),
    LotA.aasin_ok (b4.trans (by norm_num))]
  simp only [decide_eq_true_eq, x2_ell_spilhaus]
  by_cases h1 : z + a < 0 <;> by_cases h2 : z - a < 0 <;> simp only [h1, h2, ite_true, ite_false]

open Gen.projmath

/-! ## The turn and the conformal latitude -/

theorem x2_arg {C D : ℝ → ℝ} {c d t : ℝ} (hC : HasDerivAt C c t) (hD : HasDerivAt D d t) (h : 0 < C t ∨ D t ≠ 0) :
    HasDerivAt (fun s => Complex.arg ⟨C s, D s⟩) ((C t * d - D t * c) / (C t ^ 2 + D t ^ 2)) t := by
  have hf : HasDerivAt (fun s => (⟨C s, D s⟩ : ℂ)) (⟨c, d⟩ : ℂ) t := by
    have := hC.ofReal_comp.add (hD.ofReal_comp.mul_const Complex.I)
    have e : ∀ x y : ℝ, (⟨x, y⟩ : ℂ) = (x : ℂ) + y * Complex.I := fun x y => Complex.mk_eq_add_mul_I x y
    simp only [e]
    exact this
  have hl := hf.clog_real (show (⟨C t, D t⟩ : ℂ) ∈ Complex.slitPlane from h)
  have := (Complex.imCLM.hasFDerivAt (x := Complex.log ⟨C t, D t⟩)).comp_hasDerivAt t hl
  refine (this.congr_of_eventuallyEq (Eventually.of_forall fun s => (Complex.log_im _).symm)).congr_deriv ?_
  show ((⟨c, d⟩ : ℂ) / ⟨C t, D t⟩).im = _
  rw [Complex.div_im, Complex.normSq_mk]
  simp only
  rw [← sq, ← sq]
  ring

theorem x2_rows {p1 p2 p3 q1 q2 q3 m1 m2 m3 : ℝ}
    (e1 : m1 = p2 * q3 - p3 * q2) (e2 : m2 = p3 * q1 - p1 * q3) (e3 : m3 = p1 * q2 - p2 * q1)
    (hp : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1) (hq : q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1) (hpq : p1 * q1 + p2 * q2 + p3 * q3 = 0)
    {X Y z : ℝ} (h : X ^ 2 + Y ^ 2 + z ^ 2 = 1) :
    m1 ^ 2 + m2 ^ 2 + m3 ^ 2 = 1 ∧
    (p1 * X + p2 * Y + p3 * z) ^ 2 + (q1 * X + q2 * Y + q3 * z) ^ 2 = 1 - (m1 * X + m2 * Y + m3 * z) ^ 2 := by
  have c1 : p1 ^ 2 + q1 ^ 2 + m1 ^ 2 = 1 := by
    rw [e1]
    linear_combination (p2 ^ 2 + p3 ^ 2) * hq + (1 - q1 ^ 2) * hp - (p2 * q2 + p3 * q3 - p1 * q1) * hpq
  have c2 : p2 ^ 2 + q2 ^ 2 + m2 ^ 2 = 1 := by
    rw [e2]
    linear_combination (p1 ^ 2 + p3 ^ 2) * hq + (1 - q2 ^ 2) * hp - (p1 * q1 + p3 * q3 - p2 * q2) * hpq
  have c3 : p3 ^ 2 + q3 ^ 2 + m3 ^ 2 = 1 := by
    rw [e3]
    linear_combination (p1 ^ 2 + p2 ^ 2) * hq + (1 - q3 ^ 2) * hp - (p1 * q1 + p2 * q2 - p3 * q3) * hpq
  have d1 : p1 * p2 + q1 * q2 + m1 * m2 = 0 := by
    rw [e1, e2]
    linear_combination -(p1 * p2) * hq - q1 * q2 * hp + (p1 * q2 + p2 * q1) * hpq
  have d2 : p1 * p3 + q1 * q3 + m1 * m3 = 0 := by
    rw [e1, e3]
    linear_combination -(p1 * p3) * hq - q1 * q3 * hp + (p1 * q3 + p3 * q1) * hpq
  have d3 : p2 * p3 + q2 * q3 + m2 * m3 = 0 := by
    rw [e2, e3]
    linear_combination -(p2 * p3) * hq - q2 * q3 * hp + (p2 * q3 + p3 * q2) * hpq
  constructor
  · linear_combination c1 + c2 + c3 - hp - hq
  · linear_combination X ^ 2 * c1 + Y ^ 2 * c2 + z ^ 2 * c3 + 2 * X * Y * d1 + 2 * X * z * d2 + 2 * Y * z * d3 + h

/-- A rotation of the sphere, seen by the map (longitude, isometric latitude): both coordinates of the turned point,
`arg(C + i D)` and `artanh S`, satisfy the Cauchy-Riemann equations in the longitude and in the latitude. `Z` and `R`
are the sine and the cosine of the latitude on that sphere, the rows of the rotation are `p`, `q`, `m = p × q`. -/
theorem x2_rotation {Z R : ℝ → ℝ} {lam phi α β p1 p2 p3 q1 q2 q3 m1 m2 m3 : ℝ}
    (hZ : HasDerivAt Z (R phi ^ 2 * β) phi) (hR : HasDerivAt R (-(Z phi * R phi * β)) phi)
    (hu : Z phi ^ 2 + R phi ^ 2 = 1) (e1 : m1 = p2 * q3 - p3 * q2) (e2 : m2 = p3 * q1 - p1 * q3)
    (e3 : m3 = p1 * q2 - p2 * q1) (hp : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 1) (hq : q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1)
    (hpq : p1 * q1 + p2 * q2 + p3 * q3 = 0) (S C D : ℝ → ℝ → ℝ)
    (hS : ∀ l p, S l p = m1 * (R p * cos (l * α)) + m2 * (R p * sin (l * α)) + m3 * Z p)
    (hC : ∀ l p, C l p = p1 * (R p * cos (l * α)) + p2 * (R p * sin (l * α)) + p3 * Z p)
    (hD : ∀ l p, D l p = q1 * (R p * cos (l * α)) + q2 * (R p * sin (l * α)) + q3 * Z p)
    (off : 0 < C lam phi ∨ D lam phi ≠ 0) :
    ∃ G H : ℝ, S lam phi ^ 2 < 1 ∧ C lam phi ^ 2 + D lam phi ^ 2 = 1 - S lam phi ^ 2 ∧
      HasDerivAt (fun l => artanh (S l phi)) (α * G) lam ∧
      HasDerivAt (fun l => Complex.arg ⟨C l phi, D l phi⟩) (α * H) lam ∧
      HasDerivAt (fun p => artanh (S lam p)) (H * β) phi ∧
      HasDerivAt (fun p => Complex.arg ⟨C lam p, D lam p⟩) (-(G * β)) phi ∧
      G ^ 2 + H ^ 2 = R phi ^ 2 / (1 - S lam phi ^ 2) := by
  have hl : HasDerivAt (fun l : ℝ => l * α) α lam := by simpa using (hasDerivAt_id lam).mul_const α
  have dl : ∀ (F : ℝ → ℝ → ℝ) (a b c : ℝ),
      (∀ l p, F l p = a * (R p * cos (l * α)) + b * (R p * sin (l * α)) + c * Z p) →
      HasDerivAt (fun l => F l phi) (α * (b * (R phi * cos (lam * α)) - a * (R phi * sin (lam * α)))) lam := by
    intro F a b c hF
    simp only [hF]
    exact ((((hl.cos.const_mul (R phi)).const_mul a).add ((hl.sin.const_mul (R phi)).const_mul b)).add_const _).congr_deriv
      (by ring)
  have dp : ∀ (F : ℝ → ℝ → ℝ) (a b c : ℝ),
      (∀ l p, F l p = a * (R p * cos (l * α)) + b * (R p * sin (l * α)) + c * Z p) →
      HasDerivAt (fun p => F lam p)
        ((c * R phi ^ 2 - Z phi * (a * (R phi * cos (lam * α)) + b * (R phi * sin (lam * α)))) * β) phi := by
    intro F a b c hF
    simp only [hF]
    exact ((((hR.mul_const (cos (lam * α))).const_mul a).add ((hR.mul_const (sin (lam * α))).const_mul b)).add
      (hZ.const_mul c)).congr_deriv (by ring)
  have S1 := dl S _ _ _ hS
  have C1 := dl C _ _ _ hC
  have D1 := dl D _ _ _ hD
  have S2 := dp S _ _ _ hS
  have C2 := dp C _ _ _ hC
  have D2 := dp D _ _ _ hD
  have hr : (R phi * cos (lam * α)) ^ 2 + (R phi * sin (lam * α)) ^ 2 = R phi ^ 2 := by
    linear_combination R phi ^ 2 * sin_sq_add_cos_sq (lam * α)
  have vS := hS lam phi
  have vC := hC lam phi
  have vD := hD lam phi
  generalize R phi * cos (lam * α) = X at S1 C1 D1 S2 C2 D2 hr vS vC vD
  generalize R phi * sin (lam * α) = Y at S1 C1 D1 S2 C2 D2 hr vS vC vD
  have hxyz : X ^ 2 + Y ^ 2 + Z phi ^ 2 = 1 := by linarith
  obtain ⟨hm, hlen⟩ := x2_rows e1 e2 e3 hp hq hpq hxyz
  rw [← vS, ← vC, ← vD] at hlen
  have hpos : 0 < C lam phi ^ 2 + D lam phi ^ 2 := by
    rcases off with h | h <;> positivity
  have hS1 : |S lam phi| < 1 := abs_lt_of_sq_lt_sq (by linarith) one_pos.le
  have hne : 1 - S lam phi ^ 2 ≠ 0 := by rw [← hlen]; exact hpos.ne'
  refine ⟨(m2 * X - m1 * Y) / (1 - S lam phi ^ 2), (m3 - Z phi * S lam phi) / (1 - S lam phi ^ 2), by linarith, hlen,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ((hasDerivAt_artanh hS1).comp lam S1).congr_deriv ?_
    ring
  · refine (x2_arg C1 D1 off).congr_deriv ?_
    rw [hlen, mul_div_assoc']
    congr 1
    rw [vC, vD, vS, e1, e2, e3]
    linear_combination (α * (p1 * q2 - p2 * q1)) * hxyz
  · refine ((hasDerivAt_artanh hS1).comp phi S2).congr_deriv ?_
    rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div]
    congr 1
    rw [vS, ← hr]
    linear_combination (β * m3) * hxyz
  · refine (x2_arg C2 D2 off).congr_deriv ?_
    rw [hlen, div_mul_eq_mul_div, ← neg_div]
    congr 1
    rw [vC, vD, ← hr, e1, e2]
    linear_combination (-β * ((p3 * q1 - p1 * q3) * X - (p2 * q3 - p3 * q2) * Y)) * hxyz
  · have key : (m2 * X - m1 * Y) ^ 2 + (m3 - Z phi * S lam phi) ^ 2 = R phi ^ 2 * (1 - S lam phi ^ 2) := by
      rw [← hr, vS]
      linear_combination (X ^ 2 + Y ^ 2) * hm + ((m1 * X + m2 * Y + m3 * Z phi) ^ 2 - m3 ^ 2) * hxyz
    rw [div_pow, div_pow, ← add_div, key]
    field_simp

/-- The sine and the cosine of the latitude whose isometric latitude is `b`. -/
theorem x2_iso_sphere {b : ℝ → ℝ} {β phi : ℝ} (hb : HasDerivAt b β phi) :
    HasDerivAt (fun p => tanh (b p)) ((1 / cosh (b phi)) ^ 2 * β) phi ∧
    HasDerivAt (fun p => 1 / cosh (b p)) (-(tanh (b phi) * (1 / cosh (b phi)) * β)) phi ∧
    tanh (b phi) ^ 2 + (1 / cosh (b phi)) ^ 2 = 1 := by
  have hc := cosh_pos (b phi)
  have hs := cosh_sq (b phi)
  refine ⟨?_, ?_, ?_⟩
  · have := hb.sinh.div hb.cosh hc.ne'
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun p => tanh_eq_sinh_div_cosh _)).congr_deriv ?_
    field_simp
    linear_combination β * hs
  · refine ((hasDerivAt_const phi (1 : ℝ)).div hb.cosh hc.ne').congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    ring
  · rw [tanh_eq_sinh_div_cosh]
    field_simp
    linarith

/-- The unit lengths of the ellipsoid on a parallel and on a meridian, over the semi-major axis. -/
noncomputable def par (e phi : ℝ) : ℝ := cos phi / √(1 - e ^ 2 * sin phi ^ 2)
noncomputable def mer (e phi : ℝ) : ℝ := (1 - e ^ 2) / √(1 - e ^ 2 * sin phi ^ 2) ^ 3

theorem x2_par_mer {e phi : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (h : |phi| < π / 2) :
    0 < par e phi ∧ 0 < mer e phi ∧ (1 - e ^ 2) / (cos phi * (1 - e ^ 2 * sin phi ^ 2)) = mer e phi / par e phi := by
  obtain ⟨p, q⟩ := denom_pos h0 h1 phi
  have hc := cos_pos' h
  have hw := sqrt_pos.mpr (p.trans_le q)
  have h2 := sq_sqrt (p.trans_le q).le
  unfold par mer
  refine ⟨by positivity, by positivity, ?_⟩
  generalize √(1 - e ^ 2 * sin phi ^ 2) = w at hw h2 ⊢
  rw [← h2]
  field_simp

theorem x2_loop {ε : Type} (x : ℝ) (c : ℝ → Prop) [DecidablePred c] (g : ℝ → ℝ) (h : c x → ¬ c (g x)) :
    (forIn [:Rs.loopFuel] x (fun _ r => if ¬ c r then .ok (ForInStep.done r) else .ok (ForInStep.yield (g r))) : Except ε ℝ) =
      .ok (if c x then g x else x) := by
  obtain ⟨n, hn⟩ : ∃ n, Std.Legacy.Range.size [:Rs.loopFuel] = n + 1 + 1 := ⟨999998, by simp [Rs.loopFuel, Std.Legacy.Range.size]⟩
  rw [Std.Legacy.Range.forIn_eq_forIn_range', hn, List.range'_succ, List.range'_succ]
  simp only [List.forIn_cons]
  by_cases h1 : c x
  · have h2 := h h1
    simp [h1, h2]
  · simp [h1]

theorem x2_arsinh_tan {p : ℝ} (h : |p| < π / 2) : arsinh (sin p / cos p) = artanh (sin p) := by
  have c := cos_pos' h
  have s := abs_lt.mp (abs_sin_lt_one h)
  rw [← arsinh_sinh (artanh (sin p)), sinh_artanh s, ← cos_eq_sqrt_one_sub_sin_sq (abs_lt.mp h).1.le (abs_lt.mp h).2.le]

open Gen.projections.spilhaus in
theorem x2_clat {e p : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (h : |p| < π / 2) :
    sin (conformal_lat p e) = tanh (Gen.projmath.iso e p) ∧ cos (conformal_lat p e) = 1 / cosh (Gen.projmath.iso e p) := by
  have k : ∀ b : ℝ, sin (arctan (sinh b)) = tanh b ∧ cos (arctan (sinh b)) = 1 / cosh b := by
    intro b
    have : √(1 + sinh b ^ 2) = cosh b := by rw [← cosh_sq', sqrt_sq (cosh_pos b).le]
    rw [sin_arctan, cos_arctan, this, tanh_eq_sinh_div_cosh]
    exact ⟨rfl, rfl⟩
  have d : conformal_lat p e = arctan (sinh (Gen.projmath.iso e p)) := by
    unfold conformal_lat Gen.projmath.iso Gen.projmath.shift
    num_goal
    rw [x2_arsinh_tan h]
    split
    · next he =>
      rw [he, zero_mul, sub_zero, ← x2_arsinh_tan h, sinh_arsinh, ← tan_eq_sin_div_cos,
        arctan_tan (abs_lt.mp h).1 (abs_lt.mp h).2]
      rfl
    · have hE := abs_lt.mp (e_sin_lt h0 h1 p)
      rw [show Num.atanh (e * sin p) = log ((1 + e * sin p) / (1 - e * sin p)) / 2 from rfl,
        artanh_eq_half_log ⟨hE.1.le, hE.2.le⟩, show ∀ x : ℝ, 1 / 2 * x = x / 2 by intro x; ring]
      rfl
  rw [d]
  exact k _

/-! ## The oblique square -/

theorem x2_tangent {Y Λ : ℝ → ℝ} {t y' x' : ℝ} (hY : HasDerivAt Y y' t) (hL : HasDerivAt Λ x' t) :
    HasDerivAt (fun t => tanh (Y t / 2)) ((1 / cosh (Y t / 2)) ^ 2 * y' / 2) t ∧
    HasDerivAt (fun t => 1 / cosh (Y t / 2) * sin (1 / 2 * Λ t)) (1 / cosh (Y t / 2) * cos (1 / 2 * Λ t) * x' / 2 -
      tanh (Y t / 2) * (1 / cosh (Y t / 2) * sin (1 / 2 * Λ t)) * y' / 2) t := by
  obtain ⟨z1, z2, -⟩ := x2_iso_sphere (hY.div_const 2)
  refine ⟨z1.congr_deriv (by ring), (z2.fun_mul (hL.const_mul (1 / 2)).sin).congr_deriv (by ring)⟩

/-- The map of the hemisphere of longitude `Λ / 2` and isometric latitude `Y / 2`, its disk turned by an eighth of a turn. -/
theorem x2_eighth {ε' : Type} {f : ℝ → ℝ → Except ε' (ℝ × ℝ)} {Y Λ : ℝ → ℝ → ℝ} {lam phi P M c d g F G H : ℝ} (hP : 0 < P)
    (hM : 0 < M) (hF : 0 < F) (hg : c ^ 2 + d ^ 2 = (F * g) ^ 2) (g0 : 1 - 1 / 10000000 ≤ g) (g1 : g ≤ 1 + 1 / 10000000)
    (y1 : HasDerivAt (fun l => Y l phi) G lam) (x1 : HasDerivAt (fun l => Λ l phi) H lam)
    (y2 : HasDerivAt (fun p => Y lam p) (H * (M / P)) phi) (x2 : HasDerivAt (fun p => Λ lam p) (-(G * (M / P))) phi)
    (hw : 0 < cos (1 / 2 * Λ lam phi)) (hGH : 0 < G ^ 2 + H ^ 2)
    (hf : ∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok
      (c * ell (amp (1 / √2 * (1 / cosh (Y z.1 z.2 / 2) * sin (1 / 2 * Λ z.1 z.2)) + 1 / √2 * tanh (Y z.1 z.2 / 2))
          (1 / √2 * tanh (Y z.1 z.2 / 2) - 1 / √2 * (1 / cosh (Y z.1 z.2 / 2) * sin (1 / 2 * Λ z.1 z.2)))) -
        d * ell (amp (1 / √2 * tanh (Y z.1 z.2 / 2) - 1 / √2 * (1 / cosh (Y z.1 z.2 / 2) * sin (1 / 2 * Λ z.1 z.2)))
          (1 / √2 * (1 / cosh (Y z.1 z.2 / 2) * sin (1 / 2 * Λ z.1 z.2)) + 1 / √2 * tanh (Y z.1 z.2 / 2))),
       d * ell (amp (1 / √2 * (1 / cosh (Y z.1 z.2 / 2) * sin (1 / 2 * Λ z.1 z.2)) + 1 / √2 * tanh (Y z.1 z.2 / 2))
          (1 / √2 * tanh (Y z.1 z.2 / 2) - 1 / √2 * (1 / cosh (Y z.1 z.2 / 2) * sin (1 / 2 * Λ z.1 z.2)))) +
        c * ell (amp (1 / √2 * tanh (Y z.1 z.2 / 2) - 1 / √2 * (1 / cosh (Y z.1 z.2 / 2) * sin (1 / 2 * Λ z.1 z.2)))
          (1 / √2 * (1 / cosh (Y z.1 z.2 / 2) * sin (1 / 2 * Λ z.1 z.2)) + 1 / √2 * tanh (Y z.1 z.2 / 2))))) :
    NearConformal f P M lam phi (F * (√(G ^ 2 + H ^ 2) / (2 * P * cosh (Y lam phi / 2)) /
      √√((1 / cosh (Y lam phi / 2) * cos (1 / 2 * Λ lam phi)) ^ 2 +
        (1 / cosh (Y lam phi / 2) * sin (1 / 2 * Λ lam phi) * tanh (Y lam phi / 2)) ^ 2))) (1 / 100000) := by
  have se := x2_sech (Y lam phi / 2)
  have cy := cosh_pos (Y lam phi / 2)
  obtain ⟨z1, p1⟩ := x2_tangent y1 x1
  obtain ⟨z2, p2⟩ := x2_tangent y2 x2
  have sc := sin_sq_add_cos_sq (1 / 2 * Λ lam phi)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 / √2 := ⟨_, rfl⟩
  have q2 : q ^ 2 = 1 / 2 := by rw [hq, div_pow, sq_sqrt zero_le_two, one_pow]
  simp only [← hq] at hf
  have w0 : 0 < 1 / cosh (Y lam phi / 2) * cos (1 / 2 * Λ lam phi) := by positivity
  have eR : 1 / cosh (Y lam phi / 2) = √(G ^ 2 + H ^ 2) / (2 * P * cosh (Y lam phi / 2)) * (2 * P / √(G ^ 2 + H ^ 2)) := by
    have := sqrt_pos.mpr hGH
    field_simp
  have hh : (1 / cosh (Y lam phi / 2) * cos (1 / 2 * Λ lam phi)) ^ 2 =
      1 - (q * (1 / cosh (Y lam phi / 2) * sin (1 / 2 * Λ lam phi)) + q * tanh (Y lam phi / 2)) ^ 2 -
      (q * tanh (Y lam phi / 2) - q * (1 / cosh (Y lam phi / 2) * sin (1 / 2 * Λ lam phi))) ^ 2 := by
    linear_combination (1 / cosh (Y lam phi / 2)) ^ 2 * sc + se +
      2 * ((1 / cosh (Y lam phi / 2) * sin (1 / 2 * Λ lam phi)) ^ 2 + tanh (Y lam phi / 2) ^ 2) * q2
  obtain ⟨-, rp, -⟩ := x2_rr w0 hh
  have er : √((1 / cosh (Y lam phi / 2) * cos (1 / 2 * Λ lam phi)) ^ 2 +
      (1 / cosh (Y lam phi / 2) * sin (1 / 2 * Λ lam phi) * tanh (Y lam phi / 2)) ^ 2) =
      rr (q * (1 / cosh (Y lam phi / 2) * sin (1 / 2 * Λ lam phi)) + q * tanh (Y lam phi / 2))
        (q * tanh (Y lam phi / 2) - q * (1 / cosh (Y lam phi / 2) * sin (1 / 2 * Λ lam phi))) := by
    unfold rr tt
    congr 1
    rw [hh]
    linear_combination (-(4 * q ^ 2 + 2) * (1 / cosh (Y lam phi / 2) * sin (1 / 2 * Λ lam phi) * tanh (Y lam phi / 2)) ^ 2) * q2
  rw [er]
  refine x2_square (u := fun l p => q * (1 / cosh (Y l p / 2) * sin (1 / 2 * Λ l p)) + q * tanh (Y l p / 2))
    (s := fun l p => q * tanh (Y l p / 2) - q * (1 / cosh (Y l p / 2) * sin (1 / 2 * Λ l p)))
    (w := 1 / cosh (Y lam phi / 2) * cos (1 / 2 * Λ lam phi)) (ρ := 1) (σ := 1) (c := c) (d := d) (g := g) (x0 := 0) (y0 := 0)
    hP hM hF w0 hh one_pos le_rfl (by rw [one_pow, sub_self, mul_zero]; positivity) (one_pow 2) hg g0 g1
    ((p1.const_mul q).fun_add (z1.const_mul q)) ((z1.const_mul q).fun_sub (p1.const_mul q))
    ((p2.const_mul q).fun_add (z2.const_mul q)) ((z2.const_mul q).fun_sub (p2.const_mul q)) ?_ ?_
    (by have := sqrt_pos.mpr hGH; positivity) ?_ ?_
  all_goals
    have h1 : (1 / cosh (Y lam phi / 2) * cos (1 / 2 * Λ lam phi)) ^ 2 +
      (1 / cosh (Y lam phi / 2) * sin (1 / 2 * Λ lam phi)) ^ 2 = (1 / cosh (Y lam phi / 2)) ^ 2 := by
      linear_combination (1 / cosh (Y lam phi / 2)) ^ 2 * sc
    generalize 1 / cosh (Y lam phi / 2) * cos (1 / 2 * Λ lam phi) = W at *
    generalize 1 / cosh (Y lam phi / 2) * sin (1 / 2 * Λ lam phi) = p at *
    generalize tanh (Y lam phi / 2) = Z at *
  · generalize 1 / cosh (Y lam phi / 2) = R at *
    have key : W * (q * (W * -G / 2 - Z * p * H / 2) + q * (R ^ 2 * H / 2)) =
        -((q * p + q * Z) * (q * Z - q * p) * (q * (W * H / 2 - Z * p * G / 2) + q * (R ^ 2 * G / 2)) +
          (1 - (q * p + q * Z) ^ 2) * (q * (R ^ 2 * G / 2) - q * (W * H / 2 - Z * p * G / 2))) := by
      linear_combination q * G / 2 * (-h1 - p ^ 2 * se) + q * (W * H / 2 - Z * p * G / 2) * se +
        2 * (q * p + q * Z) * (Z * (W * H / 2 - Z * p * G / 2) - p * (R ^ 2 * G / 2)) * q2
    rw [show ∀ A B C : ℝ, 1 * (-(A * (B / P) + C * ((q * (R ^ 2 * G / 2) - q * (W * H / 2 - Z * p * G / 2)) / P)) / W) =
      -(A * B + C * (q * (R ^ 2 * G / 2) - q * (W * H / 2 - Z * p * G / 2))) / (P * W) by intro A B C; field_simp,
      ← key]
    field_simp
  · generalize 1 / cosh (Y lam phi / 2) = R at *
    have key : W * (q * (R ^ 2 * H / 2) - q * (W * -G / 2 - Z * p * H / 2)) =
        (1 - (q * Z - q * p) ^ 2) * (q * (W * H / 2 - Z * p * G / 2) + q * (R ^ 2 * G / 2)) +
          (q * p + q * Z) * (q * Z - q * p) * (q * (R ^ 2 * G / 2) - q * (W * H / 2 - Z * p * G / 2)) := by
      linear_combination q * (W * H / 2 - Z * p * G / 2) * se - q * G / 2 * (-h1 - p ^ 2 * se) +
        2 * (q * Z - q * p) * (Z * (W * H / 2 - Z * p * G / 2) - p * (R ^ 2 * G / 2)) * q2
    rw [show ∀ A B C : ℝ, 1 * ((A * (B / P) + C * ((q * (R ^ 2 * G / 2) - q * (W * H / 2 - Z * p * G / 2)) / P)) / W) =
      (A * B + C * (q * (R ^ 2 * G / 2) - q * (W * H / 2 - Z * p * G / 2))) / (P * W) by intro A B C; field_simp,
      ← key]
    field_simp
  · rw [div_pow (√(G ^ 2 + H ^ 2) / (2 * P * cosh (Y lam phi / 2))), sq_sqrt rp.le]
    congr 1
    rw [show √(G ^ 2 + H ^ 2) / (2 * P * cosh (Y lam phi / 2)) = √(G ^ 2 + H ^ 2) * (1 / cosh (Y lam phi / 2)) / (2 * P) by
      field_simp, div_pow (√(G ^ 2 + H ^ 2) * (1 / cosh (Y lam phi / 2))), mul_pow (√(G ^ 2 + H ^ 2)), sq_sqrt hGH.le]
    generalize 1 / cosh (Y lam phi / 2) = R at *
    have m : (q * p + q * Z) * ((q * (W * H / 2 - Z * p * G / 2) + q * (R ^ 2 * G / 2)) / P) +
        (q * Z - q * p) * ((q * (R ^ 2 * G / 2) - q * (W * H / 2 - Z * p * G / 2)) / P) =
        W * ((p * H + Z * W * G) / (2 * P)) := by
      field_simp
      linear_combination 2 * (p * (W * H - Z * p * G) + Z * R ^ 2 * G) * q2 - Z * G * h1
    have n : 4 * ((q * (W * H / 2 - Z * p * G / 2) + q * (R ^ 2 * G / 2)) ^ 2 +
        (q * (R ^ 2 * G / 2) - q * (W * H / 2 - Z * p * G / 2)) ^ 2) + (p * H + Z * W * G) ^ 2 = (G ^ 2 + H ^ 2) * R ^ 2 := by
      linear_combination 2 * ((W * H - Z * p * G) ^ 2 + (R ^ 2 * G) ^ 2) * q2 + (H ^ 2 + G ^ 2 * Z ^ 2) * h1 +
        G ^ 2 * R ^ 2 * se
    rw [m, mul_div_cancel_left₀ _ w0.ne', ← n, show ∀ x y v : ℝ, (x / P) ^ 2 + (y / P) ^ 2 + (v / (2 * P)) ^ 2 =
      (4 * (x ^ 2 + y ^ 2) + v ^ 2) / (2 * P) ^ 2 by intro x y v; field_simp; ring]
  · filter_upwards [hf] with z hz
    rw [hz]
    simp only [zero_add, one_mul]

/-- What `forward` does: the turn of the conformal sphere, the longitude brought back within a half turn, the square, and a
similarity. -/
theorem x2_forward_form (o : Gen.projections.spilhaus.Spilhaus ℝ) {l p b s c d x : ℝ} (h0 : 0 ≤ o.e) (h1 : o.e < 1)
    (hp : |p| < π / 2) (hb : b = iso o.e p) (hs : s = o.sinalpha * tanh b - o.cosalpha * (1 / cosh b) * cos (l - o.lambda_0))
    (hc : c = o.sinalpha * (1 / cosh b) * cos (l - o.lambda_0) + o.cosalpha * tanh b)
    (hd : d = 1 / cosh b * sin (l - o.lambda_0)) (hx : x = o.beta + Complex.arg ⟨c, d⟩) (s1 : s ^ 2 < 1)
    (x1 : -π < x) (x2 : x < 3 * π) (x3 : x ≠ π) (F : ℝ) (hF : F = o.conformal_distortion * o.k0) (q : ℝ × ℝ)
    (hq : q = turned (1 / cosh (artanh s / 2) * sin (1 / 2 * if π < x then x - π * 2 else x)) (tanh (artanh s / 2))) :
    Gen.projections.spilhaus.Spilhaus.forward o l p =
      .ok (-(q.1 * o.cosrot + q.2 * o.sinrot) * F, -(q.1 * -o.sinrot + q.2 * o.cosrot) * F) := by
  obtain ⟨c1, c2⟩ := x2_clat h0 h1 hp
  have pp := pi_pos
  have t := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp s1)
  unfold Gen.projections.spilhaus.Spilhaus.forward
  num_goal
  rw [c1, c2, ← hb, ← hs, ← hc, ← hd, ← hx, ← hF]
  rw [LotA.aasin_ok ((abs_lt.mpr t).le.trans (by norm_num))]
  have l1 := x2_loop (ε := Gen.engine.TransformError) x (fun r => π < r) (fun r => r - π * 2) (fun _ => by
    simp only [not_lt]; linarith)
  have l2 := x2_loop (ε := Gen.engine.TransformError) (if π < x then x - π * 2 else x) (fun r => r < -π) (fun r => r + π * 2)
    (fun h => by split at h <;> linarith)
  have n : ¬ (if π < x then x - π * 2 else x) < -π := by split <;> linarith
  rw [ite_eq_right n] at l2
  have hL : |if π < x then x - π * 2 else x| < π := by
    rw [abs_lt]
    split
    · next h => constructor <;> linarith
    · next h => exact ⟨x1, lt_of_le_of_ne (not_lt.mp h) x3⟩
  have w := x2_ws2_draw (y := artanh s) hL
  rw [tanh_artanh t, ← hq] at w
  simp only [Gen.projections.spilhaus.domain_err, Except.mapError, l1, l2, w]

/-- **Spilhaus' ocean map is conformal on the ellipsoid**, to `1e-5`: perpendicular images of the meridian and of the parallel,
one scale, for any oblique aspect and rotation. Left out: the two poles of the globe, the two ends of the oblique axis, the border
of the square (`x = π`) and the half circle where the arc tangent of the source jumps (`D = 0`, `C ≤ 0`). `b` is the isometric
latitude, `S` the sine of the oblique latitude, `(C, D)` the direction of the oblique longitude, `L` that longitude on the square. -/
theorem x2_spilhaus_conformal (o : Gen.projections.spilhaus.Spilhaus ℝ) (ha : o.sinalpha ^ 2 + o.cosalpha ^ 2 = 1)
    (hr : o.cosrot ^ 2 + o.sinrot ^ 2 = 1) (hF : 0 < o.conformal_distortion * o.k0) (hβ0 : 0 < o.beta)
    (hβ1 : o.beta ≤ 2 * π) (h0 : 0 ≤ o.e) (h1 : o.e < 1) {lam phi b S C D x L y : ℝ} (h : |phi| < π / 2)
    (hb : b = iso o.e phi) (hS : S = o.sinalpha * tanh b - o.cosalpha * (1 / cosh b) * cos (lam - o.lambda_0))
    (hC : C = o.sinalpha * (1 / cosh b) * cos (lam - o.lambda_0) + o.cosalpha * tanh b)
    (hD : D = 1 / cosh b * sin (lam - o.lambda_0)) (off : 0 < C ∨ D ≠ 0) (hx : x = o.beta + Complex.arg ⟨C, D⟩)
    (cut : x ≠ π) (hL : L = if π < x then x - π * 2 else x) (hy : y = artanh S) :
    NearConformal (Gen.projections.spilhaus.Spilhaus.forward o) (par o.e phi) (mer o.e phi) lam phi
      (o.conformal_distortion * o.k0 * (√(1 / cosh b ^ 2 / (1 - S ^ 2)) / (2 * par o.e phi * cosh (y / 2)) /
        √√((1 / cosh (y / 2) * cos (1 / 2 * L)) ^ 2 + (1 / cosh (y / 2) * sin (1 / 2 * L) * tanh (y / 2)) ^ 2)))
      (1 / 100000) := by
  have pp := pi_pos
  obtain ⟨hP, hM, hPM⟩ := x2_par_mer h0 h1 h
  have hbd := hasDerivAt_iso h0 h1 h
  rw [hPM] at hbd
  obtain ⟨z1, z2, z3⟩ := x2_iso_sphere hbd
  obtain ⟨S', eS⟩ : ∃ S' : ℝ → ℝ → ℝ, S' = fun l p =>
    o.sinalpha * tanh (iso o.e p) - o.cosalpha * (1 / cosh (iso o.e p)) * cos l := ⟨_, rfl⟩
  obtain ⟨C', eC⟩ : ∃ C' : ℝ → ℝ → ℝ, C' = fun l p =>
    o.sinalpha * (1 / cosh (iso o.e p)) * cos l + o.cosalpha * tanh (iso o.e p) := ⟨_, rfl⟩
  obtain ⟨D', eD⟩ : ∃ D' : ℝ → ℝ → ℝ, D' = fun l p => 1 / cosh (iso o.e p) * sin l := ⟨_, rfl⟩
  have vS : S' (lam - o.lambda_0) phi = S := by rw [eS, hS, hb]
  have vC : C' (lam - o.lambda_0) phi = C := by rw [eC, hC, hb]
  have vD : D' (lam - o.lambda_0) phi = D := by rw [eD, hD, hb]
  obtain ⟨G, H, s1, s2, a1, a2, a3, a4, a5⟩ := x2_rotation (Z := fun p => tanh (iso o.e p)) (R := fun p => 1 / cosh (iso o.e p))
    (α := 1) (lam := lam - o.lambda_0) z1 z2 z3
    (p1 := o.sinalpha) (p2 := 0) (p3 := o.cosalpha) (q1 := 0) (q2 := 1) (q3 := 0) (m1 := -o.cosalpha) (m2 := 0)
    (m3 := o.sinalpha) (by ring) (by ring) (by ring) (by linarith) (by ring) (by ring) S' C' D'
    (fun l p => by rw [eS, mul_one]; ring) (fun l p => by rw [eC, mul_one]; ring)
    (fun l p => by rw [eD, mul_one]; ring) (by rw [vC, vD]; exact off)
  rw [vS] at s1 s2 a5
  rw [← hb] at a5
  have hs : 0 < 1 - S ^ 2 := by linarith
  have sl : (⟨C, D⟩ : ℂ) ∈ Complex.slitPlane := off
  have r1 : Complex.arg ⟨C, D⟩ < π := lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.mp sl).1
  have r2 := Complex.neg_pi_lt_arg ⟨C, D⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = if π < x then π * 2 else 0 := ⟨_, rfl⟩
  have eL : L = o.beta + Complex.arg ⟨C, D⟩ - κ := by rw [hL, hκ, ← hx]; split <;> ring
  have Lb : |L| < π := by
    rw [hL, abs_lt]
    split
    · next k => constructor <;> linarith
    · next k => exact ⟨by linarith, lt_of_le_of_ne (not_lt.mp k) cut⟩
  have GH : G ^ 2 + H ^ 2 = 1 / cosh b ^ 2 / (1 - S ^ 2) := by rw [a5]; ring
  have cb := cosh_pos b
  have rs : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  obtain ⟨F, hF'⟩ : ∃ F, F = o.conformal_distortion * o.k0 := ⟨_, rfl⟩
  have r : (Gen.projections.spilhaus.RSQRT2 : ℝ) = 0.7071067811865476 := rfl
  rw [← GH, ← hF']
  rw [← hF'] at hF
  have y1 : HasDerivAt (fun l => artanh (S' (l - o.lambda_0) phi)) G lam := by
    have := a1.comp_sub_const lam o.lambda_0
    rwa [one_mul] at this
  have x1 : HasDerivAt (fun l => o.beta + Complex.arg ⟨C' (l - o.lambda_0) phi, D' (l - o.lambda_0) phi⟩ - κ) H lam := by
    have := a2.comp_sub_const lam o.lambda_0
    rw [one_mul] at this
    exact (this.const_add _).sub_const _
  have key := x2_eighth (f := Gen.projections.spilhaus.Spilhaus.forward o) (Y := fun l p => artanh (S' (l - o.lambda_0) p))
    (Λ := fun l p => o.beta + Complex.arg ⟨C' (l - o.lambda_0) p, D' (l - o.lambda_0) p⟩ - κ) (lam := lam) (phi := phi)
    (c := -F * Gen.projections.spilhaus.RSQRT2 * (o.cosrot + o.sinrot)) (d := -F * Gen.projections.spilhaus.RSQRT2 * (o.cosrot - o.sinrot)) (F := F)
    (g := √2 * Gen.projections.spilhaus.RSQRT2) hP hM hF (by linear_combination (F * Gen.projections.spilhaus.RSQRT2) ^ 2 * (2 * hr - rs)) ?_ ?_ y1 x1 a3
    ((a4.const_add _).sub_const _) ?_ (by rw [GH]; positivity) ?_
  · simpa only [vS, vC, vD, ← hy, ← eL] using key
  · refine le_of_sq_le_sq ?_ (by rw [r]; positivity)
    rw [mul_pow, rs, r]; norm_num
  · refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, rs, r]; norm_num
  · simp only [vC, vD, ← eL]
    exact cos_pos' (by rw [abs_mul, abs_of_pos one_half_pos]; linarith)
  · have cT : ContinuousAt (fun z : ℝ × ℝ => tanh (iso o.e z.2)) (lam, phi) :=
      ContinuousAt.comp (x := (lam, phi)) (g := fun p => tanh (iso o.e p)) z1.continuousAt continuousAt_snd
    have cH : ContinuousAt (fun z : ℝ × ℝ => 1 / cosh (iso o.e z.2)) (lam, phi) :=
      ContinuousAt.comp (x := (lam, phi)) (g := fun p => 1 / cosh (iso o.e p)) z2.continuousAt continuousAt_snd
    have cc : ContinuousAt (fun z : ℝ × ℝ => cos (z.1 - o.lambda_0)) (lam, phi) := by fun_prop
    have cs : ContinuousAt (fun z : ℝ × ℝ => sin (z.1 - o.lambda_0)) (lam, phi) := by fun_prop
    have cS : ContinuousAt (fun z : ℝ × ℝ => S' (z.1 - o.lambda_0) z.2) (lam, phi) := by
      rw [eS]; exact (cT.const_mul _).sub ((cH.const_mul _).mul cc)
    have cC : ContinuousAt (fun z : ℝ × ℝ => C' (z.1 - o.lambda_0) z.2) (lam, phi) := by
      rw [eC]; exact ((cH.const_mul _).mul cc).add (cT.const_mul _)
    have cD : ContinuousAt (fun z : ℝ × ℝ => D' (z.1 - o.lambda_0) z.2) (lam, phi) := by
      rw [eD]; exact cH.mul cs
    have cZ : ContinuousAt (fun z : ℝ × ℝ => (⟨C' (z.1 - o.lambda_0) z.2, D' (z.1 - o.lambda_0) z.2⟩ : ℂ)) (lam, phi) :=
      ContinuousAt.comp (x := (lam, phi)) (g := Complex.equivRealProdCLM.symm) Complex.equivRealProdCLM.symm.continuous.continuousAt
        (cC.prodMk cD)
    have cA : ContinuousAt (fun z : ℝ × ℝ => o.beta + Complex.arg ⟨C' (z.1 - o.lambda_0) z.2, D' (z.1 - o.lambda_0) z.2⟩)
        (lam, phi) := by
      refine continuousAt_const.add (ContinuousAt.comp (x := (lam, phi)) (g := Complex.arg) ?_ cZ)
      simp only [vC, vD]
      exact Complex.continuousAt_arg sl
    have o1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), |z.2| < π / 2 := (continuous_snd.abs.tendsto (lam, phi)).eventually (gt_mem_nhds h)
    have o2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), S' (z.1 - o.lambda_0) z.2 ^ 2 < 1 :=
      (cS.pow 2).eventually_lt_const (by show S' (lam - o.lambda_0) phi ^ 2 < 1; rw [vS]; exact s1)
    have o3 := cA.eventually_const_lt (show -π < _ by simp only [vC, vD]; rw [← hx]; linarith)
    have o4 := cA.eventually_lt_const (show _ < 3 * π by simp only [vC, vD]; rw [← hx]; linarith)
    have o5 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi),
        (π < o.beta + Complex.arg ⟨C' (z.1 - o.lambda_0) z.2, D' (z.1 - o.lambda_0) z.2⟩ ↔ π < x) ∧
        o.beta + Complex.arg ⟨C' (z.1 - o.lambda_0) z.2, D' (z.1 - o.lambda_0) z.2⟩ ≠ π := by
      rcases lt_or_gt_of_ne cut with k | k
      · filter_upwards [cA.eventually_lt_const (show _ < π by simp only [vC, vD]; rw [← hx]; exact k)] with z hz
        exact ⟨⟨fun a => absurd a (not_lt.mpr hz.le), fun a => absurd a (not_lt.mpr k.le)⟩, hz.ne⟩
      · filter_upwards [cA.eventually_const_lt (show π < _ by simp only [vC, vD]; rw [← hx]; exact k)] with z hz
        exact ⟨⟨fun _ => k, fun _ => hz⟩, hz.ne'⟩
    filter_upwards [o1, o2, o3, o4, o5] with z g1 g2 g3 g4 g5
    rw [x2_forward_form o h0 h1 g1 rfl (by rw [eS]) (by rw [eC]) (by rw [eD]) rfl g2 g3 g4 g5.2 F hF' _ rfl]
    have w : (if π < o.beta + Complex.arg ⟨C' (z.1 - o.lambda_0) z.2, D' (z.1 - o.lambda_0) z.2⟩ then
        o.beta + Complex.arg ⟨C' (z.1 - o.lambda_0) z.2, D' (z.1 - o.lambda_0) z.2⟩ - π * 2 else
        o.beta + Complex.arg ⟨C' (z.1 - o.lambda_0) z.2, D' (z.1 - o.lambda_0) z.2⟩) =
        o.beta + Complex.arg ⟨C' (z.1 - o.lambda_0) z.2, D' (z.1 - o.lambda_0) z.2⟩ - κ := by
      rw [hκ]
      by_cases k : π < x
      · rw [ite_eq_left (g5.1.mpr k), ite_eq_left k]
      · rw [ite_eq_right (fun a => k (g5.1.mp a)), ite_eq_right k, sub_zero]
    rw [w]
    unfold turned
    congr 2 <;> ring

end ProjModel.X2Spilhaus

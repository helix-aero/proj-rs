import ProjProofs.Projections.Z6GeodInverseN

/-! # `geodesic`: the bracket of azimuths of `inverse_solution` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

theorem z6_tiny : (0 : ℝ) < tiny ∧ (tiny : ℝ) ≤ 1e-150 := by
  unfold tiny
  refine ⟨sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific]), ?_⟩
  exact sqrt_le_iff.mpr ⟨by norm_num, by set_option exponentiation.threshold 400 in norm_num [num_ofScientific]⟩

/-- An end of the bracket: an azimuth toward the east, or one of the two first ends, north and south but for `tiny`. -/
def End (p q : ℝ) : Prop := 0 < p ∧ (p ^ 2 + q ^ 2 = 1 ∨ p = tiny ∧ q ^ 2 = 1)

/-- The midpoint of a bracket: `w` is the length of the sum of its ends. -/
theorem z6_mid {p q r t x y : ℝ} (A : End p q) (B : End r t) (hm : norm2 ((p + r) / 2) ((q + t) / 2) = (x, y)) :
    ∃ w, 0 < w ∧ w * x = p + r ∧ w * y = q + t ∧ 0 < x ∧ x ^ 2 + y ^ 2 = 1 ∧ |w - 2 * (p * x + q * y)| ≤ tiny ∧ |w - 2 * (r * x + t * y)| ≤ tiny ∧
      w ^ 2 = 2 * (p ^ 2 + q ^ 2) + 2 * (r ^ 2 + t ^ 2) - ((p - r) ^ 2 + (q - t) ^ 2) := by
  obtain ⟨t0, t1⟩ := z6_tiny
  obtain ⟨A0, A1⟩ := A
  obtain ⟨B0, B1⟩ := B
  have pr : 0 < (p + r) / 2 := by positivity
  obtain ⟨x0, u⟩ := z6_norm2_east (x := (p + r) / 2) (y := (q + t) / 2) (not_le.mpr pr)
  rw [hm] at x0 u
  have P : 0 < ((p + r) / 2) ^ 2 + ((q + t) / 2) ^ 2 := by positivity
  simp only [norm2, id_run, id_pure, num_hypot, num_div, Prod.mk.injEq] at hm
  obtain ⟨n, hn⟩ : ∃ n, n = √(((p + r) / 2) ^ 2 + ((q + t) / 2) ^ 2) := ⟨_, rfl⟩
  have n0 : 0 < n := by rw [hn]; exact sqrt_pos.mpr P
  have n2 : n ^ 2 = ((p + r) / 2) ^ 2 + ((q + t) / 2) ^ 2 := by rw [hn]; exact sq_sqrt P.le
  rw [← hn] at hm
  have e1 : 2 * n * x = p + r := by rw [← hm.1]; field_simp
  have e2 : 2 * n * y = q + t := by rw [← hm.2]; field_simp
  have w0 : 0 < 2 * n := by linarith
  have wx : p + r ≤ 2 * n := by
    have : x ≤ 1 := (abs_le_of_sq_le_sq' (by linarith [sq_nonneg y]) one_pos.le).2
    rw [← e1]; exact mul_le_of_le_one_right w0.le this
  have f1 : 2 * n * (2 * n - 2 * (p * x + q * y)) = (r ^ 2 + t ^ 2) - (p ^ 2 + q ^ 2) := by
    linear_combination 4 * n2 - 2 * p * e1 - 2 * q * e2
  have f2 : 2 * n * (2 * n - 2 * (r * x + t * y)) = (p ^ 2 + q ^ 2) - (r ^ 2 + t ^ 2) := by
    linear_combination 4 * n2 - 2 * r * e1 - 2 * t * e2
  have dif : |(p ^ 2 + q ^ 2) - (r ^ 2 + t ^ 2)| ≤ 2 * n * tiny := by
    have T := mul_pos t0 t0
    rcases A1 with a | ⟨a, a'⟩ <;> rcases B1 with c | ⟨c, c'⟩
    · rw [a, c, sub_self, abs_zero]; positivity
    · rw [a, c, c', abs_le]
      have := mul_le_mul_of_nonneg_right (show tiny ≤ 2 * n by linarith) t0.le
      constructor <;> linarith
    · rw [c, a, a', abs_le]
      have := mul_le_mul_of_nonneg_right (show tiny ≤ 2 * n by linarith) t0.le
      constructor <;> linarith
    · rw [a, a', c, c', sub_self, abs_zero]; positivity
  have near (z : ℝ) (h : 2 * n * z = (p ^ 2 + q ^ 2) - (r ^ 2 + t ^ 2) ∨ 2 * n * z = (r ^ 2 + t ^ 2) - (p ^ 2 + q ^ 2)) : |z| ≤ tiny := by
    have : |2 * n * z| ≤ 2 * n * tiny := by
      rcases h with h | h <;> rw [h]
      · exact dif
      · rw [abs_sub_comm]; exact dif
    rw [abs_mul, abs_of_pos w0] at this
    exact le_of_mul_le_mul_left this w0
  refine ⟨2 * n, w0, e1, e2, x0, u, near _ (Or.inr f1), near _ (Or.inl f2), ?_⟩
  linear_combination 4 * n2

theorem End.size {p q : ℝ} (A : End p q) : 1 ≤ p ^ 2 + q ^ 2 ∧ p ^ 2 + q ^ 2 ≤ 1 + tiny := by
  obtain ⟨t0, t1⟩ := z6_tiny
  have : tiny * tiny ≤ 1 * (tiny : ℝ) := mul_le_mul_of_nonneg_right (by linarith) t0.le
  rcases A.2 with a | ⟨a, a'⟩
  · rw [a]; constructor <;> linarith
  · rw [a, a']; constructor <;> linarith [mul_pos t0 t0]

/-- The square of half the chord of the bracket, after a round that cuts it in two. -/
theorem z6_mid_half {p q r t x y v : ℝ} (A : End p q) (B : End r t) (hm : norm2 ((p + r) / 2) ((q + t) / 2) = (x, y))
    (hv : (p - r) ^ 2 + (q - t) ^ 2 ≤ 4 * v) (v0 : 0 ≤ v) :
    (p - x) ^ 2 + (q - y) ^ 2 ≤ v * (1 + v) + 3 * tiny ∧ (x - r) ^ 2 + (y - t) ^ 2 ≤ v * (1 + v) + 3 * tiny := by
  obtain ⟨w, w0, -, -, -, u, m1, m2, w2⟩ := z6_mid A B hm
  obtain ⟨t0, t1⟩ := z6_tiny
  have a := A.size
  have c := B.size
  have low : 2 - v * (1 + v) ≤ w := by
    rcases le_or_gt v 1 with h | h
    · refine (abs_le_of_sq_le_sq' ?_ w0.le).2
      have h1 : 4 - 4 * v ≤ w ^ 2 := by rw [w2]; linarith
      refine le_trans ?_ h1
      have h2 : (v * (1 + v)) ^ 2 ≤ 4 * v ^ 2 := by
        have : (1 + v) ^ 2 ≤ 2 ^ 2 := by gcongr; linarith
        rw [mul_pow]; linarith [mul_le_mul_of_nonneg_left this (sq_nonneg v)]
      have h3 : (2 - v * (1 + v)) ^ 2 = 4 - 4 * v - 4 * v ^ 2 + (v * (1 + v)) ^ 2 := by ring
      rw [h3]; linarith
    · have := mul_le_mul h.le (show 2 ≤ 1 + v by linarith) (by norm_num) v0
      linarith
  have b1 := abs_le.mp m1
  have b2 := abs_le.mp m2
  constructor
  · have : (p - x) ^ 2 + (q - y) ^ 2 = p ^ 2 + q ^ 2 + 1 - 2 * (p * x + q * y) := by linear_combination u
    rw [this]; linarith [b1.2]
  · have : (x - r) ^ 2 + (y - t) ^ 2 = r ^ 2 + t ^ 2 + 1 - 2 * (r * x + t * y) := by linear_combination u
    rw [this]; linarith [b2.2]

/-- When the midpoint is near one end of the bracket, it is as near the other. -/
theorem z6_mid_near {p q r t x y w : ℝ} (A : End p q) (B : End r t) (hm : norm2 ((p + r) / 2) ((q + t) / 2) = (x, y)) (w1 : w ≤ 1e-15)
    (h1 : |p - x| ≤ w) (h2 : |q - y| ≤ w) : |r - x| ≤ w + 1e-29 ∧ |t - y| ≤ w + 1e-29 := by
  obtain ⟨z, z0, e1, e2, -, u, m1, -, -⟩ := z6_mid A B hm
  obtain ⟨t0, t1⟩ := z6_tiny
  have a := A.size
  have w0 := (abs_nonneg _).trans h1
  have ww : w ^ 2 ≤ 1e-30 := by
    have : w ^ 2 ≤ 1e-15 ^ 2 := by gcongr
    norm_num at this ⊢; exact this
  have s1 : (p - x) ^ 2 ≤ w ^ 2 := by rw [← sq_abs]; gcongr
  have s2 : (q - y) ^ 2 ≤ w ^ 2 := by rw [← sq_abs]; gcongr
  have dot : (p - x) ^ 2 + (q - y) ^ 2 = p ^ 2 + q ^ 2 + 1 - 2 * (p * x + q * y) := by linear_combination u
  have b1 := abs_le.mp m1
  have z2 : |z - 2| ≤ 3e-30 := by
    norm_num at ww t1
    rw [abs_le]; constructor <;> norm_num <;> linarith [b1.1, b1.2, sq_nonneg (p - x), sq_nonneg (q - y)]
  have x1 : |x| ≤ 1 := abs_le_of_sq_le_sq (by linarith [sq_nonneg y]) one_pos.le
  have y1 : |y| ≤ 1 := abs_le_of_sq_le_sq (by linarith [sq_nonneg x]) one_pos.le
  have c1 : |(z - 2) * x| ≤ 3e-30 * 1 := by rw [abs_mul]; exact mul_le_mul z2 x1 (abs_nonneg _) (by norm_num)
  have c2 : |(z - 2) * y| ≤ 3e-30 * 1 := by rw [abs_mul]; exact mul_le_mul z2 y1 (abs_nonneg _) (by norm_num)
  constructor
  · rw [show r - x = (z - 2) * x - (p - x) by linear_combination -e1]
    refine ((abs_sub _ _).trans (add_le_add c1 h1)).trans (by norm_num; linarith)
  · rw [show t - y = (z - 2) * y - (q - y) by linear_combination -e2]
    refine ((abs_sub _ _).trans (add_le_add c2 h2)).trans (by norm_num; linarith)

/-- The square of half the chord of the bracket after `j` rounds that cut it in two. -/
noncomputable def halves : ℕ → ℝ
  | 0 => 1 + 1e-149
  | 1 => 1 / 2 + 1e-148
  | j + 2 => 6 / 4 ^ (j + 2) * (1 - 8 / 4 ^ (j + 2)) + (if j = 0 then 1e-147 else 0)

theorem z6_halves (j : ℕ) (h : j < 62) : 0 ≤ halves j ∧ halves j * (1 + halves j) + 3 * tiny ≤ 4 * halves (j + 1) := by
  obtain ⟨t0, t1⟩ := z6_tiny
  rcases j with _ | _ | j
  · simp only [halves]; norm_num at t1 ⊢; linarith
  · simp only [halves]; norm_num at t1 ⊢; linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 / 4 ^ (j + 2) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have q1 : q ≤ 1 / 16 := by
    rw [hq, pow_add, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
    linarith
  have q2 : 1e-38 ≤ q := by
    rw [hq, le_div_iff₀ (by positivity)]
    have : (4 : ℝ) ^ (j + 2) ≤ 4 ^ 62 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (4 : ℝ) ^ 62 * 1e-38 ≤ 1 := by norm_num
    linarith
  have a1 : (6 : ℝ) / 4 ^ (j + 2) = 6 * q := by rw [hq]; ring
  have a2 : (8 : ℝ) / 4 ^ (j + 2) = 8 * q := by rw [hq]; ring
  have a3 : (6 : ℝ) / 4 ^ (j + 1 + 2) = 6 * q / 4 := by rw [hq, show j + 1 + 2 = (j + 2) + 1 by ring, pow_succ (4 : ℝ) (j + 2)]; field_simp
  have a4 : (8 : ℝ) / 4 ^ (j + 1 + 2) = 2 * q := by rw [hq, show j + 1 + 2 = (j + 2) + 1 by ring, pow_succ (4 : ℝ) (j + 2)]; field_simp; norm_num
  have q3 : 1e-114 ≤ q ^ 3 := by
    have : (1e-38 : ℝ) ^ 3 ≤ q ^ 3 := by gcongr
    norm_num at this ⊢; exact this
  have big : 0 ≤ q * (1 - 8 * q) := mul_nonneg q0.le (by linarith)
  simp only [halves, a1, a2, a3, a4, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
  rcases Nat.eq_zero_or_pos j with z | z
  · have q16 : q = 1 / 16 := by rw [hq, z]; norm_num
    rw [if_pos z, q16]; norm_num at t1 ⊢; linarith
  · rw [if_neg z.ne', add_zero]
    refine ⟨by linarith, ?_⟩
    have e : 4 * (6 * q / 4 * (1 - 2 * q)) - 6 * q * (1 - 8 * q) * (1 + 6 * q * (1 - 8 * q)) = 576 * q ^ 3 * (1 - 4 * q) := by ring
    have e2 : 576 * q ^ 3 * (1 - 4 * q) ≥ 576 * q ^ 3 * (3 / 4) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    norm_num at q3 t1
    linarith

/-- An end of the bracket short of the longitude asked: `F` is the residual for an azimuth. -/
def LowEnd (F : ℝ → ℝ → ℝ) (p q : ℝ) : Prop := p = tiny ∧ q = 1 ∨ 0 < p ∧ p ^ 2 + q ^ 2 = 1 ∧ F p q < 0
/-- An end of the bracket past it. -/
def HighEnd (F : ℝ → ℝ → ℝ) (p q : ℝ) : Prop := p = tiny ∧ q = -1 ∨ 0 < p ∧ p ^ 2 + q ^ 2 = 1 ∧ 0 < F p q

theorem LowEnd.isEnd {F : ℝ → ℝ → ℝ} {p q : ℝ} (h : LowEnd F p q) : End p q := by
  rcases h with ⟨a, c⟩ | ⟨a, c, -⟩
  · exact ⟨by rw [a]; exact z6_tiny.1, Or.inr ⟨a, by rw [c]; norm_num⟩⟩
  · exact ⟨a, Or.inl c⟩

theorem HighEnd.isEnd {F : ℝ → ℝ → ℝ} {p q : ℝ} (h : HighEnd F p q) : End p q := by
  rcases h with ⟨a, c⟩ | ⟨a, c, -⟩
  · exact ⟨by rw [a]; exact z6_tiny.1, Or.inr ⟨a, by rw [c]; norm_num⟩⟩
  · exact ⟨a, Or.inl c⟩

/-- The azimuth `(x, y)` is beside both ends `(p, q)` and `(r, t)` of the bracket. -/
def Beside (p q r t x y : ℝ) : Prop :=
  |p - x| ≤ 2.3e-16 ∧ |q - y| ≤ 2.3e-16 ∧ |r - x| ≤ 2.3e-16 ∧ |t - y| ≤ 2.3e-16

theorem z6_test {p q r t x y : ℝ} (A : End p q) (B : End r t) (hm : norm2 ((p + r) / 2) ((q + t) / 2) = (x, y))
    (h : |p - x| + |q - y| < 2 ^ (-52 : ℤ) ∨ |x - r| + |y - t| < 2 ^ (-52 : ℤ)) : Beside p q r t x y := by
  have num : (2 : ℝ) ^ (-52 : ℤ) ≤ 2.2205e-16 := by norm_num
  have w1 : (2 : ℝ) ^ (-52 : ℤ) ≤ 1e-15 := by norm_num
  have up : (2 : ℝ) ^ (-52 : ℤ) + 1e-29 ≤ 2.3e-16 := by norm_num
  have up' : (2 : ℝ) ^ (-52 : ℤ) ≤ 2.3e-16 := by norm_num
  rcases h with h | h
  · have a1 := abs_nonneg (p - x)
    have a2 := abs_nonneg (q - y)
    have h1 : |p - x| ≤ 2 ^ (-52 : ℤ) := by linarith
    have h2 : |q - y| ≤ 2 ^ (-52 : ℤ) := by linarith
    obtain ⟨h3, h4⟩ := z6_mid_near A B hm w1 h1 h2
    exact ⟨h1.trans up', h2.trans up', h3.trans up, h4.trans up⟩
  · have a1 := abs_nonneg (x - r)
    have a2 := abs_nonneg (y - t)
    have h1 : |r - x| ≤ 2 ^ (-52 : ℤ) := by rw [abs_sub_comm]; linarith
    have h2 : |t - y| ≤ 2 ^ (-52 : ℤ) := by rw [abs_sub_comm]; linarith
    obtain ⟨h3, h4⟩ := z6_mid_near B A (by rw [add_comm r p, add_comm t q]; exact hm) w1 h1 h2
    exact ⟨h3.trans up, h4.trans up, h1.trans up', h2.trans up'⟩

theorem z6_chord_small {p q x y : ℝ} (h : (p - x) ^ 2 + (q - y) ^ 2 ≤ 1e-36) : |p - x| ≤ 2.3e-16 ∧ |q - y| ≤ 2.3e-16 := by
  constructor
  · exact abs_le_of_sq_le_sq (by norm_num at h ⊢; linarith [sq_nonneg (q - y)]) (by norm_num)
  · exact abs_le_of_sq_le_sq (by norm_num at h ⊢; linarith [sq_nonneg (p - x)]) (by norm_num)

theorem z6_first_low (F : ℝ → ℝ → ℝ) : LowEnd F tiny 1 := Or.inl ⟨rfl, rfl⟩
theorem z6_first_high (F : ℝ → ℝ → ℝ) : HighEnd F tiny (-1) := Or.inl ⟨rfl, rfl⟩

/-- What holds at each round `k` of the solver: `(x, y)` is the azimuth, `(xa, ya)` and `(xb, yb)` are the ends of the bracket. -/
def Inv (F : ℝ → ℝ → ℝ) (y x : ℝ) (b : Array ℝ) (k : ℤ) (xa ya xb yb : ℝ) (tb : Bool) : Prop :=
  0 < x ∧ x ^ 2 + y ^ 2 = 1 ∧ b.size = 7 ∧ 0 ≤ k ∧ k ≤ 83 ∧ LowEnd F xa ya ∧ HighEnd F xb yb ∧
    (tb = true → norm2 ((xa + xb) / 2) ((ya + yb) / 2) = (x, y) ∧ Beside xa ya xb yb x y) ∧
    (21 ≤ k → norm2 ((xa + xb) / 2) ((ya + yb) / 2) = (x, y) ∧ (xa - xb) ^ 2 + (ya - yb) ^ 2 ≤ 4 * halves (k - 21).toNat)

set_option maxHeartbeats 8000000 in
/-- **Where the rounds end.** Let `F` be the residual of `lambda12` for an azimuth. Either the last residual is under `8 * 2^-52`, or the last
azimuth is beside the two ends of the bracket, one of which was short of the longitude asked and the other past it, but for the two ends of the
start, north and south. -/
theorem z6_rounds_bracket (g : Geodesic ℝ) (F : ℝ → ℝ → ℝ) (s1 c1 d1 s2 c2 d2 sl cl sa ca : ℝ) {c : Array ℝ} (hc : c.size = 7) (hs : 0 < sa)
    (one : sa ^ 2 + ca ^ 2 = 1)
    (size : ∀ (sa' ca' : ℝ) (slope : Slope) (c' : Array ℝ), 0 < sa' → sa' ^ 2 + ca' ^ 2 = 1 → c'.size = 7 →
      (g.lambda12 s1 c1 d1 s2 c2 d2 sa' ca' sl cl slope c').2.size = 7 ∧ (g.lambda12 s1 c1 d1 s2 c2 d2 sa' ca' sl cl slope c').1.lam12 = F sa' ca') :
    let R := rounds g s1 c1 d1 s2 c2 d2 sl cl sa ca c
    R.lam.lam12 = F R.salp1 R.calp1 ∧ (|R.lam.lam12| < 8 * 2 ^ (-52 : ℤ) ∨ LowEnd F R.salp1a R.calp1a ∧ HighEnd F R.salp1b R.calp1b ∧
      norm2 ((R.salp1a + R.salp1b) / 2) ((R.calp1a + R.calp1b) / 2) = (R.salp1, R.calp1) ∧
      Beside R.salp1a R.calp1a R.salp1b R.calp1b R.salp1 R.calp1) := by
  intro R
  obtain ⟨t0, -⟩ := z6_tiny
  have tol : (TOL0 : ℝ) = 2 ^ (-52 : ℤ) := rfl
  have tolb : (TOLB : ℝ) = 2 ^ (-52 : ℤ) := rfl
  have tp : (0 : ℝ) < 2 ^ (-52 : ℤ) := by positivity
  have it1 : (MAXIT1 (α := ℝ)) = 20 := rfl
  have it2 : (MAXIT2 (α := ℝ)) = 83 := rfl
  have l8 : (8.0 : ℝ) = 8 := by norm_num
  have l2 : (2.0 : ℝ) = 2 := by norm_num
  have l1 : (-1.0 : ℝ) = -1 := by norm_num
  simp only [R]
  clear R
  unfold rounds
  simp only [id_run, id_pure, id_bind, it1, it2, tol, tolb, l8, l2, zero_lit, one_lit, l1]
  refine while_inv Rs.loopFuel _ _
    (fun S : ℝ × ℝ × Array ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × Bool × Bool × Lambda ℝ => Inv F S.1 S.2.1 S.2.2.1 S.2.2.2.1 S.2.2.2.2.1 S.2.2.2.2.2.1
      S.2.2.2.2.2.2.1 S.2.2.2.2.2.2.2.1 S.2.2.2.2.2.2.2.2.2.1)
    (fun S : ℝ × ℝ × Array ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × Bool × Bool × Lambda ℝ => S.2.2.2.2.2.2.2.2.2.2.lam12 = F S.2.1 S.1 ∧
      (|S.2.2.2.2.2.2.2.2.2.2.lam12| < 8 * 2 ^ (-52 : ℤ) ∨ LowEnd F S.2.2.2.2.1 S.2.2.2.2.2.1 ∧ HighEnd F S.2.2.2.2.2.2.1 S.2.2.2.2.2.2.2.1 ∧
        norm2 ((S.2.2.2.2.1 + S.2.2.2.2.2.2.1) / 2) ((S.2.2.2.2.2.1 + S.2.2.2.2.2.2.2.1) / 2) = (S.2.1, S.1) ∧
        Beside S.2.2.2.2.1 S.2.2.2.2.2.1 S.2.2.2.2.2.2.1 S.2.2.2.2.2.2.2.1 S.2.1 S.1))
    (fun S => (83 - S.2.2.2.1).toNat)
    ⟨hs, one, hc, le_rfl, by norm_num, z6_first_low F, z6_first_high F, by simp, fun h => absurd h (by norm_num)⟩ (by simp [Rs.loopFuel]) ?_
  rintro i ⟨y, x, b, k, xa, ya, xb, yb, tn, tb, lm⟩ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have keep := fun slope => (size x y slope b h1 h2 h3).1
  have val := fun slope => (size x y slope b h1 h2 h3).2
  simp only
  by_cases out : (tb = true ∨ ¬ Num.abs (g.lambda12 s1 c1 d1 s2 c2 d2 x y sl cl (if k < 20 then Slope.Compute else Slope.Skip) b).1.lam12 ≥
      (if tn = true then (8 : ℝ) else 1) * 2 ^ (-52 : ℤ)) ∨ k = 83
  · refine Or.inl ⟨_, if_pos out, val _, ?_⟩
    rcases out with (o | o) | o
    · exact Or.inr ⟨h6, h7, h8 o⟩
    · left
      rw [num_abs, ge_iff_le, not_le] at o
      refine lt_of_lt_of_le o ?_
      split_ifs <;> linarith
    · right
      obtain ⟨m1, m2⟩ := h9 (by omega)
      refine ⟨h6, h7, m1, ?_⟩
      rw [o] at m2
      have v1 : halves (83 - 21 : ℤ).toNat = 6 / 4 ^ 62 * (1 - 8 / 4 ^ 62) := by
        show halves (60 + 2) = _
        simp [halves]
      rw [v1] at m2
      obtain ⟨n1, n2⟩ := z6_mid_half h6.isEnd h7.isEnd m1 m2 (by norm_num)
      have t1 := z6_tiny.2
      have small : (6 / 4 ^ 62 * (1 - 8 / 4 ^ 62) : ℝ) * (1 + 6 / 4 ^ 62 * (1 - 8 / 4 ^ 62)) + 3 * tiny ≤ 1e-36 := by norm_num at t1 ⊢; linarith
      obtain ⟨a1, a2⟩ := z6_chord_small (n1.trans small)
      obtain ⟨a3, a4⟩ := z6_chord_small (n2.trans small)
      exact ⟨a1, a2, by rw [abs_sub_comm]; exact a3, by rw [abs_sub_comm]; exact a4⟩
  · right
    have k83 : k ≠ 83 := fun z => out (Or.inr z)
    have low : (83 - (k + 1)).toNat < (83 - k).toNat := by omega
    have up : 0 ≤ k + 1 ∧ k + 1 ≤ 83 := by omega
    have tb0 : ¬ tb = true := fun z => out (Or.inl (Or.inl z))
    obtain ⟨v, hv⟩ : ∃ v, v = (g.lambda12 s1 c1 d1 s2 c2 d2 x y sl cl (if k < 20 then Slope.Compute else Slope.Skip) b).1.lam12 := ⟨_, rfl⟩
    have vF : v = F x y := by rw [hv]; exact val _
    have v0 : v ≠ 0 := by
      intro z
      have o := not_not.mp fun q => out (Or.inl (Or.inr q))
      rw [← hv, z, num_abs, abs_zero] at o
      have : 0 < (if tn = true then (8 : ℝ) else 1) * 2 ^ (-52 : ℤ) := by split_ifs <;> positivity
      linarith [show (if tn = true then (8 : ℝ) else 1) * 2 ^ (-52 : ℤ) ≤ 0 from o]
    have lowM (h : v < 0) : LowEnd F x y := Or.inr ⟨h1, h2, by rw [← vF]; exact h⟩
    have highM (h : 0 < v) : HighEnd F x y := Or.inr ⟨h1, h2, by rw [← vF]; exact h⟩
    have step (h : 21 ≤ k) : (xa - x) ^ 2 + (ya - y) ^ 2 ≤ 4 * halves (k + 1 - 21).toNat ∧ (x - xb) ^ 2 + (y - yb) ^ 2 ≤ 4 * halves
        (k + 1 - 21).toNat := by
      obtain ⟨m1, m2⟩ := h9 h
      obtain ⟨z1, z2⟩ := z6_halves (k - 21).toNat (by omega)
      obtain ⟨n1, n2⟩ := z6_mid_half h6.isEnd h7.isEnd m1 m2 z1
      have e : (k + 1 - 21).toNat = (k - 21).toNat + 1 := by omega
      rw [e]; exact ⟨n1.trans z2, n2.trans z2⟩
    have bis (p q r t : ℝ) (L : LowEnd F p q) (H : HighEnd F r t) (ch : 21 ≤ k → (p - r) ^ 2 + (q - t) ^ 2 ≤ 4 * halves (k + 1 - 21).toNat)
        (sl' : Slope) :
        Inv F (norm2 ((p + r) / 2) ((q + t) / 2)).2 (norm2 ((p + r) / 2) ((q + t) / 2)).1 (g.lambda12 s1 c1 d1 s2 c2 d2 x y sl cl sl' b).2
            (k + 1) p q r t
        (decide (Num.abs (p - (norm2 ((p + r) / 2) ((q + t) / 2)).1) + Num.abs (q - (norm2 ((p + r) / 2) ((q + t) / 2)).2) < 2 ^ (-52 : ℤ)) ||
          decide (Num.abs ((norm2 ((p + r) / 2) ((q + t) / 2)).1 - r) + Num.abs ((norm2 ((p + r) / 2) ((q + t) / 2)).2 - t) < 2 ^ (-52 : ℤ))) := by
      have pr : ¬ (p + r) / 2 ≤ 0 := by rw [not_le]; have := L.isEnd.1; have := H.isEnd.1; positivity
      obtain ⟨m, hm⟩ : ∃ m, m = norm2 ((p + r) / 2) ((q + t) / 2) := ⟨_, rfl⟩
      obtain ⟨n1, n2⟩ := z6_norm2_east (y := (q + t) / 2) pr
      simp only [← hm] at n1 n2 ⊢
      refine ⟨n1, n2, keep _, up.1, up.2, L, H, fun T => ⟨hm.symm, ?_⟩, fun h => ⟨hm.symm, ?_⟩⟩
      · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at T
        exact z6_test L.isEnd H.isEnd hm.symm T
      · rcases lt_or_ge k 21 with w | w
        · have : k = 20 := by omega
          have a := L.isEnd.size
          have c := H.isEnd.size
          have t1 := z6_tiny.2
          rw [this]
          show _ ≤ 4 * (1 + 1e-149 : ℝ)
          norm_num at t1 ⊢
          linarith [sq_nonneg (p + r), sq_nonneg (q + t)]
        · exact ch w
    have new (X Y : ℝ) (sl' : Slope) (p q r t : ℝ) (L : LowEnd F p q) (H : HighEnd F r t) (h : ¬ X ≤ 0) (k20 : k < 20) :
      Inv F (norm2 X Y).2 (norm2 X Y).1 (g.lambda12 s1 c1 d1 s2 c2 d2 x y sl cl sl' b).2 (k + 1) p q r t tb := by
      obtain ⟨n1, n2⟩ := z6_norm2_east (y := Y) h
      exact ⟨n1, n2, keep _, up.1, up.2, L, H, fun z => absurd z tb0, fun z => absurd z (by omega)⟩
    simp only [if_neg out]
    simp only [← hv]
    have noU (q1 : ¬ (v > 0 ∧ (k > 20 ∨ y / x > yb / xb))) (q2 : ¬ (v < 0 ∧ (k > 20 ∨ y / x < ya / xa))) (h : 21 ≤ k) : False := by
      rcases lt_or_gt_of_ne v0 with w | w
      · exact q2 ⟨w, Or.inl (by omega)⟩
      · exact q1 ⟨w, Or.inl (by omega)⟩
    split_ifs with q1 q2 q3 q4 q5 q6 q7 q8
    all_goals first
      | exact ⟨_, rfl, new _ _ _ _ _ _ _ h6 (highM (And.left (by assumption))) (not_le.mpr (by assumption)) (And.left (by assumption)), low⟩
      | exact ⟨_, rfl, new _ _ _ _ _ _ _ (lowM (And.left (by assumption))) h7 (not_le.mpr (by assumption)) (And.left (by assumption)), low⟩
      | exact ⟨_, rfl, new _ _ _ _ _ _ _ h6 h7 (not_le.mpr (by assumption)) (And.left (by assumption)), low⟩
      | exact ⟨_, rfl, bis _ _ _ _ h6 (highM (And.left (by assumption))) (fun h => (step h).1) _, low⟩
      | exact ⟨_, rfl, bis _ _ _ _ (lowM (And.left (by assumption))) h7 (fun h => (step h).2) _, low⟩
      | exact ⟨_, rfl, bis _ _ _ _ h6 h7 (fun h => (noU (by assumption) (by assumption) h).elim) _, low⟩
      | skip

end ProjModel.Z6Geod

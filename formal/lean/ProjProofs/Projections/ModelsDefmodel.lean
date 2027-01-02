import ProjProofs.Projections.Defmodel
import ProjProofs.LemmasB
import ProjModel.Gen.projections.models.defmodel.s01

/-! # `defmodel`: geocentric round trip, step functions, the iterative inverse -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.models.defmodel

open LotC Real

/-- A geodetic point at height zero goes to a point of the ellipsoid. -/
theorem geodetic_on_ellipsoid (lam phi a es : ℝ) (ha : 0 < a) (h0 : 0 ≤ es) (h1 : es < 1) :
    let p := geodetic_to_geocentric lam phi a es
    (p.1 ^ 2 + p.2.1 ^ 2) / a ^ 2 + p.2.2 ^ 2 / (a ^ 2 * (1 - es)) = 1 := by
  intro p
  have s := sin_sq_add_cos_sq phi
  have l := sin_sq_add_cos_sq lam
  have q : 0 < 1 - es * sin phi * sin phi := by
    nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]
  have w2 := sq_sqrt q.le
  have w0 := sqrt_pos.mpr q
  have e : (1 : ℝ) - es ≠ 0 := by linarith
  simp only [p, geodetic_to_geocentric, num_sin, num_cos, num_sqrt, num_div, num_mul, num_sub, one_lit]
  generalize √(1 - es * sin phi * sin phi) = w at *
  field_simp
  linear_combination (cos phi ^ 2) * l + s - w2

/-- `geocentric_to_geodetic` undoes `geodetic_to_geocentric` exactly, away from the poles: the first guess of the
iteration is already the latitude. -/
theorem geocentric_round_trip (lam phi a es : ℝ) (ha : 0 < a) (h0 : 0 ≤ es) (h1 : es < 1) (hp : |phi| < π / 2)
    (l1 : -π < lam) (l2 : lam ≤ π) :
    let p := geodetic_to_geocentric lam phi a es
    geocentric_to_geodetic p.1 p.2.1 p.2.2 a es = (lam, phi) := by
  intro p
  have c0 : 0 < cos phi := LemmasB.cos_pos' hp
  have q : 0 < 1 - es * sin phi * sin phi := by
    nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]
  have w0 := sqrt_pos.mpr q
  obtain ⟨n, hn⟩ : ∃ n, n = a / √(1 - es * sin phi * sin phi) := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ div_pos ha w0
  have e : 0 < 1 - es := by linarith
  have hx : p.1 = n * cos phi * cos lam := by
    simp only [p, hn, geodetic_to_geocentric, num_sin, num_cos, num_sqrt, num_div, num_mul, num_sub, one_lit]
  have hy : p.2.1 = n * cos phi * sin lam := by
    simp only [p, hn, geodetic_to_geocentric, num_sin, num_cos, num_sqrt, num_div, num_mul, num_sub, one_lit]
  have hz : p.2.2 = n * (1 - es) * sin phi := by
    simp only [p, hn, geodetic_to_geocentric, num_sin, num_cos, num_sqrt, num_div, num_mul, num_sub, one_lit]
  have r0 : 0 < n * cos phi := mul_pos n0 c0
  have hl : Num.atan2 p.2.1 p.1 = lam := LemmasB.arg_of r0 hx hy l1 l2
  have hyp : Num.hypot p.1 p.2.1 = n * cos phi := by
    show √(p.1 ^ 2 + p.2.1 ^ 2) = n * cos phi
    rw [hx, hy, LemmasB.sqrt_scaled r0.le, cos_sq_add_sin_sq, sqrt_one, mul_one]
  have m1 := neg_abs_le phi
  have m2 := le_abs_self phi
  have pp := pi_pos
  have first : Num.atan2 p.2.2 (n * cos phi * (1 - es)) = phi := by
    refine LemmasB.arg_of (r := n * (1 - es)) (mul_pos n0 e) (by ring) hz (by linarith) (by linarith)
  have next : Num.atan2 (p.2.2 + es * n * sin phi) (n * cos phi) = phi := by
    refine LemmasB.arg_of (r := n) n0 rfl (by rw [hz]; ring) (by linarith) (by linarith)
  unfold geocentric_to_geodetic
  rw [show Rs.rangeI 0 30 = #[0] ++ Rs.rangeI 1 30 by rw [rangeI_cons _ _ (by norm_num)]; rfl]
  simp only [hl, hyp, one_lit, num_sub, num_mul, first, ← Array.forIn_toList, Array.toList_append,
    List.cons_append, List.nil_append, List.forIn_cons, num_sin, num_sqrt, num_div, ← hn, num_add, next, num_abs,
    num_lt, sub_self, abs_zero]
  rw [ite_eq_left (by simp; norm_num)]
  rfl

/-- `step` is `0` before its epoch and `1` from it on, and `reverse_step` is the same jump moved down by one. -/
theorem step_reverse (e : Epoch ℝ) (t t' : ℝ) (h : t ≤ t') :
    TimeFunction.evaluate_at (.Step e) t = (if t < e.decimal_year then 0 else 1) ∧
    TimeFunction.evaluate_at (.ReverseStep e) t = TimeFunction.evaluate_at (.Step e) t - 1 ∧
    TimeFunction.evaluate_at (.Step e) t ≤ TimeFunction.evaluate_at (.Step e) t' := by
  have key : ∀ s : ℝ, TimeFunction.evaluate_at (.Step e) s = (if s < e.decimal_year then 0 else 1) := by
    intro s
    simp only [TimeFunction.evaluate_at, id_run, id_pure, num_lt, zero_lit, one_lit]
  have rev : TimeFunction.evaluate_at (.ReverseStep e) t = (if t < e.decimal_year then -1 else 0) := by
    simp only [TimeFunction.evaluate_at, id_run, id_pure, num_lt, num_neg, zero_lit, one_lit]
  refine ⟨key t, ?_, ?_⟩
  · rw [rev, key]; split <;> norm_num
  · rw [key, key]
    split <;> split <;> try norm_num
    linarith

/-- `trunc_nonneg` is the integer part of a cell coordinate, `0` for a negative one. -/
theorem trunc_nonneg_floor (v : ℝ) (h : v < 2147483647) :
    trunc_nonneg v = max ⌊v⌋ 0 := by
  have toInt : Num.toInt v = if 0 ≤ v then ⌊v⌋ else ⌈v⌉ := rfl
  have up : ⌊v⌋ < 2147483647 := by rw [Int.floor_lt]; exact_mod_cast h
  unfold trunc_nonneg Rs.satInt Rs.wrapU
  simp only [toInt]
  by_cases p : 0 ≤ v
  · have f0 : 0 ≤ ⌊v⌋ := Int.floor_nonneg.mpr p
    rw [ite_eq_left p]
    norm_num
    split_ifs <;> omega
  · have c0 : ⌈v⌉ ≤ 0 := by rw [Int.ceil_le]; push_cast; linarith [not_le.mp p]
    have f0 : ⌊v⌋ ≤ 0 := Int.floor_nonpos (not_le.mp p).le
    rw [ite_eq_right p]
    norm_num
    split_ifs <;> omega

end ProjModel.Gen.projections.models.defmodel

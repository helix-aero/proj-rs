import ProjProofs.LemmasC
import ProjProofs.LemmasA
import ProjModel.Gen.projections.adams.s00
import ProjModel.Gen.projections.laea.s00

/-! # `adams`: the clamped arc sine and arc cosine, and the mark they leave; `laea`: the authalic latitude of a pole -/

namespace ProjModel.Gen.projections
open LotC

/-- For every number `v`, the clamped arc sine and arc cosine are the ones of analysis, which are constant past one, and
the point is marked outside when |v| passes the tolerance; a mark already set by an earlier angle stays. -/
theorem q6_take (v : ℝ) (o : Bool) :
    adams.take (adams.aasin v) o = (Real.arcsin v, o || decide (adams.ONE_TOL < |v|)) ∧
    adams.take (adams.aacos v) o = (Real.arccos v, o || decide (adams.ONE_TOL < |v|)) := by
  have tol : (1 : ℝ) < adams.ONE_TOL := by unfold adams.ONE_TOL; norm_num
  unfold adams.aasin adams.aacos adams.take
  simp only [num_abs, num_lt, num_le, ge_iff_le, gt_iff_lt, zero_lit, one_lit, fracPi2_real]
  by_cases h : 1 ≤ |v|
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases hv : v < 0
    · have h1 : v ≤ -1 := by rw [abs_of_neg hv] at h; linarith
      rw [ite_eq_left hv, ite_eq_left hv, Real.arcsin_of_le_neg_one h1, Real.arccos_of_le_neg_one h1]
      exact ⟨rfl, rfl⟩
    · have h1 : 1 ≤ v := by rwa [abs_of_nonneg (not_lt.1 hv)] at h
      rw [ite_eq_right hv, ite_eq_right hv, Real.arcsin_of_one_le h1, Real.arccos_of_one_le h1]
      exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h, ite_eq_right h]
    have h2 : decide (adams.ONE_TOL < |v|) = false := decide_eq_false (by linarith [not_le.1 h])
    rw [h2]
    exact ⟨rfl, rfl⟩

private theorem q6_clenshaw (s : ℝ) (f : Array ℝ) : projmath.clenshaw s 0 f = 0 := by
  unfold projmath.clenshaw
  dsimp only [Id.run, bind, pure]
  rw [mul_zero, zero_mul]

private theorem q6_sign (t x : ℝ) (h : 0 < x) : Num.copysign t (-x) = -(Num.copysign t x : ℝ) := by
  show (if -x < 0 then -|t| else |t|) = -(if x < 0 then -|t| else |t|)
  rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]

private theorem q6_libm (x : ℝ) (h : 0 < x) : fmath.atanh_libm (-x) = -fmath.atanh_libm x := by
  unfold fmath.atanh_libm
  simp only [num_abs, abs_neg, Id.run, pure, ite_true]
  repeat' split
  all_goals first
    | exact q6_sign _ x h
    | rfl
    | exact neg_div _ _
    | (rw [sub_self, sub_self, zero_div, neg_zero])

private theorem q6_atanh_odd (x : ℝ) (h : 0 < x) : projmath.atanh (-x) = -projmath.atanh x := by
  unfold projmath.atanh fmath.atanh_small
  simp only [num_abs, abs_neg, neg_mul_neg]
  split
  · show -x * (x * x) * _ + -x = -(x * (x * x) * _ + x)
    ring
  · exact q6_libm x h

private theorem q6_q_odd (e o : ℝ) (h1 : e < 1) : projmath.authalic_q (-1) e o = -projmath.authalic_q 1 e o := by
  unfold projmath.authalic_q
  simp only [Id.run, pure, mul_neg, mul_one]
  split
  · next h =>
    have he : 0 < e := lt_of_lt_of_le (by norm_num) h
    have hn : ∀ y : ℝ, y = e * e → ¬ (Num.eq ((1.0 : ℝ) - y) 0.0) := by
      rintro y rfl
      rw [num_eq, zero_lit, one_lit]
      have := mul_lt_mul'' h1 h1 he.le he.le
      linarith
    rw [ite_eq_right (hn _ (by rw [neg_mul, neg_neg])), ite_eq_right (hn _ rfl), q6_atanh_odd e he, neg_mul, neg_neg,
      neg_div, neg_div, ← neg_add, mul_neg]
  · rfl

/-- The authalic latitude of `laea` keeps the two poles where they are, exactly, by the series as by the closed form, when
`qp` is the value of the pole, which is how the projection is built. -/
theorem q6_laea_beta (l : laea.Laea ℝ) (h1 : l.e < 1) (h0 : l.qp ≠ 0)
    (h : l.qp = projmath.authalic_q 1 l.e l.one_es) :
    laea.Laea.beta l (Real.pi / 2) = Real.pi / 2 ∧ laea.Laea.beta l (-(Real.pi / 2)) = -(Real.pi / 2) := by
  have hq := q6_q_odd l.e l.one_es h1
  rw [← h] at hq
  have key : ∀ d : ℝ, (d = 1 ∨ d = -1) → laea.Laea.beta l (d * (Real.pi / 2)) = d * (Real.pi / 2) := by
    intro d hd
    have hc : Real.cos (d * (Real.pi / 2)) = 0 := by rcases hd with rfl | rfl <;> simp
    have hs : Real.sin (d * (Real.pi / 2)) = d := by rcases hd with rfl | rfl <;> simp
    have hr : projmath.authalic_q d l.e l.one_es / l.qp = d := by
      rcases hd with rfl | rfl
      · rw [← h, div_self h0]
      · rw [hq, neg_div, div_self h0]
    unfold laea.Laea.beta projmath.authalic_forward
    simp only [Id.run, pure]
    split
    · cases projmath.auxlat_coeffs l.n projmath.AuxLat.Geographic projmath.AuxLat.Authalic with
      | none => rfl
      | some f =>
        show d * (Real.pi / 2) + projmath.clenshaw (Real.sin (d * (Real.pi / 2))) (Real.cos (d * (Real.pi / 2))) f = _
        rw [hc, q6_clenshaw, add_zero]
    · rw [num_sin, hs, hr, ite_eq_right (by rcases hd with rfl | rfl <;> norm_num)]
      rcases hd with rfl | rfl
      · show Real.arcsin 1 = _
        rw [Real.arcsin_one, one_mul]
      · show Real.arcsin (-1) = _
        rw [Real.arcsin_neg, Real.arcsin_one, neg_one_mul]
  have k1 := key 1 (Or.inl rfl)
  have k2 := key (-1) (Or.inr rfl)
  rw [one_mul] at k1
  rw [neg_one_mul] at k2
  exact ⟨k1, k2⟩

end ProjModel.Gen.projections

import ProjProofs.Projections.Horner

/-! # `models/horner`: what the real iterative inverse returns -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.horner

open LotC

/-- One Newton step of `iterative_real` from the offset `q`. -/
noncomputable def step (p : Polynomials ℝ) (r : RealCoefficients ℝ) (u v : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let m := double_real_eval p.order r.fwd_u r.fwd_v q.1 q.2 1
  let ma := single_real_eval p.order r.fwd_u q.1 1
  let md := single_real_eval p.order r.fwd_v q.2 1
  let idet := 1 / (ma * md - m.1 * m.2)
  (idet * (md * (u - Rs.idx r.fwd_u 0) - m.1 * (v - Rs.idx r.fwd_v 0)),
    idet * (ma * (v - Rs.idx r.fwd_v 0) - m.2 * (u - Rs.idx r.fwd_u 0)))

/-- The answer of the real Newton inverse, for any order: an offset `w` that is one step from an iterate `w'` closer
than `+inv_tolerance` in each part, moved to the forward origin; the point is in `+range`. -/
theorem iterative_real_spec (p : Polynomials ℝ) (r : RealCoefficients ℝ) (hr : p.real = some r) (u v : ℝ)
    (a : ℝ × ℝ) (h : p.iterative_real u v = .ok a) :
    |v| ≤ p.range ∧ |u| ≤ p.range ∧ ∃ w w' : ℝ × ℝ,
      |w.1 - w'.1| < p.inverse_tolerance ∧ |w.2 - w'.2| < p.inverse_tolerance ∧
      w = step p r u v w' ∧ a = (w.1 + p.fwd_origin.1, w.2 + p.fwd_origin.2) := by
  unfold Polynomials.iterative_real at h
  cases hi : p.in_range v u with
  | error e => simp only [hi, bind, Except.bind] at h; cases h
  | ok _ =>
  obtain ⟨hv, hu⟩ := (in_range_iff p v u).mp hi
  refine ⟨hv, hu, ?_⟩
  simp only [hi, hr, Rs.okOr, except_bind_ok, num_sub, num_abs, num_lt, num_mul, num_div, num_add, zero_lit, one_lit] at h
  generalize hs : (forIn [0:Rs.loopFuel] _ _ : Except Gen.engine.TransformError (ℝ × ℝ × ℤ × Bool)) = s at h
  cases s with
  | error e => simp only [bind, Except.bind] at h; cases h
  | ok s =>
  have key := while_inv_e Rs.loopFuel _ s _
    (fun s : ℝ × ℝ × ℤ × Bool => s.2.2.1 ≤ 32 ∧ (s.2.2.2 = true → ∃ w' : ℝ × ℝ,
      |s.1 - w'.1| < p.inverse_tolerance ∧ |s.2.1 - w'.2| < p.inverse_tolerance ∧ (s.1, s.2.1) = step p r u v w'))
    (fun s : ℝ × ℝ × ℤ × Bool => s.2.2.2 = true → ∃ w' : ℝ × ℝ,
      |s.1 - w'.1| < p.inverse_tolerance ∧ |s.2.1 - w'.2| < p.inverse_tolerance ∧ (s.1, s.2.1) = step p r u v w')
    (fun s : ℝ × ℝ × ℤ × Bool => s.2.2.1.toNat) ⟨le_refl _, by simp⟩ (by simp [Rs.loopFuel]) ?_ hs
  · obtain ⟨x, y, loops, conv⟩ := s
    cases conv
    · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    · obtain ⟨w', h1, h2, h3⟩ := key rfl
      refine ⟨(x, y), w', h1, h2, h3, ?_⟩
      simp only [not_true, if_false, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at h
      exact h.symm
  · rintro i ⟨x, y, loops, conv⟩ t ⟨hl, hP⟩ hf
    simp only [pure, Except.pure] at hf
    split_ifs at hf with hg <;> simp only [Except.ok.injEq] at hf <;> subst hf
    · have h0 : loops > 0 := hg.1
      simp only at hl
      refine ⟨⟨by simp only; omega, fun hcv => ?_⟩, by simp only; omega⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcv ⊢
      exact ⟨(x, y), hcv.1, hcv.2, rfl⟩
    · exact hP

/-- At order 1 the double Horner sum without the constants is the pair of cross coefficients. -/
theorem double_one_one (cx cy : Array ℝ) (e n : ℝ) :
    double_real_eval 1 cx cy e n 1 = (Rs.idx cx 2, Rs.idx cy 2) := by
  have h3 : real_count (α := ℝ) 1 = 3 := by
    have := index_eq 1 (by norm_num)
    simp only [Nat.cast_one] at this
    unfold real_count; rw [this]; rfl
  unfold double_real_eval
  simp only [h3, id_bind]
  rw [show Rs.loopFuel = Rs.loopFuel - 1 + 1 by rfl]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, List.range'_succ, List.forIn_cons, lt_irrefl, not_false_eq_true, ite_true, gt_iff_lt]
  rfl

/-- At order 1 the one-variable sum without the constant is the linear coefficient. -/
theorem single_one_one (c : Array ℝ) (x : ℝ) : single_real_eval 1 c x 1 = Rs.idx c 1 := by
  have h1 : index (α := ℝ) 1 = 1 := by simpa using index_eq 1 (by norm_num)
  unfold single_real_eval
  simp only [h1, id_bind]
  rw [show Rs.loopFuel = Rs.loopFuel - 1 + 1 by rfl]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, List.range'_succ, List.forIn_cons, lt_irrefl, not_false_eq_true, ite_true, gt_iff_lt]
  rfl

/-- At order 1 `double_real_eval` is the pair of affine maps of the six coefficients. -/
theorem double_one_zero (cx cy : Array ℝ) (e n : ℝ) :
    double_real_eval 1 cx cy e n 0 =
      (n * Rs.idx cx 2 + (e * Rs.idx cx 1 + Rs.idx cx 0), e * Rs.idx cy 2 + (n * Rs.idx cy 1 + Rs.idx cy 0)) := by
  have h3 : real_count (α := ℝ) 1 = 3 := by
    have := index_eq 1 (by norm_num)
    simp only [Nat.cast_one] at this
    unfold real_count; rw [this]; rfl
  have hr : Rs.rangeI 1 (1 + 1) = #[1] := by
    rw [rangeI_cons _ _ (by norm_num), rangeI_nil _ _ (by norm_num)]; rfl
  unfold double_real_eval
  simp only [h3, id_bind]
  rw [show Rs.loopFuel = Rs.loopFuel - 2 + 1 + 1 by rfl]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, List.range'_succ, List.forIn_cons, lt_irrefl, not_false_eq_true, not_true, ite_true, ite_false,
    gt_iff_lt, hr, zero_lt_one, sub_self, num_add, num_mul]
  rfl

/-- At order 1 the real iterative inverse is exact: with a regular linear part, the forward polynomial gives `(u, v)`
back from the answer (when the answer is in `+range` of the origin). -/
theorem iterative_real_order_one (p : Polynomials ℝ) (r : RealCoefficients ℝ) (hr : p.real = some r)
    (hc : p.complex = none) (ho : p.order = 1)
    (hd : Rs.idx r.fwd_u 1 * Rs.idx r.fwd_v 1 - Rs.idx r.fwd_u 2 * Rs.idx r.fwd_v 2 ≠ 0) (u v : ℝ) (a : ℝ × ℝ)
    (h : p.iterative_real u v = .ok a)
    (h1 : |a.2 - p.fwd_origin.2| ≤ p.range) (h2 : |a.1 - p.fwd_origin.1| ≤ p.range) :
    p.direct true a.1 a.2 = .ok (u, v) := by
  obtain ⟨-, -, w, w', -, -, hw, ha⟩ := iterative_real_spec p r hr u v a h
  have hin := (in_range_iff p _ _).mpr ⟨h1, h2⟩
  unfold Polynomials.direct
  simp only [hc, hr, if_true, num_sub, hin, except_bind_ok, except_pure, ho, double_one_zero]
  have e1 : a.1 - p.fwd_origin.1 = w.1 := by rw [ha]; simp
  have e2 : a.2 - p.fwd_origin.2 = w.2 := by rw [ha]; simp
  simp only [step, ho, double_one_one, single_one_one] at hw
  rw [e1, e2, Except.ok.injEq, Prod.mk.injEq]
  have w1 := congrArg Prod.fst hw
  have w2 := congrArg Prod.snd hw
  simp only at w1 w2
  rw [w1, w2]
  generalize Rs.idx r.fwd_u 0 = a0, Rs.idx r.fwd_u 1 = a1, Rs.idx r.fwd_u 2 = a2,
    Rs.idx r.fwd_v 0 = b0, Rs.idx r.fwd_v 1 = b1, Rs.idx r.fwd_v 2 = b2 at *
  constructor <;> field_simp <;> ring

/-- The step, without inverse coefficients, at order 1: forward of the inverse gives the coordinate back, height and time
included, when the offset found is in `+range`. -/
theorem Horner.forward_of_inverse (s : Horner ℝ) (r : RealCoefficients ℝ) (hr : s.poly.real = some r)
    (hc : s.poly.complex = none) (hi : s.poly.has_inv = false) (ho : s.poly.order = 1)
    (hd : Rs.idx r.fwd_u 1 * Rs.idx r.fwd_v 1 - Rs.idx r.fwd_u 2 * Rs.idx r.fwd_v 2 ≠ 0)
    (c q : Gen.engine.Coord ℝ) (h : s.inverse c = .ok q)
    (h1 : |q.y - s.poly.fwd_origin.2| ≤ s.poly.range) (h2 : |q.x - s.poly.fwd_origin.1| ≤ s.poly.range) :
    s.forward q = .ok c := by
  unfold Horner.inverse at h
  simp only [num_isFinite, not_true, or_self, ite_false, hi, hc, Option.isSome_none, Bool.false_eq_true] at h
  cases ha : s.poly.iterative_real c.x c.y with
  | error e => simp [ha, bind, Except.bind, pure, Except.pure] at h
  | ok a =>
    simp only [ha, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    have d := iterative_real_order_one s.poly r hr hc ho hd c.x c.y a ha h1 h2
    unfold Horner.forward
    simp only [num_isFinite, not_true, or_self, ite_false, d, bind, Except.bind, pure, Except.pure]

end ProjModel.Gen.projections.models.horner

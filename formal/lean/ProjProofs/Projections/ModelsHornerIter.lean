import ProjProofs.Projections.Horner

/-! # `models/horner`: what the iterative inverse returns -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.horner

open LotC

/-- The answer of the complex Newton inverse, for any order: it is one more step `w = dz / Q(w')` from an iterate `w'`
closer than `+inv_tolerance` in each part, `Q` being the secant slope `complex_eval … 1`; the point is in `+range`. -/
theorem iterative_complex_spec (p : Polynomials ℝ) (c : ComplexCoefficients ℝ) (hc : p.complex = some c) (u v : ℝ)
    (r : ℝ × ℝ) (h : p.iterative_complex u v = .ok r) :
    |v| ≤ p.range ∧ |u| ≤ p.range ∧ ∃ w w' : ℝ × ℝ,
      |w.1 - w'.1| < p.inverse_tolerance ∧ |w.2 - w'.2| < p.inverse_tolerance ∧
      w = cdiv (v - Rs.idx c.fwd_c 0, u - Rs.idx c.fwd_c 1)
        ((complex_eval p.order c.fwd_c w'.2 w'.1 1).2, (complex_eval p.order c.fwd_c w'.2 w'.1 1).1) ∧
      r = ((if p.uneg then -w.2 else w.2) + p.fwd_origin.1, (if p.vneg then -w.1 else w.1) + p.fwd_origin.2) := by
  unfold Polynomials.iterative_complex at h
  cases hr : p.in_range v u with
  | error e => simp only [hr, bind, Except.bind] at h; cases h
  | ok _ =>
  obtain ⟨hv, hu⟩ := (in_range_iff p v u).mp hr
  refine ⟨hv, hu, ?_⟩
  simp only [hr, hc, Rs.okOr, except_bind_ok, num_sub, num_abs, num_lt, zero_lit] at h
  generalize hs : (forIn [0:Rs.loopFuel] _ _ : Except Gen.engine.TransformError ((ℝ × ℝ) × ℤ × Bool)) = s at h
  cases s with
  | error e => simp only [bind, Except.bind] at h; cases h
  | ok s =>
  have key := while_inv_e Rs.loopFuel _ s _
    (fun s : (ℝ × ℝ) × ℤ × Bool => s.2.1 ≤ 32 ∧ (s.2.2 = true → ∃ w' : ℝ × ℝ,
      |s.1.1 - w'.1| < p.inverse_tolerance ∧ |s.1.2 - w'.2| < p.inverse_tolerance ∧
      s.1 = cdiv (v - Rs.idx c.fwd_c 0, u - Rs.idx c.fwd_c 1)
        ((complex_eval p.order c.fwd_c w'.2 w'.1 1).2, (complex_eval p.order c.fwd_c w'.2 w'.1 1).1)))
    (fun s : (ℝ × ℝ) × ℤ × Bool => s.2.2 = true → ∃ w' : ℝ × ℝ,
      |s.1.1 - w'.1| < p.inverse_tolerance ∧ |s.1.2 - w'.2| < p.inverse_tolerance ∧
      s.1 = cdiv (v - Rs.idx c.fwd_c 0, u - Rs.idx c.fwd_c 1)
        ((complex_eval p.order c.fwd_c w'.2 w'.1 1).2, (complex_eval p.order c.fwd_c w'.2 w'.1 1).1))
    (fun s : (ℝ × ℝ) × ℤ × Bool => s.2.1.toNat) ⟨le_refl _, by simp⟩ (by simp [Rs.loopFuel]) ?_ hs
  · obtain ⟨w, loops, conv⟩ := s
    cases conv
    · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    · obtain ⟨w', h1, h2, h3⟩ := key rfl
      refine ⟨w, w', h1, h2, h3, ?_⟩
      simp only [not_true, if_false, pure, Except.pure, bind, Except.bind] at h
      revert h
      cases p.uneg <;> cases p.vneg <;> simp [num_neg, num_add] <;> exact fun h => h.symm
  · rintro i ⟨w, loops, conv⟩ t ⟨hl, hP⟩ hf
    simp only [pure, Except.pure] at hf
    split_ifs at hf with hg <;> simp only [Except.ok.injEq] at hf <;> subst hf
    · have h0 : loops > 0 := hg.1
      simp only at hl
      refine ⟨⟨by simp only; omega, fun hcv => ?_⟩, by simp only; omega⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcv ⊢
      exact ⟨w, hcv.1, hcv.2, rfl⟩
    · exact hP

/-- At order 1 the complex inverse is exact: the forward polynomial gives `(u, v)` back from the answer. -/
theorem iterative_complex_order_one (p : Polynomials ℝ) (c : ComplexCoefficients ℝ) (hc : p.complex = some c) (ho : p.order = 1)
    (hu : p.uneg = false) (hv : p.vneg = false) (hd : coef c.fwd_c 1 ≠ 0) (u v : ℝ) (r : ℝ × ℝ)
    (h : p.iterative_complex u v = .ok r)
    (h1 : |r.2 - p.fwd_origin.2| ≤ p.range) (h2 : |r.1 - p.fwd_origin.1| ≤ p.range) :
    p.direct true r.1 r.2 = .ok (u, v) := by
  obtain ⟨-, -, w, w', -, -, hw, hr⟩ := iterative_complex_spec p c hc u v r h
  obtain ⟨q, hq, hval⟩ := direct_complex p c hc 1 (by simpa using ho) (by norm_num) hu hv r.1 r.2 h1 h2
  rw [hq]
  have slope := complex_eval_eq 1 1 (le_refl _) (by norm_num) c.fwd_c w'.2 w'.1
  simp only [Nat.cast_one, show (1 + 1 - 1 : ℕ) = 1 from rfl, Finset.sum_range_one, pow_zero, mul_one, add_zero] at slope
  have hw' := congrArg (fun z : ℝ × ℝ => (⟨z.1, z.2⟩ : ℂ)) hw
  simp only [ho, cdiv_eq, slope] at hw'
  have e1 : r.1 - p.fwd_origin.1 = w.2 := by rw [hr, hu]; simp
  have e2 : r.2 - p.fwd_origin.2 = w.1 := by rw [hr, hv]; simp
  have e0 : (⟨v - Rs.idx c.fwd_c 0, u - Rs.idx c.fwd_c 1⟩ : ℂ) = ⟨v, u⟩ - coef c.fwd_c 0 := by
    apply Complex.ext <;> simp [coef]
  rw [e1, e2, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one, hw', e0,
    mul_div_cancel₀ _ hd, add_sub_cancel] at hval
  have a := congrArg Complex.re hval
  have b := congrArg Complex.im hval
  simp only at a b
  obtain ⟨q1, q2⟩ := q
  simp only at a b
  rw [a, b]

end ProjModel.Gen.projections.models.horner

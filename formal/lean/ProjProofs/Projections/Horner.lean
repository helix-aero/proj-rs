import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.horner.s02

/-! # `models/horner`: polynomial shifts -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.horner

open LotC

theorem index_eq (n : ℕ) (h : n ≤ 1000000) : index (α := ℝ) (n : ℤ) = n := by
  unfold index
  rw [if_pos ⟨by omega, by omega⟩]
  rfl

/-- The coefficient `k` of a complex polynomial of the file. -/
noncomputable def coef (c : Array ℝ) (k : ℕ) : ℂ := ⟨Rs.idx c (2 * k : ℤ), Rs.idx c (2 * k + 1 : ℤ)⟩

/-- `complex_eval` is the value at `n + i e` of the polynomial whose first `m` terms were dropped and shifted: the
polynomial itself for `m = 0`, the secant slope of the iteration for `m = 1`. No index leaves the table. -/
theorem complex_eval_eq (order m : ℕ) (hm : m ≤ order) (ho : order ≤ 10000) (c : Array ℝ) (e n : ℝ) :
    let r := complex_eval (order : ℤ) c e n (m : ℤ)
    (⟨r.2, r.1⟩ : ℂ) = ∑ j ∈ Finset.range (order + 1 - m), coef c (m + j) * (⟨n, e⟩ : ℂ) ^ j := by
  unfold complex_eval complex_count
  simp only [index_eq order (by omega), index_eq m (by omega), id_bind, num_add, num_mul, num_sub]
  rw [show (2 : ℤ) * order + 2 - 1 = 2 * order + 1 by ring, show (2 : ℤ) * order + 1 - 1 = 2 * order by ring]
  generalize hs : Id.run (forIn [0:Rs.loopFuel] _ _) = s
  have key : (⟨s.2.2, s.2.1⟩ : ℂ) = ∑ j ∈ Finset.range (order + 1 - m), coef c (m + j) * (⟨n, e⟩ : ℂ) ^ j := by
    rw [← hs]
    refine while_inv Rs.loopFuel _ _
      (fun s : ℤ × ℝ × ℝ => ∃ k : ℕ, m ≤ k ∧ k ≤ order ∧ s.1 = 2 * k ∧
        (⟨s.2.2, s.2.1⟩ : ℂ) = ∑ j ∈ Finset.range (order + 1 - k), coef c (k + j) * (⟨n, e⟩ : ℂ) ^ j)
      (fun s : ℤ × ℝ × ℝ => (⟨s.2.2, s.2.1⟩ : ℂ) = ∑ j ∈ Finset.range (order + 1 - m), coef c (m + j) * (⟨n, e⟩ : ℂ) ^ j)
      (fun s : ℤ × ℝ × ℝ => s.1.toNat) ?_ ?_ ?_
    · refine ⟨order, hm, le_refl _, rfl, ?_⟩
      simp [coef]
    · simp only [Rs.loopFuel]; omega
    · rintro - ⟨i, E, N⟩ ⟨k, h1, h2, h3, h4⟩
      simp only at h3 h4
      subst h3
      by_cases hc : (2 * k : ℤ) > m * 2
      · right
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        refine ⟨_, by simp only [hc, not_true, if_false]; rfl, ⟨k, by omega, by omega, by push_cast; ring, ?_⟩, by simp only; omega⟩
        rw [show order + 1 - k = (order + 1 - (k + 1)) + 1 by omega, Finset.sum_range_succ']
        have : ∑ j ∈ Finset.range (order + 1 - (k + 1)), coef c (k + (j + 1)) * (⟨n, e⟩ : ℂ) ^ (j + 1) = ⟨N, E⟩ * ⟨n, e⟩ := by
          rw [h4, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show k + 1 + j = k + (j + 1) by ring]; ring
        rw [this]
        simp only [coef]
        rw [show (2 * ((k + 1 : ℕ) : ℤ) - 1) = 2 * k + 1 by push_cast; ring, show (2 * (k : ℤ) + 1 - 1) = 2 * k by ring]
        apply Complex.ext <;> simp <;> ring
      · left
        have : k = m := by omega
        subst this
        exact ⟨_, by simp only [hc, not_false_eq_true, if_true]; rfl, h4⟩
  simp only [id_run, id_pure]
  exact key

/-- `cdiv` is the division of the complex numbers. -/
theorem cdiv_eq (a b : ℝ × ℝ) : (⟨(cdiv a b).1, (cdiv a b).2⟩ : ℂ) = ⟨a.1, a.2⟩ / ⟨b.1, b.2⟩ := by
  apply Complex.ext <;> simp [cdiv, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

/-- A point out of `+range` is refused, and only such a point. -/
theorem in_range_iff (p : Polynomials ℝ) (n e : ℝ) : p.in_range n e = .ok () ↔ |n| ≤ p.range ∧ |e| ≤ p.range := by
  simp only [Polynomials.in_range, num_abs, num_gt]
  split_ifs with h
  · simp only [reduceCtorEq, false_iff]; rintro ⟨h1, h2⟩; rcases h with h | h <;> linarith
  · push Not at h; simp [h]

/-- The complex form of `+proj=horner`: a point in range goes to the value of the polynomial of the file. -/
theorem direct_complex (p : Polynomials ℝ) (c : ComplexCoefficients ℝ) (hc : p.complex = some c) (order : ℕ) (ho : p.order = order)
    (h4 : order ≤ 10000) (hu : p.uneg = false) (hv : p.vneg = false) (u v : ℝ)
    (h1 : |v - p.fwd_origin.2| ≤ p.range) (h2 : |u - p.fwd_origin.1| ≤ p.range) :
    ∃ r, p.direct true u v = .ok r ∧ (⟨r.2, r.1⟩ : ℂ) =
      ∑ j ∈ Finset.range (order + 1), coef c.fwd_c j * (⟨v - p.fwd_origin.2, u - p.fwd_origin.1⟩ : ℂ) ^ j := by
  unfold Polynomials.direct
  have := (in_range_iff p _ _).mpr ⟨h1, h2⟩
  simp only [hc, hu, hv, Bool.false_eq_true, if_false, if_true, num_sub, this, except_bind_ok, except_pure, ho]
  refine ⟨_, rfl, ?_⟩
  have := complex_eval_eq order 0 (by omega) h4 c.fwd_c (u - p.fwd_origin.1) (v - p.fwd_origin.2)
  simpa using this

end ProjModel.Gen.projections.models.horner

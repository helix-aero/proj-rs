import ProjProofs.Projections.Defmodel
import ProjModel.Gen.projections.models.defmodel.s02

/-! # `defmodel`: the iterative inverse and the bilinear reading of a cell -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.models.defmodel

open LotC

/-- A loop in `Option` ends in a state its `done` steps made, or one that still has the invariant. -/
theorem opt_loop {β σ : Type} (I P : σ → Prop) (f : β → σ → Option (ForInStep σ))
    (hd : ∀ b s s', I s → f b s = some (.done s') → P s') (hy : ∀ b s s', I s → f b s = some (.yield s') → I s')
    (l : List β) (s r : σ) (hs : I s) (h : forIn l s f = some r) : P r ∨ I r := by
  induction l generalizing s with
  | nil => simp [pure] at h; subst h; exact .inr hs
  | cons b l ih =>
    rw [List.forIn_cons] at h
    cases hf : f b s with
    | none => simp [hf, bind] at h
    | some st =>
      cases st with
      | done s' =>
        simp only [hf, bind, Option.bind, pure, Option.some.injEq] at h
        exact .inl (h ▸ hd b s s' hs hf)
      | yield s' =>
        simp only [hf, bind, Option.bind] at h
        exact ih s' (hy b s s' hs hf) h

/-- The answer of the inverse: a point `p` for which the forward pass, run in inverse mode, gave the target within
`1e-12` in `x`, `y` and `1e-3` in `z`, moved by that last residual. -/
theorem evaluate_inverse_spec (self : Evaluator ℝ) (x y z t : ℝ) (a : Array ℝ)
    (h : self.evaluate_inverse x y z t = some a) :
    ∃ px py pz : ℝ, ∃ q : Array ℝ, self.forward px py pz t .Inverse = some q ∧
      |Rs.idx q 0 - x| < 1.0e-12 ∧ |Rs.idx q 1 - y| < 1.0e-12 ∧ |Rs.idx q 2 - z| < 1.0e-3 ∧
      a = #[px - (Rs.idx q 0 - x), py - (Rs.idx q 1 - y), pz - (Rs.idx q 2 - z)] := by
  unfold Evaluator.evaluate_inverse at h
  simp only [← Array.forIn_toList] at h
  generalize hs : forIn (m := Option) (Rs.rangeI 0 10).toList _ _ = s at h
  cases s with
  | none => simp [bind] at h
  | some r =>
  have key := opt_loop (fun s : Option (Array ℝ) × ℝ × ℝ × ℝ => s.1 = none)
    (fun s : Option (Array ℝ) × ℝ × ℝ × ℝ => ∀ a, s.1 = some a →
      ∃ px py pz : ℝ, ∃ q : Array ℝ, self.forward px py pz t .Inverse = some q ∧
        |Rs.idx q 0 - x| < 1.0e-12 ∧ |Rs.idx q 1 - y| < 1.0e-12 ∧ |Rs.idx q 2 - z| < 1.0e-3 ∧
        a = #[px - (Rs.idx q 0 - x), py - (Rs.idx q 1 - y), pz - (Rs.idx q 2 - z)])
    _ ?_ ?_ _ _ r rfl hs
  · obtain ⟨o, px, py, pz⟩ := r
    cases o with
    | none => simp [bind, pure] at h
    | some b =>
      simp only [bind, Option.bind, pure, Option.some.injEq] at h
      subst h
      rcases key with k | k
      · exact k b rfl
      · simp at k
  · rintro i ⟨o, px, py, pz⟩ s' ho hf a ha
    cases hq : self.forward px py pz t .Inverse with
    | none => simp [hq, bind] at hf
    | some q =>
      simp only [hq, Option.bind_eq_bind, Option.bind_some, num_sub, num_abs, num_max, num_lt] at hf
      split_ifs at hf with c
      · simp only [pure, Option.bind_some, Option.some.injEq, ForInStep.done.injEq] at hf
        subst hf
        simp only [Option.some.injEq] at ha
        obtain ⟨c1, c2⟩ := c
        obtain ⟨c3, c4⟩ := max_lt_iff.mp c1
        exact ⟨px, py, pz, q, hq, c3, c4, c2, ha.symm⟩
      · simp [pure] at hf
  · rintro i ⟨o, px, py, pz⟩ s' ho hf
    cases hq : self.forward px py pz t .Inverse with
    | none => simp [hq, bind] at hf
    | some q =>
      simp only [hq, Option.bind_eq_bind, Option.bind_some, num_sub, num_abs, num_max, num_lt] at hf
      split_ifs at hf with c
      · simp [pure] at hf
      · simp only [pure, Option.some.injEq, ForInStep.yield.injEq] at hf
        subst hf
        rfl

/-- The bilinear value of a cell: each corner weight alone reads that corner, and with non-negative weights that add
up to one the value stays between any bounds of the four corners. -/
theorem cell_first_spec (c : Cell ℝ) (w : Weights ℝ) (lo hi : ℝ) (h0 : 0 ≤ w.m00) (h1 : 0 ≤ w.m01) (h2 : 0 ≤ w.m10)
    (h3 : 0 ≤ w.m11) (hs : w.m00 + w.m01 + w.m10 + w.m11 = 1)
    (b : ∀ v ∈ [c.c00.1, c.c01.1, c.c10.1, c.c11.1], lo ≤ v ∧ v ≤ hi) :
    lo ≤ c.first w ∧ c.first w ≤ hi ∧ c.first ⟨1, 0, 0, 0⟩ = c.c00.1 ∧ c.first ⟨0, 1, 0, 0⟩ = c.c10.1 ∧
      c.first ⟨0, 0, 1, 0⟩ = c.c01.1 ∧ c.first ⟨0, 0, 0, 1⟩ = c.c11.1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at b
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := b
  simp only [Cell.first, num_add, num_mul]
  have el : lo = lo * w.m00 + lo * w.m01 + lo * w.m10 + lo * w.m11 := by linear_combination (-lo) * hs
  have eh : hi = hi * w.m00 + hi * w.m01 + hi * w.m10 + hi * w.m11 := by linear_combination (-hi) * hs
  refine ⟨?_, ?_, by ring, by ring, by ring, by ring⟩
  · have := add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right a1 h0) (mul_le_mul_of_nonneg_right b1 h1))
      (mul_le_mul_of_nonneg_right c1 h2)) (mul_le_mul_of_nonneg_right d1 h3)
    linarith
  · have := add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right a2 h0) (mul_le_mul_of_nonneg_right b2 h1))
      (mul_le_mul_of_nonneg_right c2 h2)) (mul_le_mul_of_nonneg_right d2 h3)
    linarith

/-- A cell is read exactly when its four corners are, each into its own field. -/
theorem cell_read_some (ix0 iy0 ix1 iy1 : ℤ) (value : ℤ → ℤ → Option (ℝ × ℝ × ℝ)) (c : Cell ℝ) :
    Cell.read (ix0, iy0, ix1, iy1) value = some c ↔ value ix0 iy0 = some c.c00 ∧ value ix1 iy0 = some c.c10 ∧
      value ix0 iy1 = some c.c01 ∧ value ix1 iy1 = some c.c11 := by
  unfold Cell.read
  obtain ⟨a, b, d, e⟩ := c
  rcases h0 : value ix0 iy0 with _ | v0 <;> rcases h1 : value ix1 iy0 with _ | v1 <;>
    rcases h2 : value ix0 iy1 with _ | v2 <;> rcases h3 : value ix1 iy1 with _ | v3 <;> simp [h0, h1, h2, h3]

end ProjModel.Gen.projections.models.defmodel

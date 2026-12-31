import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.horner.s02

/-! # `horner` with a complex polynomial of any degree: the way back finds the point, near enough to the origin -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Horner

open Gen.projections.models.horner LotC

theorem x4_index (n : ℕ) (h : n ≤ 1000000) : index (α := ℝ) (n : ℤ) = n := by
  unfold index
  rw [if_pos ⟨by omega, by omega⟩]
  rfl

/-- The coefficient `k` of a complex polynomial of the file. -/
noncomputable def x4_coef (c : Array ℝ) (k : ℕ) : ℂ := ⟨Rs.idx c (2 * k : ℤ), Rs.idx c (2 * k + 1 : ℤ)⟩

/-- `complex_eval` is the value at `n + i e` of the polynomial whose first `m` terms were dropped and shifted: the
polynomial itself for `m = 0`, the secant slope of the iteration for `m = 1`. No index leaves the table. -/
theorem x4_eval (order m : ℕ) (hm : m ≤ order) (ho : order ≤ 10000) (c : Array ℝ) (e n : ℝ) :
    let r := complex_eval (order : ℤ) c e n (m : ℤ)
    (⟨r.2, r.1⟩ : ℂ) = ∑ j ∈ Finset.range (order + 1 - m), x4_coef c (m + j) * (⟨n, e⟩ : ℂ) ^ j := by
  unfold complex_eval complex_count
  simp only [x4_index order (by omega), x4_index m (by omega), id_bind, num_add, num_mul, num_sub]
  rw [show (2 : ℤ) * order + 2 - 1 = 2 * order + 1 by ring, show (2 : ℤ) * order + 1 - 1 = 2 * order by ring]
  generalize hs : Id.run (forIn [0:Rs.loopFuel] _ _) = s
  have key : (⟨s.2.2, s.2.1⟩ : ℂ) = ∑ j ∈ Finset.range (order + 1 - m), x4_coef c (m + j) * (⟨n, e⟩ : ℂ) ^ j := by
    rw [← hs]
    refine while_inv Rs.loopFuel _ _
      (fun s : ℤ × ℝ × ℝ => ∃ k : ℕ, m ≤ k ∧ k ≤ order ∧ s.1 = 2 * k ∧
        (⟨s.2.2, s.2.1⟩ : ℂ) = ∑ j ∈ Finset.range (order + 1 - k), x4_coef c (k + j) * (⟨n, e⟩ : ℂ) ^ j)
      (fun s : ℤ × ℝ × ℝ => (⟨s.2.2, s.2.1⟩ : ℂ) = ∑ j ∈ Finset.range (order + 1 - m), x4_coef c (m + j) * (⟨n, e⟩ : ℂ) ^ j)
      (fun s : ℤ × ℝ × ℝ => s.1.toNat) ?_ ?_ ?_
    · refine ⟨order, hm, le_refl _, rfl, ?_⟩
      simp [x4_coef]
    · simp only [Rs.loopFuel]; omega
    · rintro - ⟨i, E, N⟩ ⟨k, h1, h2, h3, h4⟩
      simp only at h3 h4
      subst h3
      by_cases hc : (2 * k : ℤ) > m * 2
      · right
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        refine ⟨_, by simp only [hc, not_true, if_false]; rfl, ⟨k, by omega, by omega, by push_cast; ring, ?_⟩, by simp only; omega⟩
        rw [show order + 1 - k = (order + 1 - (k + 1)) + 1 by omega, Finset.sum_range_succ']
        have : ∑ j ∈ Finset.range (order + 1 - (k + 1)), x4_coef c (k + (j + 1)) * (⟨n, e⟩ : ℂ) ^ (j + 1) = ⟨N, E⟩ * ⟨n, e⟩ := by
          rw [h4, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show k + 1 + j = k + (j + 1) by ring]; ring
        rw [this]
        simp only [x4_coef]
        rw [show (2 * ((k + 1 : ℕ) : ℤ) - 1) = 2 * k + 1 by push_cast; ring, show (2 * (k : ℤ) + 1 - 1) = 2 * k by ring]
        apply Complex.ext <;> simp <;> ring
      · left
        have : k = m := by omega
        subst this
        exact ⟨_, by simp only [hc, not_false_eq_true, if_true]; rfl, h4⟩
  simp only [id_run, id_pure]
  exact key

/-- `cdiv` is the division of the complex numbers. -/
theorem x4_cdiv (a b : ℝ × ℝ) : (⟨(cdiv a b).1, (cdiv a b).2⟩ : ℂ) = ⟨a.1, a.2⟩ / ⟨b.1, b.2⟩ := by
  apply Complex.ext <;> simp [cdiv, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> ring

/-- A point out of `+range` is refused, and only such a point. -/
theorem x4_range (p : Polynomials ℝ) (n e : ℝ) : p.in_range n e = .ok () ↔ |n| ≤ p.range ∧ |e| ≤ p.range := by
  simp only [Polynomials.in_range, num_abs, num_gt]
  split_ifs with h
  · simp only [reduceCtorEq, false_iff]; rintro ⟨h1, h2⟩; rcases h with h | h <;> linarith
  · push Not at h; simp [h]

/-! ## The iteration on the complex numbers -/

theorem x4_pow_lip (R : ℝ) (R0 : 0 ≤ R) (x y : ℂ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (j : ℕ) : ‖x ^ j - y ^ j‖ ≤ j * R ^ (j - 1) * ‖x - y‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : x ^ (j + 1) - y ^ (j + 1) = x * (x ^ j - y ^ j) + (x - y) * y ^ j := by ring
    have p : ‖y ^ j‖ ≤ R ^ j := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hy j
    have q : R * (j * R ^ (j - 1) * ‖x - y‖) = j * R ^ j * ‖x - y‖ := by
      cases j with
      | zero => simp
      | succ j => rw [Nat.add_sub_cancel, pow_succ]; ring
    calc ‖x ^ (j + 1) - y ^ (j + 1)‖ ≤ ‖x‖ * ‖x ^ j - y ^ j‖ + ‖x - y‖ * ‖y ^ j‖ := by rw [e]; exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ R * (j * R ^ (j - 1) * ‖x - y‖) + ‖x - y‖ * R ^ j := add_le_add (mul_le_mul hx ih (norm_nonneg _) R0) (mul_le_mul_of_nonneg_left p (norm_nonneg _))
      _ = ((j + 1 : ℕ) : ℝ) * R ^ (j + 1 - 1) * ‖x - y‖ := by rw [q, Nat.add_sub_cancel]; push_cast; ring

/-- The polynomial without its first term, divided by the variable: `c₁ + c₂ z + c₃ z² + ...`. -/
noncomputable def x4_slope (order : ℕ) (c : Array ℝ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range order, x4_coef c (1 + j) * z ^ j

/-- The polynomial of the file, `c₀ + c₁ z + c₂ z² + ...`. -/
noncomputable def x4_poly (order : ℕ) (c : Array ℝ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range (order + 1), x4_coef c j * z ^ j

/-- How fast the slope may change at a distance `R` of the origin at most: `|c₂| + 2 |c₃| R + 3 |c₄| R² + ...`. -/
noncomputable def x4_bend (order : ℕ) (c : Array ℝ) (R : ℝ) : ℝ := ∑ j ∈ Finset.range order, ‖x4_coef c (1 + j)‖ * (j * R ^ (j - 1))

theorem x4_poly_slope (order : ℕ) (c : Array ℝ) (z : ℂ) : x4_poly order c z = x4_coef c 0 + z * x4_slope order c z := by
  unfold x4_poly x4_slope
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show 1 + j = j + 1 by ring]; ring

theorem x4_bend_nonneg (order : ℕ) (c : Array ℝ) (R : ℝ) (R0 : 0 ≤ R) : 0 ≤ x4_bend order c R := Finset.sum_nonneg fun j _ => by positivity

theorem x4_slope_lip (order : ℕ) (c : Array ℝ) (R : ℝ) (R0 : 0 ≤ R) (x y : ℂ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖x4_slope order c x - x4_slope order c y‖ ≤ x4_bend order c R * ‖x - y‖ := by
  unfold x4_slope x4_bend
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (x4_pow_lip R R0 x y hx hy j) (norm_nonneg _)

theorem x4_slope_low (order : ℕ) (h1 : 1 ≤ order) (c : Array ℝ) (R : ℝ) (R0 : 0 ≤ R) (x : ℂ) (hx : ‖x‖ ≤ R) :
    ‖x4_coef c 1‖ - x4_bend order c R * R ≤ ‖x4_slope order c x‖ := by
  have z : x4_slope order c 0 = x4_coef c 1 := by
    unfold x4_slope
    obtain ⟨n, rfl⟩ : ∃ n, order = n + 1 := ⟨order - 1, by omega⟩
    rw [Finset.sum_range_succ']; simp
  have l := x4_slope_lip order c R R0 0 x (by simpa using R0) hx
  rw [z, zero_sub, norm_neg] at l
  have t := norm_sub_norm_le (x4_coef c 1) (x4_slope order c x)
  have := mul_le_mul_of_nonneg_left hx (x4_bend_nonneg order c R R0)
  linarith

/-- One round of the iteration: the target divided by the slope at the last guess. -/
noncomputable def x4_round (order : ℕ) (c : Array ℝ) (d z : ℂ) : ℂ := d / x4_slope order c z

/-- Where the way back is sure to work: degree 1 to 10000, a disc of radius `R` where the slope stays away from zero (`m` or more) and
changes slowly (`L < 1`), and 32 rounds are enough for the tolerance. -/
structure X4Disc (order : ℕ) (c : Array ℝ) (R m L tol : ℝ) : Prop where
  degree : 1 ≤ order ∧ order ≤ 10000
  radius : 0 ≤ R
  steep : m = ‖x4_coef c 1‖ - x4_bend order c R * R
  away : 0 < m
  slow : L = R * x4_bend order c R / m
  less : L < 1
  enough : L ^ 31 * R < tol

theorem x4_round_in (order : ℕ) (c : Array ℝ) (R m L tol : ℝ) (G : X4Disc order c R m L tol) (d z : ℂ) (hd : ‖d‖ ≤ m * R) (hz : ‖z‖ ≤ R) :
    ‖x4_round order c d z‖ ≤ R := by
  have low := G.steep ▸ x4_slope_low order G.degree.1 c R G.radius z hz
  have p := lt_of_lt_of_le G.away low
  rw [x4_round, norm_div, div_le_iff₀ p]
  nlinarith [G.radius]

theorem x4_round_lip (order : ℕ) (c : Array ℝ) (R m L tol : ℝ) (G : X4Disc order c R m L tol) (d x y : ℂ) (hd : ‖d‖ ≤ m * R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖x4_round order c d x - x4_round order c d y‖ ≤ L * ‖x - y‖ := by
  have m0 := G.away
  have lx := G.steep ▸ x4_slope_low order G.degree.1 c R G.radius x hx
  have ly := G.steep ▸ x4_slope_low order G.degree.1 c R G.radius y hy
  have px := lt_of_lt_of_le m0 lx
  have py := lt_of_lt_of_le m0 ly
  have e : x4_round order c d x - x4_round order c d y = d * (x4_slope order c y - x4_slope order c x) / (x4_slope order c x * x4_slope order c y) := by
    have := norm_pos_iff.mp px
    have := norm_pos_iff.mp py
    unfold x4_round; field_simp
  have l := x4_slope_lip order c R G.radius y x hy hx
  have b := x4_bend_nonneg order c R G.radius
  rw [e, norm_div, norm_mul, norm_mul, div_le_iff₀ (mul_pos px py), G.slow, norm_sub_rev x y]
  have n := norm_nonneg (y - x)
  calc ‖d‖ * ‖x4_slope order c y - x4_slope order c x‖ ≤ (m * R) * (x4_bend order c R * ‖y - x‖) := mul_le_mul hd l (norm_nonneg _) (mul_nonneg m0.le G.radius)
    _ = R * x4_bend order c R / m * ‖y - x‖ * (m * m) := by field_simp
    _ ≤ R * x4_bend order c R / m * ‖y - x‖ * (‖x4_slope order c x‖ * ‖x4_slope order c y‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul lx ly m0.le px.le) (mul_nonneg (div_nonneg (mul_nonneg G.radius b) m0.le) n)

theorem x4_rounds (order : ℕ) (c : Array ℝ) (R m L tol : ℝ) (G : X4Disc order c R m L tol) (d : ℂ) (hd : ‖d‖ ≤ m * R) (k : ℕ) :
    ‖(x4_round order c d)^[k] 0‖ ≤ R ∧ ‖(x4_round order c d)^[k + 1] 0 - (x4_round order c d)^[k] 0‖ ≤ L ^ k * R := by
  have inside : ∀ k, ‖(x4_round order c d)^[k] 0‖ ≤ R := by
    intro k
    induction k with
    | zero => simpa using G.radius
    | succ k ih => rw [Function.iterate_succ_apply']; exact x4_round_in order c R m L tol G d _ hd ih
  refine ⟨inside k, ?_⟩
  have L0 : 0 ≤ L := by rw [G.slow]; exact div_nonneg (mul_nonneg G.radius (x4_bend_nonneg order c R G.radius)) G.away.le
  induction k with
  | zero => simpa using inside 1
  | succ k ih =>
    have h := x4_round_lip order c R m L tol G d ((x4_round order c d)^[k + 1] 0) ((x4_round order c d)^[k] 0) hd (inside _) (inside _)
    rw [← Function.iterate_succ_apply' (x4_round order c d) (k + 1), ← Function.iterate_succ_apply' (x4_round order c d) k] at h
    refine h.trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih L0

/-! ## The loop of the code runs it -/

noncomputable def x4_pair (z : ℂ) : ℝ × ℝ := (z.re, z.im)

noncomputable def x4_close (tol : ℝ) (a b : ℂ) : Bool := decide (|a.re - b.re| < tol) && decide (|a.im - b.im| < tol)

theorem x4_loop {ε : Type} (g : ℂ → ℂ) (tol : ℝ) (f : ℕ → (ℝ × ℝ) × ℤ × Bool → Except ε (ForInStep ((ℝ × ℝ) × ℤ × Bool)))
    (go : ∀ a z (l : ℤ), 0 < l → f a (x4_pair z, l, false) = .ok (.yield (x4_pair (g z), l - 1, x4_close tol (g z) z)))
    (stop : ∀ a w (l : ℤ), f a (w, l, true) = .ok (.done (w, l, true)))
    (n : ℕ) (last : x4_close tol (g^[n + 1] 0) (g^[n] 0) = true) :
    ∀ (i k : ℕ) (l : List ℕ), k + i = n → i + 1 < l.length → ∃ j ≤ n, ∃ r : ℤ, x4_close tol (g^[j + 1] 0) (g^[j] 0) = true ∧
      forIn l (x4_pair (g^[k] 0), (i : ℤ) + 1, false) f = .ok (x4_pair (g^[j + 1] 0), r, true) := by
  intro i
  induction i with
  | zero =>
    intro k l hk hl
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < l.length)
    obtain ⟨b, l, rfl⟩ := List.exists_cons_of_length_pos (by simp at hl; omega : 0 < l.length)
    have hk : k = n := by omega
    subst hk
    refine ⟨k, le_refl _, 0, last, ?_⟩
    rw [List.forIn_cons, go a _ _ (by norm_num), ← Function.iterate_succ_apply' g, last]
    show forIn (b :: l) _ f = _
    rw [List.forIn_cons, stop]; rfl
  | succ i ih =>
    intro k l hk hl
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < l.length)
    rw [List.forIn_cons, go a _ _ (by positivity), ← Function.iterate_succ_apply' g]
    cases c : x4_close tol (g^[k + 1] 0) (g^[k] 0) with
    | true =>
      obtain ⟨b, l, rfl⟩ := List.exists_cons_of_length_pos (by simp at hl; omega : 0 < l.length)
      refine ⟨k, by omega, ((i + 1 : ℕ) : ℤ) + 1 - 1, c, ?_⟩
      show forIn (b :: l) _ f = _
      rw [List.forIn_cons, stop]; rfl
    | false =>
      obtain ⟨j, hj, r, h1, h2⟩ := ih (k + 1) l (by omega) (by simp at hl; omega)
      refine ⟨j, hj, r, h1, ?_⟩
      show forIn l _ f = _
      rw [← h2]; push_cast; congr 3; ring

/-- `x` with its sign turned when the file asks for it. -/
def x4_sign (turn : Bool) (x : ℝ) : ℝ := if turn = true then -x else x

/-- The iteration answers: with a guess `w` in the disc that is one round after `w'`, itself in the disc and nearer than the tolerance. -/
theorem x4_answers (p : Polynomials ℝ) (c : ComplexCoefficients ℝ) (hc : p.complex = some c) (order : ℕ) (ho : p.order = order) (R m L : ℝ)
    (G : X4Disc order c.fwd_c R m L p.inverse_tolerance) (u v : ℝ) (hu : |u| ≤ p.range) (hv : |v| ≤ p.range) (d : ℂ) (hd : d = ⟨v, u⟩ - x4_coef c.fwd_c 0) (near : ‖d‖ ≤ m * R) :
    ∃ w w' : ℂ, ‖w‖ ≤ R ∧ ‖w'‖ ≤ R ∧ w = x4_round order c.fwd_c d w' ∧ |w.re - w'.re| < p.inverse_tolerance ∧ |w.im - w'.im| < p.inverse_tolerance ∧
      p.iterative_complex u v = .ok (x4_sign p.uneg w.im + p.fwd_origin.1, x4_sign p.vneg w.re + p.fwd_origin.2) := by
  have run := x4_rounds order c.fwd_c R m L _ G d near
  have last : x4_close p.inverse_tolerance ((x4_round order c.fwd_c d)^[31 + 1] 0) ((x4_round order c.fwd_c d)^[31] 0) = true := by
    have := lt_of_le_of_lt (run 31).2 G.enough
    unfold x4_close
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ← Complex.sub_re, ← Complex.sub_im]
    exact ⟨lt_of_le_of_lt (Complex.abs_re_le_norm _) this, lt_of_le_of_lt (Complex.abs_im_le_norm _) this⟩
  unfold Polynomials.iterative_complex
  rw [(x4_range p v u).mpr ⟨hv, hu⟩, hc]
  simp only [Rs.okOr, except_bind_ok, num_sub, num_abs, num_lt, zero_lit]
  have key : ∀ (f : ℕ → (ℝ × ℝ) × ℤ × Bool → Except Gen.engine.TransformError (ForInStep ((ℝ × ℝ) × ℤ × Bool))) (K : (ℝ × ℝ) × ℤ × Bool → Except Gen.engine.TransformError (ℝ × ℝ)),
      (∀ a z (l : ℤ), 0 < l → f a (x4_pair z, l, false) = .ok (.yield (x4_pair (x4_round order c.fwd_c d z), l - 1, x4_close p.inverse_tolerance (x4_round order c.fwd_c d z) z))) →
      (∀ a w (l : ℤ), f a (w, l, true) = .ok (.done (w, l, true))) →
      (∀ (w : ℂ) (r : ℤ), K (x4_pair w, r, true) = .ok (x4_sign p.uneg w.im + p.fwd_origin.1, x4_sign p.vneg w.re + p.fwd_origin.2)) →
      ∃ w w' : ℂ, ‖w‖ ≤ R ∧ ‖w'‖ ≤ R ∧ w = x4_round order c.fwd_c d w' ∧ |w.re - w'.re| < p.inverse_tolerance ∧ |w.im - w'.im| < p.inverse_tolerance ∧
        (forIn [0:Rs.loopFuel] (((0 : ℝ), (0 : ℝ)), (32 : ℤ), false) f >>= K) = .ok (x4_sign p.uneg w.im + p.fwd_origin.1, x4_sign p.vneg w.re + p.fwd_origin.2) := by
    intro f K go stop hK
    obtain ⟨j, -, r, h1, h2⟩ := x4_loop _ _ f go stop 31 last 31 0 (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step) (by norm_num) (by simp [Std.Legacy.Range.size, Rs.loopFuel])
    unfold x4_close at h1
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    refine ⟨_, _, (run (j + 1)).1, (run j).1, Function.iterate_succ_apply' _ _ _, h1.1, h1.2, ?_⟩
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have e : (((0 : ℝ), (0 : ℝ)), (32 : ℤ), false) = (x4_pair ((x4_round order c.fwd_c d)^[0] 0), ((31 : ℕ) : ℤ) + 1, false) := by simp [x4_pair]
    rw [e, h2]
    exact hK _ r
  refine key _ _ ?_ ?_ ?_
  · intro a z l hl
    have e : cdiv (v - Rs.idx c.fwd_c 0, u - Rs.idx c.fwd_c 1) ((complex_eval p.order c.fwd_c z.im z.re 1).2, (complex_eval p.order c.fwd_c z.im z.re 1).1) = x4_pair (x4_round order c.fwd_c d z) := by
      have h := x4_eval order 1 G.degree.1 G.degree.2 c.fwd_c z.im z.re
      have k := x4_cdiv (v - Rs.idx c.fwd_c 0, u - Rs.idx c.fwd_c 1) ((complex_eval p.order c.fwd_c z.im z.re 1).2, (complex_eval p.order c.fwd_c z.im z.re 1).1)
      rw [ho] at k ⊢
      dsimp only at h k
      rw [Nat.cast_one, Nat.add_sub_cancel] at h
      rw [h] at k
      have t : (⟨v - Rs.idx c.fwd_c 0, u - Rs.idx c.fwd_c 1⟩ : ℂ) = d := by rw [hd]; apply Complex.ext <;> simp [x4_coef]
      rw [t] at k
      have k : _ = x4_round order c.fwd_c d z := k
      exact Prod.ext (congrArg Complex.re k) (congrArg Complex.im k)
    dsimp only [x4_pair] at e ⊢
    rw [if_neg (not_not.mpr ⟨hl, Bool.false_ne_true⟩)]
    simp only [e]
    rfl
  · intro a w l
    simp only [not_true, and_false, not_false_eq_true, if_true]; rfl
  · intro w r
    simp only [not_true, if_false, x4_pair, x4_sign]
    cases p.uneg <;> cases p.vneg <;> simp [num_neg, num_add] <;> rfl

/-- The number of the plane that a coordinate stands for: north then east from the origin, turned where the file says so. -/
noncomputable def x4_point (p : Polynomials ℝ) (x y : ℝ) : ℂ := ⟨x4_sign p.vneg (y - p.fwd_origin.2), x4_sign p.uneg (x - p.fwd_origin.1)⟩

theorem x4_forward (p : Polynomials ℝ) (c : ComplexCoefficients ℝ) (hc : p.complex = some c) (order : ℕ) (ho : p.order = order) (h4 : order ≤ 10000) (x y : ℝ)
    (h1 : |x - p.fwd_origin.1| ≤ p.range) (h2 : |y - p.fwd_origin.2| ≤ p.range) :
    p.direct true x y = .ok ((x4_poly order c.fwd_c (x4_point p x y)).im, (x4_poly order c.fwd_c (x4_point p x y)).re) := by
  have e := x4_eval order 0 (by omega) h4 c.fwd_c (x4_sign p.uneg (x - p.fwd_origin.1)) (x4_sign p.vneg (y - p.fwd_origin.2))
  dsimp only at e
  simp only [Nat.cast_zero, Nat.sub_zero, zero_add] at e
  have e : _ = x4_poly order c.fwd_c (x4_point p x y) := e
  have r : ∀ a b : Bool, p.in_range (x4_sign b (y - p.fwd_origin.2)) (x4_sign a (x - p.fwd_origin.1)) = .ok () := by
    intro a b
    refine (x4_range _ _ _).mpr ⟨?_, ?_⟩
    · unfold x4_sign; split_ifs <;> simpa only [abs_neg] using h2
    · unfold x4_sign; split_ifs <;> simpa only [abs_neg] using h1
  rw [← e]
  unfold Polynomials.direct
  have r' := r p.uneg p.vneg
  simp only [hc, if_true, num_sub, num_neg, ho]
  revert r'
  unfold x4_sign
  cases p.uneg <;> cases p.vneg <;> simp only [if_true, if_false, Bool.false_eq_true] <;> intro r' <;> rw [r'] <;> rfl

/-- There and back through `horner` with a complex polynomial of any degree up to 10000 and no polynomial for the way back: every point `z` of the disc,
not too near to its rim, comes back within `√2 L / (1 - L)` times the tolerance asked for, height and date untouched. -/
theorem x4_there_and_back (self : Horner ℝ) (c : ComplexCoefficients ℝ) (hc : self.poly.complex = some c) (ninv : self.poly.has_inv = false) (order : ℕ) (ho : self.poly.order = order) (R m L : ℝ)
    (G : X4Disc order c.fwd_c R m L self.poly.inverse_tolerance) (a : Gen.engine.Coord ℝ)
    (h1 : |a.x - self.poly.fwd_origin.1| ≤ self.poly.range) (h2 : |a.y - self.poly.fwd_origin.2| ≤ self.poly.range)
    (inner : ‖x4_point self.poly a.x a.y‖ * (‖x4_coef c.fwd_c 1‖ + x4_bend order c.fwd_c R * R) ≤ m * R) (disc : ‖x4_point self.poly a.x a.y‖ ≤ R)
    (r1 : |(x4_poly order c.fwd_c (x4_point self.poly a.x a.y)).im| ≤ self.poly.range) (r2 : |(x4_poly order c.fwd_c (x4_point self.poly a.x a.y)).re| ≤ self.poly.range) :
    ∃ b d : Gen.engine.Coord ℝ, self.forward a = .ok b ∧ self.inverse b = .ok d ∧ |d.x - a.x| ≤ L / (1 - L) * (√2 * self.poly.inverse_tolerance) ∧
      |d.y - a.y| ≤ L / (1 - L) * (√2 * self.poly.inverse_tolerance) ∧ d.z = a.z ∧ d.t = a.t := by
  obtain ⟨z, hz⟩ : ∃ z, z = x4_point self.poly a.x a.y := ⟨_, rfl⟩
  have fw := x4_forward self.poly c hc order ho G.degree.2 a.x a.y h1 h2
  rw [← hz] at inner disc r1 r2 fw
  have Q := x4_poly_slope order c.fwd_c z
  have low := G.steep ▸ x4_slope_low order G.degree.1 c.fwd_c R G.radius z disc
  have sp := lt_of_lt_of_le G.away low
  have up : ‖x4_slope order c.fwd_c z‖ ≤ ‖x4_coef c.fwd_c 1‖ + x4_bend order c.fwd_c R * R := by
    have z0 : x4_slope order c.fwd_c 0 = x4_coef c.fwd_c 1 := by
      unfold x4_slope
      obtain ⟨n, hn⟩ : ∃ n, order = n + 1 := ⟨order - 1, by have := G.degree.1; omega⟩
      rw [hn, Finset.sum_range_succ']; simp
    have l := x4_slope_lip order c.fwd_c R G.radius z 0 disc (by simpa using G.radius)
    rw [z0, sub_zero] at l
    have t := norm_le_norm_add_norm_sub' (x4_slope order c.fwd_c z) (x4_coef c.fwd_c 1)
    have := mul_le_mul_of_nonneg_left disc (x4_bend_nonneg order c.fwd_c R G.radius)
    linarith
  obtain ⟨w, w', w1, w2, w3, w4, w5, run⟩ := x4_answers self.poly c hc order ho R m L G _ _ r1 r2 (z * x4_slope order c.fwd_c z) (by
      rw [show (⟨(x4_poly order c.fwd_c z).re, (x4_poly order c.fwd_c z).im⟩ : ℂ) = x4_poly order c.fwd_c z from rfl, Q]; ring) (by
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_left up (norm_nonneg _)).trans inner)
  have fix : z = x4_round order c.fwd_c (z * x4_slope order c.fwd_c z) z := by
    unfold x4_round; rw [mul_div_cancel_right₀ _ (norm_pos_iff.mp sp)]
  have near : ‖w - z‖ ≤ L / (1 - L) * (√2 * self.poly.inverse_tolerance) := by
    have l := x4_round_lip order c.fwd_c R m L _ G (z * x4_slope order c.fwd_c z) w' z (by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left up (norm_nonneg _)).trans inner) w2 disc
    rw [← w3, ← fix] at l
    have t : ‖w' - z‖ ≤ ‖w - w'‖ + ‖w - z‖ := by
      rw [norm_sub_rev w w']; calc ‖w' - z‖ = ‖(w' - w) + (w - z)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    have q : ‖w - w'‖ ≤ √2 * self.poly.inverse_tolerance := by
      refine (Complex.norm_le_sqrt_two_mul_max _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      rw [Complex.sub_re, Complex.sub_im]
      exact max_le w4.le w5.le
    have L0 : 0 ≤ L := by rw [G.slow]; exact div_nonneg (mul_nonneg G.radius (x4_bend_nonneg order _ R G.radius)) G.away.le
    have L1 : 0 < 1 - L := by linarith [G.less]
    rw [div_mul_eq_mul_div, le_div_iff₀ L1]
    nlinarith [mul_le_mul_of_nonneg_left t L0, mul_le_mul_of_nonneg_left q L0]
  have re := (Complex.abs_re_le_norm (w - z)).trans near
  have im := (Complex.abs_im_le_norm (w - z)).trans near
  rw [Complex.sub_re, hz] at re
  rw [Complex.sub_im, hz] at im
  refine ⟨⟨(x4_poly order c.fwd_c z).im, (x4_poly order c.fwd_c z).re, a.z, a.t⟩,
    ⟨x4_sign self.poly.uneg w.im + self.poly.fwd_origin.1, x4_sign self.poly.vneg w.re + self.poly.fwd_origin.2, a.z, a.t⟩, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · unfold Horner.forward
    rw [fw]; rfl
  · unfold Horner.inverse
    simp only [ninv, hc, Bool.false_eq_true, if_false, run]
    rfl
  · dsimp only [x4_point] at im ⊢
    refine le_of_eq_of_le ?_ im
    unfold x4_sign
    split_ifs
    · rw [← abs_neg]; congr 1; ring
    · congr 1; ring
  · dsimp only [x4_point] at re ⊢
    refine le_of_eq_of_le ?_ re
    unfold x4_sign
    split_ifs
    · rw [← abs_neg]; congr 1; ring
    · congr 1; ring

end ProjModel.X4Horner

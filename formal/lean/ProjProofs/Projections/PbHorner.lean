import ProjProofs.Reals
import ProjModel.Gen.projections.models.horner.s02

/-! # `horner`: the real polynomials are the ones of the file

The table of a real polynomial of order `m` holds its rows one after the other: row `k` has the `m + 1 - k` coefficients of
`t^0 s^k, t^1 s^k, …`. -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.models.horner

open Real

section loops
variable {σ β : Type}

private theorem while_inv (n : Nat) (init : σ) (f : Nat → σ → Id (ForInStep σ)) (P Q : σ → Prop) (m : σ → Nat)
    (h0 : P init) (hm : m init < n)
    (step : ∀ i s, P s → (∃ s', f i s = .done s' ∧ Q s') ∨ (∃ s', f i s = .yield s' ∧ P s' ∧ m s' < m s)) :
    Q (Id.run (forIn [0:n] init f)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  have : ∀ (l : List Nat) (s : σ), P s → m s < l.length → Q (Id.run (forIn l s f)) := by
    intro l
    induction l with
    | nil => intro s _ h; simp at h
    | cons a l ih =>
      intro s hs hl
      rw [List.forIn_cons]
      rcases step a s hs with ⟨s', h, hq⟩ | ⟨s', h, hp, hlt⟩
      · rw [h]; exact hq
      · rw [h]; exact ih s' hp (by simp at hl; omega)
  exact this _ _ h0 (by simpa using hm)

private theorem list_count (l : List β) (init : σ) (g : σ → σ) (P : Nat → σ → Prop)
    (h0 : P 0 init) (step : ∀ i s, i < l.length → P i s → P (i + 1) (g s)) :
    P l.length (Id.run (forIn l init fun _ s => (pure (ForInStep.yield (g s)) : Id _))) := by
  induction l generalizing init P with
  | nil => exact h0
  | cons a l ih =>
    rw [List.forIn_cons]
    exact ih (g init) (fun i s => P (i + 1) s) (step 0 _ (by simp) h0) fun i s hi => step (i + 1) s (by simpa using hi)

private theorem array_count (a : Array β) (n : ℕ) (ha : a.size = n) (init : σ) (g : σ → σ) (P : Nat → σ → Prop)
    (h0 : P 0 init) (step : ∀ i s, i < n → P i s → P (i + 1) (g s)) :
    P n (Id.run (forIn a init fun _ s => (pure (ForInStep.yield (g s)) : Id _))) := by
  subst ha
  rw [← Array.forIn_toList, ← Array.length_toList]
  exact list_count _ _ _ P h0 fun i s hi => step i s (by simpa using hi)

end loops

private theorem index_nat (n : ℕ) (h : n ≤ 1000000) : index (α := ℝ) (n : ℤ) = n := by
  unfold index
  rw [ite_eq_left ⟨by omega, by omega⟩]
  rfl

/-- Where row `k` of the table begins. -/
def rowStart (order k : ℕ) : ℕ := ∑ i ∈ Finset.range k, (order + 1 - i)

/-- Row `k` of the table: the polynomial in `t` that multiplies `s^k`. -/
noncomputable def row (order : ℕ) (c : Array ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (order + 1 - k), Rs.idx c (rowStart order k + j : ℤ) * t ^ j

private theorem rowStart_succ (order k : ℕ) : rowStart order (k + 1) = rowStart order k + (order + 1 - k) :=
  Finset.sum_range_succ _ _

private theorem two_rowStart (order k : ℕ) (h : k ≤ order + 1) : 2 * rowStart order k + k * k = k * (2 * order + 3) := by
  induction k with
  | zero => simp [rowStart]
  | succ k ih =>
    rw [rowStart_succ]
    have := ih (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, order = k + d := ⟨order - k, by omega⟩
    rw [show k + d + 1 - k = d + 1 by omega]
    nlinarith

private theorem real_count_eq (order : ℕ) (h : order ≤ 1000000) :
    real_count (α := ℝ) (order : ℤ) = (rowStart order (order + 1) : ℤ) := by
  unfold real_count
  simp only [index_nat order h]
  have := two_rowStart order (order + 1) le_rfl
  have : ((order : ℤ) + 1) * (order + 2) = 2 * (rowStart order (order + 1) : ℤ) := by zify at this; nlinarith
  rw [this, Int.mul_tdiv_cancel_left _ (by norm_num)]

/-- `single_real_eval` is row 0 of the table, less its first `m` terms and divided by `x^m`. -/
theorem pb_single_real_eval (order m : ℕ) (hm : m ≤ order) (ho : order ≤ 10000) (c : Array ℝ) (x : ℝ) :
    single_real_eval (order : ℤ) c x (m : ℤ) = ∑ j ∈ Finset.range (order + 1 - m), Rs.idx c (m + j : ℤ) * x ^ j := by
  unfold single_real_eval
  simp only [index_nat order (by omega)]
  refine while_inv Rs.loopFuel _ _
    (fun s : ℤ × ℝ × ℤ => ∃ k : ℕ, m ≤ k ∧ k ≤ order ∧ s.1 = k ∧ s.2.2 = k ∧
      s.2.1 = ∑ j ∈ Finset.range (order + 1 - k), Rs.idx c (k + j : ℤ) * x ^ j)
    (fun s : ℤ × ℝ × ℤ => s.2.1 = ∑ j ∈ Finset.range (order + 1 - m), Rs.idx c (m + j : ℤ) * x ^ j)
    (fun s : ℤ × ℝ × ℤ => s.2.2.toNat) ?_ ?_ ?_
  · exact ⟨order, hm, le_rfl, by simp, rfl, by simp⟩
  · simp only [Rs.loopFuel]; omega
  · rintro - ⟨i, u, r⟩ ⟨k, h1, h2, h3, h4, h5⟩
    dsimp only at h3 h4 h5 ⊢
    subst h3 h4
    by_cases hc : (k : ℤ) > m
    · right
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      refine ⟨_, by rw [ite_eq_right (not_not.mpr hc)]; rfl, ⟨k, by omega, by omega, by push_cast; ring, by push_cast; ring, ?_⟩,
        by dsimp only; omega⟩
      dsimp only
      rw [show order + 1 - k = (order + 1 - (k + 1)) + 1 by omega, Finset.sum_range_succ', h5, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show ((k + 1 : ℕ) : ℤ) + j = k + (j + 1 : ℕ) by push_cast; ring]; ring
      · simp
    · left
      obtain rfl : k = m := by omega
      exact ⟨_, by rw [ite_eq_left hc]; rfl, h5⟩

/-- One row, read from its last coefficient to its first. -/
private theorem row_step (order k i : ℕ) (c : Array ℝ) (t v : ℝ)
    (hv : v = ∑ j ∈ Finset.range (i + 1), Rs.idx c ((rowStart order (k + 1) : ℤ) - 1 - i + j) * t ^ j) :
    t * v + Rs.idx c ((rowStart order (k + 1) : ℤ) - 1 - i - 1) =
      ∑ j ∈ Finset.range (i + 1 + 1), Rs.idx c ((rowStart order (k + 1) : ℤ) - 1 - (i + 1 : ℕ) + j) * t ^ j := by
  rw [Finset.sum_range_succ', hv, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (rowStart order (k + 1) : ℤ) - 1 - (i + 1 : ℕ) + (j + 1 : ℕ) = rowStart order (k + 1) - 1 - i + j by push_cast; ring]
    ring
  · push_cast
    rw [show (rowStart order (k + 1) : ℤ) - 1 - (i + 1) + 0 = rowStart order (k + 1) - 1 - i - 1 by ring]
    simp

private theorem row_done (order k : ℕ) (hk : k ≤ order) (c : Array ℝ) (t : ℝ) :
    ∑ j ∈ Finset.range (order - k + 1), Rs.idx c ((rowStart order (k + 1) : ℤ) - 1 - (order - k : ℕ) + j) * t ^ j =
      row order c t k := by
  unfold row
  rw [show order + 1 - k = order - k + 1 by omega]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rowStart_succ, show (((rowStart order k + (order + 1 - k) : ℕ) : ℤ) - 1 - (order - k : ℕ) + j) = rowStart order k + j by omega]

private theorem horner_step (f : ℕ → ℝ) (order k : ℕ) (hk : k < order) (t : ℝ) :
    t * (∑ j ∈ Finset.range (order + 1 - (k + 1)), f (k + 1 + j) * t ^ j) + f k =
      ∑ j ∈ Finset.range (order + 1 - k), f (k + j) * t ^ j := by
  rw [show order + 1 - k = (order + 1 - (k + 1)) + 1 by omega, Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [show k + 1 + j = k + (j + 1) by ring]; ring
  · simp

/-- `double_real_eval`: the two polynomials of the file, `∑ row_k(e) n^k` and `∑ row_k(n) e^k`, less their first `m` rows. No
index leaves the tables. -/
theorem pb_double_real_eval (order m : ℕ) (hm : m ≤ order) (ho : order ≤ 1000) (cx cy : Array ℝ) (e n : ℝ) :
    double_real_eval (order : ℤ) cx cy e n (m : ℤ) =
      (∑ k ∈ Finset.range (order + 1 - m), row order cx e (m + k) * n ^ k,
        ∑ k ∈ Finset.range (order + 1 - m), row order cy n (m + k) * e ^ k) := by
  unfold double_real_eval
  simp only [real_count_eq order (by omega)]
  have last : ∀ (c : Array ℝ) (t : ℝ), Rs.idx c ((rowStart order (order + 1) : ℤ) - 1) = row order c t order := by
    intro c t
    rw [← row_done order order le_rfl c t]
    simp
  refine while_inv Rs.loopFuel _ _
    (fun s : ℤ × ℤ × ℝ × ℝ × ℤ => ∃ k : ℕ, m ≤ k ∧ k ≤ order ∧ s.1 = rowStart order k ∧ s.2.1 = rowStart order k ∧
      s.2.2.2.2 = k ∧ s.2.2.1 = ∑ j ∈ Finset.range (order + 1 - k), row order cy n (k + j) * e ^ j ∧
      s.2.2.2.1 = ∑ j ∈ Finset.range (order + 1 - k), row order cx e (k + j) * n ^ j)
    (fun s : ℤ × ℤ × ℝ × ℝ × ℤ => (s.2.2.2.1, s.2.2.1) =
      (∑ k ∈ Finset.range (order + 1 - m), row order cx e (m + k) * n ^ k,
        ∑ k ∈ Finset.range (order + 1 - m), row order cy n (m + k) * e ^ k))
    (fun s : ℤ × ℤ × ℝ × ℝ × ℤ => s.2.2.2.2.toNat) ?_ ?_ ?_
  · have : (rowStart order (order + 1) : ℤ) - 1 = rowStart order order := by rw [rowStart_succ]; push_cast; omega
    refine ⟨order, hm, le_rfl, this, this, rfl, ?_, ?_⟩
    · dsimp only; rw [last cy n]; simp
    · dsimp only; rw [last cx e]; simp
  · simp only [Rs.loopFuel]; omega
  · rintro - ⟨ix, iy, N, E, r⟩ ⟨k, h1, h2, h3, h4, h5, h6, h7⟩
    dsimp only at h3 h4 h5 h6 h7 ⊢
    subst h3 h4 h5
    by_cases hc : (k : ℤ) > m
    · right
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [ite_eq_right (not_not.mpr hc)]
      have inner := array_count (Rs.rangeI ((k + 1 : ℕ) : ℤ) ((order : ℤ) + 1)).reverse (order - k)
        (by simp only [Rs.rangeI, Array.size_reverse, Array.size_map, Array.size_range]; omega)
        ((rowStart order (k + 1) : ℤ) - 1, (rowStart order (k + 1) : ℤ) - 1, Rs.idx cy ((rowStart order (k + 1) : ℤ) - 1),
          Rs.idx cx ((rowStart order (k + 1) : ℤ) - 1))
        (fun s : ℤ × ℤ × ℝ × ℝ => (s.1 - 1, s.2.1 - 1, n * s.2.2.1 + Rs.idx cy (s.2.1 - 1), e * s.2.2.2 + Rs.idx cx (s.1 - 1)))
        (fun i s => s.1 = (rowStart order (k + 1) : ℤ) - 1 - i ∧ s.2.1 = (rowStart order (k + 1) : ℤ) - 1 - i ∧
          s.2.2.1 = ∑ j ∈ Finset.range (i + 1), Rs.idx cy ((rowStart order (k + 1) : ℤ) - 1 - i + j) * n ^ j ∧
          s.2.2.2 = ∑ j ∈ Finset.range (i + 1), Rs.idx cx ((rowStart order (k + 1) : ℤ) - 1 - i + j) * e ^ j)
        (by simp)
        (by
          rintro i ⟨a, b, u, v⟩ hi ⟨p1, p2, p3, p4⟩
          dsimp only at p1 p2 p3 p4 ⊢
          subst p1 p2
          refine ⟨by push_cast; ring, by push_cast; ring, ?_, ?_⟩
          · exact row_step order k i cy n u p3
          · exact row_step order k i cx e v p4)
      rw [row_done order k (by omega), row_done order k (by omega)] at inner
      generalize hs : Id.run (forIn (Rs.rangeI ((k + 1 : ℕ) : ℤ) ((order : ℤ) + 1)).reverse _ _) = s at inner
      obtain ⟨q1, q2, q3, q4⟩ := inner
      have hk : (rowStart order (k + 1) : ℤ) - 1 - (order - k : ℕ) = rowStart order k := by rw [rowStart_succ]; push_cast; omega
      refine ⟨(s.1, s.2.1, e * N + s.2.2.1, n * E + s.2.2.2, ((k + 1 : ℕ) : ℤ) - 1), ?_,
        ⟨k, by omega, by omega, by dsimp only; rw [q1, hk], by dsimp only; rw [q2, hk], by push_cast; ring, ?_, ?_⟩,
        by dsimp only; omega⟩
      · rw [← hs]; rfl
      · dsimp only; rw [q3, h6]; exact horner_step (row order cy n) order k (by omega) e
      · dsimp only; rw [q4, h7]; exact horner_step (row order cx e) order k (by omega) n
    · left
      obtain rfl : k = m := by omega
      exact ⟨_, by rw [ite_eq_left hc]; rfl, by rw [h6, h7]⟩

/-- The point of the linear system that the iteration of the inverse solves is the point of the polynomial: value at the origin
plus `e` times the slope of row 0 plus `n` times the slope of the other rows. -/
theorem pb_secant (order : ℕ) (h1 : 1 ≤ order) (ho : order ≤ 1000) (cx cy : Array ℝ) (e n : ℝ) :
    double_real_eval (order : ℤ) cx cy e n 0 =
      (Rs.idx cx 0 + e * single_real_eval (order : ℤ) cx e 1 + n * (double_real_eval (order : ℤ) cx cy e n 1).1,
        Rs.idx cy 0 + n * single_real_eval (order : ℤ) cy n 1 + e * (double_real_eval (order : ℤ) cx cy e n 1).2) := by
  have a0 := pb_double_real_eval order 0 (by omega) ho cx cy e n
  have a1 := pb_double_real_eval order 1 h1 ho cx cy e n
  have b1 := pb_single_real_eval order 1 h1 (by omega) cx e
  have b2 := pb_single_real_eval order 1 h1 (by omega) cy n
  norm_cast at a0 a1 b1 b2
  rw [a0, a1, b1, b2]
  have split : ∀ (c : Array ℝ) (s t : ℝ), ∑ k ∈ Finset.range (order + 1 - 0), row order c s (0 + k) * t ^ k =
      Rs.idx c 0 + s * (∑ j ∈ Finset.range (order + 1 - 1), Rs.idx c ((1 + j : ℕ) : ℤ) * s ^ j) +
        t * ∑ k ∈ Finset.range (order + 1 - 1), row order c s (1 + k) * t ^ k := by
    intro c s t
    have r0 := horner_step (fun j => Rs.idx c (j : ℤ)) order 0 (by omega) s
    have r1 := horner_step (row order c s) order 0 (by omega) t
    simp only [Nat.zero_add] at r0 r1 ⊢
    rw [← r1, add_comm]
    have : row order c s 0 = ∑ j ∈ Finset.range (order + 1 - 0), Rs.idx c (j : ℤ) * s ^ j := by simp [row, rowStart]
    rw [this, ← r0]
    push_cast
    ring
  rw [split cx e n, split cy n e]

end ProjModel.Gen.projections.models.horner

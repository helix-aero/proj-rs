import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.horner.s02

/-! # `horner` with two real polynomials: there and back without a polynomial for the way back -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.X4HornerReal

open Gen.projections.models.horner LotC

open Real

section loops
variable {σ β : Type}

theorem x4_while_inv (n : Nat) (init : σ) (f : Nat → σ → Id (ForInStep σ)) (P Q : σ → Prop) (m : σ → Nat)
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

theorem x4_list_count (l : List β) (init : σ) (g : σ → σ) (P : Nat → σ → Prop)
    (h0 : P 0 init) (step : ∀ i s, i < l.length → P i s → P (i + 1) (g s)) :
    P l.length (Id.run (forIn l init fun _ s => (pure (ForInStep.yield (g s)) : Id _))) := by
  induction l generalizing init P with
  | nil => exact h0
  | cons a l ih =>
    rw [List.forIn_cons]
    exact ih (g init) (fun i s => P (i + 1) s) (step 0 _ (by simp) h0) fun i s hi => step (i + 1) s (by simpa using hi)

theorem x4_array_count (a : Array β) (n : ℕ) (ha : a.size = n) (init : σ) (g : σ → σ) (P : Nat → σ → Prop)
    (h0 : P 0 init) (step : ∀ i s, i < n → P i s → P (i + 1) (g s)) :
    P n (Id.run (forIn a init fun _ s => (pure (ForInStep.yield (g s)) : Id _))) := by
  subst ha
  rw [← Array.forIn_toList, ← Array.length_toList]
  exact x4_list_count _ _ _ P h0 fun i s hi => step i s (by simpa using hi)

end loops

theorem x4_index_nat (n : ℕ) (h : n ≤ 1000000) : index (α := ℝ) (n : ℤ) = n := by
  unfold index
  rw [ite_eq_left ⟨by omega, by omega⟩]
  rfl

def x4_rowStart (order k : ℕ) : ℕ := ∑ i ∈ Finset.range k, (order + 1 - i)

noncomputable def x4_row (order : ℕ) (c : Array ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (order + 1 - k), Rs.idx c (x4_rowStart order k + j : ℤ) * t ^ j

theorem x4_rowStart_succ (order k : ℕ) : x4_rowStart order (k + 1) = x4_rowStart order k + (order + 1 - k) :=
  Finset.sum_range_succ _ _

theorem x4_two_rowStart (order k : ℕ) (h : k ≤ order + 1) : 2 * x4_rowStart order k + k * k = k * (2 * order + 3) := by
  induction k with
  | zero => simp [x4_rowStart]
  | succ k ih =>
    rw [x4_rowStart_succ]
    have := ih (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, order = k + d := ⟨order - k, by omega⟩
    rw [show k + d + 1 - k = d + 1 by omega]
    nlinarith

theorem x4_real_count_eq (order : ℕ) (h : order ≤ 1000000) :
    real_count (α := ℝ) (order : ℤ) = (x4_rowStart order (order + 1) : ℤ) := by
  unfold real_count
  simp only [x4_index_nat order h]
  have := x4_two_rowStart order (order + 1) le_rfl
  have : ((order : ℤ) + 1) * (order + 2) = 2 * (x4_rowStart order (order + 1) : ℤ) := by zify at this; nlinarith
  rw [this, Int.mul_tdiv_cancel_left _ (by norm_num)]

theorem x4_single_real_eval (order m : ℕ) (hm : m ≤ order) (ho : order ≤ 10000) (c : Array ℝ) (x : ℝ) :
    single_real_eval (order : ℤ) c x (m : ℤ) = ∑ j ∈ Finset.range (order + 1 - m), Rs.idx c (m + j : ℤ) * x ^ j := by
  unfold single_real_eval
  simp only [x4_index_nat order (by omega)]
  refine x4_while_inv Rs.loopFuel _ _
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

theorem x4_row_step (order k i : ℕ) (c : Array ℝ) (t v : ℝ)
    (hv : v = ∑ j ∈ Finset.range (i + 1), Rs.idx c ((x4_rowStart order (k + 1) : ℤ) - 1 - i + j) * t ^ j) :
    t * v + Rs.idx c ((x4_rowStart order (k + 1) : ℤ) - 1 - i - 1) =
      ∑ j ∈ Finset.range (i + 1 + 1), Rs.idx c ((x4_rowStart order (k + 1) : ℤ) - 1 - (i + 1 : ℕ) + j) * t ^ j := by
  rw [Finset.sum_range_succ', hv, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (x4_rowStart order (k + 1) : ℤ) - 1 - (i + 1 : ℕ) + (j + 1 : ℕ) = x4_rowStart order (k + 1) - 1 - i + j by push_cast; ring]
    ring
  · push_cast
    rw [show (x4_rowStart order (k + 1) : ℤ) - 1 - (i + 1) + 0 = x4_rowStart order (k + 1) - 1 - i - 1 by ring]
    simp

theorem x4_row_done (order k : ℕ) (hk : k ≤ order) (c : Array ℝ) (t : ℝ) :
    ∑ j ∈ Finset.range (order - k + 1), Rs.idx c ((x4_rowStart order (k + 1) : ℤ) - 1 - (order - k : ℕ) + j) * t ^ j =
      x4_row order c t k := by
  unfold x4_row
  rw [show order + 1 - k = order - k + 1 by omega]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [x4_rowStart_succ, show (((x4_rowStart order k + (order + 1 - k) : ℕ) : ℤ) - 1 - (order - k : ℕ) + j) = x4_rowStart order k + j by omega]

theorem x4_horner_step (f : ℕ → ℝ) (order k : ℕ) (hk : k < order) (t : ℝ) :
    t * (∑ j ∈ Finset.range (order + 1 - (k + 1)), f (k + 1 + j) * t ^ j) + f k =
      ∑ j ∈ Finset.range (order + 1 - k), f (k + j) * t ^ j := by
  rw [show order + 1 - k = (order + 1 - (k + 1)) + 1 by omega, Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [show k + 1 + j = k + (j + 1) by ring]; ring
  · simp

theorem x4_double_real_eval (order m : ℕ) (hm : m ≤ order) (ho : order ≤ 1000) (cx cy : Array ℝ) (e n : ℝ) :
    double_real_eval (order : ℤ) cx cy e n (m : ℤ) =
      (∑ k ∈ Finset.range (order + 1 - m), x4_row order cx e (m + k) * n ^ k,
        ∑ k ∈ Finset.range (order + 1 - m), x4_row order cy n (m + k) * e ^ k) := by
  unfold double_real_eval
  simp only [x4_real_count_eq order (by omega)]
  have last : ∀ (c : Array ℝ) (t : ℝ), Rs.idx c ((x4_rowStart order (order + 1) : ℤ) - 1) = x4_row order c t order := by
    intro c t
    rw [← x4_row_done order order le_rfl c t]
    simp
  refine x4_while_inv Rs.loopFuel _ _
    (fun s : ℤ × ℤ × ℝ × ℝ × ℤ => ∃ k : ℕ, m ≤ k ∧ k ≤ order ∧ s.1 = x4_rowStart order k ∧ s.2.1 = x4_rowStart order k ∧
      s.2.2.2.2 = k ∧ s.2.2.1 = ∑ j ∈ Finset.range (order + 1 - k), x4_row order cy n (k + j) * e ^ j ∧
      s.2.2.2.1 = ∑ j ∈ Finset.range (order + 1 - k), x4_row order cx e (k + j) * n ^ j)
    (fun s : ℤ × ℤ × ℝ × ℝ × ℤ => (s.2.2.2.1, s.2.2.1) =
      (∑ k ∈ Finset.range (order + 1 - m), x4_row order cx e (m + k) * n ^ k,
        ∑ k ∈ Finset.range (order + 1 - m), x4_row order cy n (m + k) * e ^ k))
    (fun s : ℤ × ℤ × ℝ × ℝ × ℤ => s.2.2.2.2.toNat) ?_ ?_ ?_
  · have : (x4_rowStart order (order + 1) : ℤ) - 1 = x4_rowStart order order := by rw [x4_rowStart_succ]; push_cast; omega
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
      have inner := x4_array_count (Rs.rangeI ((k + 1 : ℕ) : ℤ) ((order : ℤ) + 1)).reverse (order - k)
        (by simp only [Rs.rangeI, Array.size_reverse, Array.size_map, Array.size_range]; omega)
        ((x4_rowStart order (k + 1) : ℤ) - 1, (x4_rowStart order (k + 1) : ℤ) - 1, Rs.idx cy ((x4_rowStart order (k + 1) : ℤ) - 1),
          Rs.idx cx ((x4_rowStart order (k + 1) : ℤ) - 1))
        (fun s : ℤ × ℤ × ℝ × ℝ => (s.1 - 1, s.2.1 - 1, n * s.2.2.1 + Rs.idx cy (s.2.1 - 1), e * s.2.2.2 + Rs.idx cx (s.1 - 1)))
        (fun i s => s.1 = (x4_rowStart order (k + 1) : ℤ) - 1 - i ∧ s.2.1 = (x4_rowStart order (k + 1) : ℤ) - 1 - i ∧
          s.2.2.1 = ∑ j ∈ Finset.range (i + 1), Rs.idx cy ((x4_rowStart order (k + 1) : ℤ) - 1 - i + j) * n ^ j ∧
          s.2.2.2 = ∑ j ∈ Finset.range (i + 1), Rs.idx cx ((x4_rowStart order (k + 1) : ℤ) - 1 - i + j) * e ^ j)
        (by simp)
        (by
          rintro i ⟨a, b, u, v⟩ hi ⟨p1, p2, p3, p4⟩
          dsimp only at p1 p2 p3 p4 ⊢
          subst p1 p2
          refine ⟨by push_cast; ring, by push_cast; ring, ?_, ?_⟩
          · exact x4_row_step order k i cy n u p3
          · exact x4_row_step order k i cx e v p4)
      rw [x4_row_done order k (by omega), x4_row_done order k (by omega)] at inner
      generalize hs : Id.run (forIn (Rs.rangeI ((k + 1 : ℕ) : ℤ) ((order : ℤ) + 1)).reverse _ _) = s at inner
      obtain ⟨q1, q2, q3, q4⟩ := inner
      have hk : (x4_rowStart order (k + 1) : ℤ) - 1 - (order - k : ℕ) = x4_rowStart order k := by rw [x4_rowStart_succ]; push_cast; omega
      refine ⟨(s.1, s.2.1, e * N + s.2.2.1, n * E + s.2.2.2, ((k + 1 : ℕ) : ℤ) - 1), ?_,
        ⟨k, by omega, by omega, by dsimp only; rw [q1, hk], by dsimp only; rw [q2, hk], by push_cast; ring, ?_, ?_⟩,
        by dsimp only; omega⟩
      · rw [← hs]; rfl
      · dsimp only; rw [q3, h6]; exact x4_horner_step (x4_row order cy n) order k (by omega) e
      · dsimp only; rw [q4, h7]; exact x4_horner_step (x4_row order cx e) order k (by omega) n
    · left
      obtain rfl : k = m := by omega
      exact ⟨_, by rw [ite_eq_left hc]; rfl, by rw [h6, h7]⟩

theorem x4_secant (order : ℕ) (h1 : 1 ≤ order) (ho : order ≤ 1000) (cx cy : Array ℝ) (e n : ℝ) :
    double_real_eval (order : ℤ) cx cy e n 0 =
      (Rs.idx cx 0 + e * single_real_eval (order : ℤ) cx e 1 + n * (double_real_eval (order : ℤ) cx cy e n 1).1,
        Rs.idx cy 0 + n * single_real_eval (order : ℤ) cy n 1 + e * (double_real_eval (order : ℤ) cx cy e n 1).2) := by
  have a0 := x4_double_real_eval order 0 (by omega) ho cx cy e n
  have a1 := x4_double_real_eval order 1 h1 ho cx cy e n
  have b1 := x4_single_real_eval order 1 h1 (by omega) cx e
  have b2 := x4_single_real_eval order 1 h1 (by omega) cy n
  norm_cast at a0 a1 b1 b2
  rw [a0, a1, b1, b2]
  have split : ∀ (c : Array ℝ) (s t : ℝ), ∑ k ∈ Finset.range (order + 1 - 0), x4_row order c s (0 + k) * t ^ k =
      Rs.idx c 0 + s * (∑ j ∈ Finset.range (order + 1 - 1), Rs.idx c ((1 + j : ℕ) : ℤ) * s ^ j) +
        t * ∑ k ∈ Finset.range (order + 1 - 1), x4_row order c s (1 + k) * t ^ k := by
    intro c s t
    have r0 := x4_horner_step (fun j => Rs.idx c (j : ℤ)) order 0 (by omega) s
    have r1 := x4_horner_step (x4_row order c s) order 0 (by omega) t
    simp only [Nat.zero_add] at r0 r1 ⊢
    rw [← r1, add_comm]
    have : x4_row order c s 0 = ∑ j ∈ Finset.range (order + 1 - 0), Rs.idx c (j : ℤ) * s ^ j := by simp [x4_row, x4_rowStart]
    rw [this, ← r0]
    push_cast
    ring
  rw [split cx e n, split cy n e]


/-- The slope along the own axis of a polynomial of the file: `c₁ + c₂ t + c₃ t² + ...` over the terms without the other variable. -/
noncomputable def x4_own (order : ℕ) (c : Array ℝ) (t : ℝ) : ℝ := ∑ j ∈ Finset.range order, Rs.idx c (1 + j : ℤ) * t ^ j

/-- The slope along the other axis: the terms that hold the other variable `s`, divided by it. -/
noncomputable def x4_cross (order : ℕ) (c : Array ℝ) (t s : ℝ) : ℝ := ∑ k ∈ Finset.range order, x4_row order c t (1 + k) * s ^ k

/-- How fast the two slopes may change at a distance `R` of the origin at most: over every term of degree `d` of the polynomial, `(d - 1) |c| R^(d-2)`. -/
noncomputable def x4_bend (order : ℕ) (c : Array ℝ) (R : ℝ) : ℝ :=
  ∑ j ∈ Finset.range order, |Rs.idx c (1 + j : ℤ)| * (j * R ^ (j - 1)) +
    ∑ k ∈ Finset.range order, ∑ i ∈ Finset.range (order + 1 - (1 + k)), |Rs.idx c (x4_rowStart order (1 + k) + i : ℤ)| * (((i + k : ℕ) : ℝ) * R ^ (i + k - 1))

theorem x4_pow_lip (R d : ℝ) (R0 : 0 ≤ R) (x y : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ R) (hd : |x - y| ≤ d) (j : ℕ) : |x ^ j - y ^ j| ≤ j * R ^ (j - 1) * d := by
  have d0 : 0 ≤ d := (abs_nonneg _).trans hd
  induction j with
  | zero => simp
  | succ j ih =>
    have e : x ^ (j + 1) - y ^ (j + 1) = x * (x ^ j - y ^ j) + (x - y) * y ^ j := by ring
    have p : |y ^ j| ≤ R ^ j := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy j
    have q : R * (j * R ^ (j - 1) * d) = j * R ^ j * d := by
      cases j with
      | zero => simp
      | succ j => rw [Nat.add_sub_cancel, pow_succ]; ring
    calc |x ^ (j + 1) - y ^ (j + 1)| ≤ |x| * |x ^ j - y ^ j| + |x - y| * |y ^ j| := by rw [e]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ R * (j * R ^ (j - 1) * d) + d * R ^ j := add_le_add (mul_le_mul hx ih (abs_nonneg _) R0) (mul_le_mul hd p (abs_nonneg _) d0)
      _ = ((j + 1 : ℕ) : ℝ) * R ^ (j + 1 - 1) * d := by rw [q, Nat.add_sub_cancel]; push_cast; ring

theorem x4_term_lip (R d : ℝ) (R0 : 0 ≤ R) (t t' s s' : ℝ) (ht : |t| ≤ R) (ht' : |t'| ≤ R) (hs : |s| ≤ R) (hs' : |s'| ≤ R) (h1 : |t - t'| ≤ d) (h2 : |s - s'| ≤ d) (i k : ℕ) :
    |t ^ i * s ^ k - t' ^ i * s' ^ k| ≤ ((i + k : ℕ) : ℝ) * R ^ (i + k - 1) * d := by
  have d0 : 0 ≤ d := (abs_nonneg _).trans h1
  have e : t ^ i * s ^ k - t' ^ i * s' ^ k = t ^ i * (s ^ k - s' ^ k) + (t ^ i - t' ^ i) * s' ^ k := by ring
  have p : |t ^ i| ≤ R ^ i := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ht i
  have q : |s' ^ k| ≤ R ^ k := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hs' k
  have a := x4_pow_lip R d R0 s s' hs hs' h2 k
  have b := x4_pow_lip R d R0 t t' ht ht' h1 i
  calc _ ≤ |t ^ i| * |s ^ k - s' ^ k| + |t ^ i - t' ^ i| * |s' ^ k| := by rw [e]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ R ^ i * (k * R ^ (k - 1) * d) + i * R ^ (i - 1) * d * R ^ k := add_le_add (mul_le_mul p a (abs_nonneg _) (by positivity)) (mul_le_mul b q (abs_nonneg _) (by positivity))
    _ = _ := by
      rcases i with _ | i <;> rcases k with _ | k
      · simp
      · simp
      · simp
      · rw [Nat.add_sub_cancel, Nat.add_sub_cancel, show i + 1 + (k + 1) - 1 = i + k + 1 by omega]; push_cast; ring

theorem x4_slopes_lip (order : ℕ) (c : Array ℝ) (R d : ℝ) (R0 : 0 ≤ R) (t t' s s' : ℝ) (ht : |t| ≤ R) (ht' : |t'| ≤ R) (hs : |s| ≤ R) (hs' : |s'| ≤ R) (h1 : |t - t'| ≤ d) (h2 : |s - s'| ≤ d) :
    |x4_own order c t - x4_own order c t'| + |x4_cross order c t s - x4_cross order c t' s'| ≤ x4_bend order c R * d := by
  unfold x4_bend
  rw [add_mul]
  refine add_le_add ?_ ?_
  · unfold x4_own
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (x4_pow_lip R d R0 t t' ht ht' h1 j) (abs_nonneg _)
  · unfold x4_cross x4_row
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    push_cast
    rw [mul_assoc, mul_assoc, ← mul_sub, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := x4_term_lip R d R0 t t' s s' ht ht' hs hs' h1 h2 i k
    push_cast at this
    exact this

theorem x4_zero (order : ℕ) (h1 : 1 ≤ order) (c : Array ℝ) : x4_own order c 0 = Rs.idx c 1 ∧ x4_cross order c 0 0 = Rs.idx c (order + 1 : ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ n, order = n + 1 := ⟨order - 1, by omega⟩
  constructor
  · unfold x4_own; rw [Finset.sum_range_succ']; simp
  · unfold x4_cross x4_row
    rw [Finset.sum_range_succ', show n + 1 + 1 - (1 + 0) = n + 1 by omega, Finset.sum_range_succ']
    simp [x4_rowStart]

theorem x4_cramer (a b c d E N x y : ℝ) (h : a * d - b * c ≠ 0) :
    a * (1 / (a * d - b * c) * (d * E - b * N) - x) + b * (1 / (a * d - b * c) * (a * N - c * E) - y) = E - a * x - b * y ∧
      c * (1 / (a * d - b * c) * (d * E - b * N) - x) + d * (1 / (a * d - b * c) * (a * N - c * E) - y) = N - c * x - d * y := by
  constructor
  · have : a * (1 / (a * d - b * c) * (d * E - b * N) - x) + b * (1 / (a * d - b * c) * (a * N - c * E) - y) = (a * d - b * c) / (a * d - b * c) * E - a * x - b * y := by ring
    rw [this, div_self h, one_mul]
  · have : c * (1 / (a * d - b * c) * (d * E - b * N) - x) + d * (1 / (a * d - b * c) * (a * N - c * E) - y) = (a * d - b * c) / (a * d - b * c) * N - c * x - d * y := by ring
    rw [this, div_self h, one_mul]

/-- Two lines of a linear system where each output follows its own unknown first: the unknowns are bounded by the outputs, and the determinant is not zero. -/
theorem x4_system (a b c d m u v K : ℝ) (m0 : 0 < m) (h1 : m ≤ |a| - |b|) (h2 : m ≤ |d| - |c|) (k1 : |a * u + b * v| ≤ m * K) (k2 : |c * u + d * v| ≤ m * K) :
    a * d - b * c ≠ 0 ∧ |u| ≤ K ∧ |v| ≤ K := by
  constructor
  · intro z
    have e : |a| * |d| = |b| * |c| := by rw [← abs_mul, ← abs_mul]; congr 1; linarith
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
  · have p := abs_sub_abs_le_abs_sub (a * u) (-(b * v))
    have q := abs_sub_abs_le_abs_sub (d * v) (-(c * u))
    rw [abs_neg, sub_neg_eq_add, abs_mul, abs_mul] at p q
    rw [add_comm] at k2
    have u0 := abs_nonneg u
    have v0 := abs_nonneg v
    have b0 := abs_nonneg b
    have c0 := abs_nonneg c
    rcases le_total |v| |u| with h | h
    · have : m * |u| ≤ m * K := by nlinarith [mul_le_mul_of_nonneg_left h b0, mul_le_mul_of_nonneg_right h1 u0]
      have := le_of_mul_le_mul_left this m0
      exact ⟨this, h.trans this⟩
    · have : m * |v| ≤ m * K := by nlinarith [mul_le_mul_of_nonneg_left h c0, mul_le_mul_of_nonneg_right h2 v0]
      have := le_of_mul_le_mul_left this m0
      exact ⟨h.trans this, this⟩

theorem x4_until {σ ε : Type} (f : ℕ → σ → Except ε (ForInStep σ)) (Inv : ℕ → σ → Prop) (Post : σ → Prop) (no : ∀ s, ¬ Inv 0 s)
    (step : ∀ n x s, Inv (n + 1) s → ∃ t, (f x s = .ok (.done t) ∧ Post t) ∨ (f x s = .ok (.yield t) ∧ Inv n t)) :
    ∀ (l : List ℕ) (n : ℕ) (s : σ), Inv n s → n ≤ l.length → ∃ t, forIn l s f = .ok t ∧ Post t := by
  intro l
  induction l with
  | nil => intro n s h le; obtain rfl : n = 0 := by simpa using le
           exact absurd h (no s)
  | cons a l ih =>
    intro n s h le
    rcases n with _ | n
    · exact absurd h (no s)
    · obtain ⟨t, ⟨e, p⟩ | ⟨e, p⟩⟩ := step n a s h
      · exact ⟨t, by rw [List.forIn_cons, e]; rfl, p⟩
      · obtain ⟨u, e', p'⟩ := ih n t p (by simpa using le)
        exact ⟨u, by rw [List.forIn_cons, e]; exact e', p'⟩

/-- Where the way back is sure to work, on the coefficients `u` and `v` of the file: degree 1 to 1000; in the square of half-side `2 r` around the origin, the easting follows the easting more than the northing, by
`m` at least, and the northing the northing; and the slopes change by at most `m / 2` over the length `r`. -/
structure X4Tame (order : ℕ) (u v : Array ℝ) (r m tol : ℝ) : Prop where
  degree : 1 ≤ order ∧ order ≤ 1000
  radius : 0 ≤ r
  away : 0 < m
  east : m ≤ |Rs.idx u 1| - |Rs.idx u (order + 1 : ℤ)| - x4_bend order u (2 * r) * (2 * r)
  north : m ≤ |Rs.idx v 1| - |Rs.idx v (order + 1 : ℤ)| - x4_bend order v (2 * r) * (2 * r)
  slow : x4_bend order u (2 * r) * r ≤ m / 2 ∧ x4_bend order v (2 * r) * r ≤ m / 2
  enough : r < tol * 2 ^ 30

/-- The unknowns that one round finds from the guess `(x, y)` and the outputs `(E, N)` counted from the constant terms. -/
noncomputable def x4_next (order : ℕ) (u v : Array ℝ) (E N : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (1 / (x4_own order u w.1 * x4_own order v w.2 - x4_cross order u w.1 w.2 * x4_cross order v w.2 w.1) * (x4_own order v w.2 * E - x4_cross order u w.1 w.2 * N),
    1 / (x4_own order u w.1 * x4_own order v w.2 - x4_cross order u w.1 w.2 * x4_cross order v w.2 w.1) * (x4_own order u w.1 * N - x4_cross order v w.2 w.1 * E))

theorem x4_half (order : ℕ) (u v : Array ℝ) (r m tol : ℝ) (G : X4Tame order u v r m tol) (p w : ℝ × ℝ) (p1 : |p.1| ≤ r) (p2 : |p.2| ≤ r) (d : ℝ) (dr : d ≤ r) (w1 : |w.1 - p.1| ≤ d) (w2 : |w.2 - p.2| ≤ d) (E N : ℝ)
    (hE : E = p.1 * x4_own order u p.1 + p.2 * x4_cross order u p.1 p.2) (hN : N = p.2 * x4_own order v p.2 + p.1 * x4_cross order v p.2 p.1) :
    |(x4_next order u v E N w).1 - p.1| ≤ d / 2 ∧ |(x4_next order u v E N w).2 - p.2| ≤ d / 2 := by
  have r0 := G.radius
  have R0 : 0 ≤ 2 * r := by linarith
  have q1 : |w.1| ≤ 2 * r := by have := abs_add_le (w.1 - p.1) p.1; rw [sub_add_cancel] at this; linarith
  have q2 : |w.2| ≤ 2 * r := by have := abs_add_le (w.2 - p.2) p.2; rw [sub_add_cancel] at this; linarith
  have d0 : 0 ≤ d := (abs_nonneg _).trans w1
  have strong : ∀ (c : Array ℝ) (t s : ℝ), |t| ≤ 2 * r → |s| ≤ 2 * r → m ≤ |Rs.idx c 1| - |Rs.idx c (order + 1 : ℤ)| - x4_bend order c (2 * r) * (2 * r) → m ≤ |x4_own order c t| - |x4_cross order c t s| := by
    intro c t s ht hs hm
    have l := x4_slopes_lip order c (2 * r) (2 * r) R0 t 0 s 0 ht (by simpa using R0) hs (by simpa using R0) (by simpa using ht) (by simpa using hs)
    rw [(x4_zero order G.degree.1 c).1, (x4_zero order G.degree.1 c).2] at l
    have a := abs_sub_abs_le_abs_sub (Rs.idx c 1) (x4_own order c t)
    have b := abs_sub_abs_le_abs_sub (x4_cross order c t s) (Rs.idx c (order + 1 : ℤ))
    rw [abs_sub_comm] at a
    linarith
  have s1 := strong u w.1 w.2 q1 q2 G.east
  have s2 := strong v w.2 w.1 q2 q1 G.north
  have push : ∀ (c : Array ℝ) (t t' s s' : ℝ), |t| ≤ 2 * r → |t'| ≤ r → |s| ≤ 2 * r → |s'| ≤ r → |t - t'| ≤ d → |s - s'| ≤ d → x4_bend order c (2 * r) * r ≤ m / 2 →
      |(x4_own order c t' - x4_own order c t) * t' + (x4_cross order c t' s' - x4_cross order c t s) * s'| ≤ m * (d / 2) := by
    intro c t t' s s' a b e f g h k
    have l := x4_slopes_lip order c (2 * r) d R0 t t' s s' a (by linarith) e (by linarith) g h
    rw [abs_sub_comm (x4_own order c t), abs_sub_comm (x4_cross order c t s)] at l
    have i := abs_add_le ((x4_own order c t' - x4_own order c t) * t') ((x4_cross order c t' s' - x4_cross order c t s) * s')
    rw [abs_mul, abs_mul] at i
    have j1 := mul_le_mul_of_nonneg_left b (abs_nonneg (x4_own order c t' - x4_own order c t))
    have j2 := mul_le_mul_of_nonneg_left f (abs_nonneg (x4_cross order c t' s' - x4_cross order c t s))
    have j3 := mul_le_mul_of_nonneg_right l r0
    have j4 := mul_le_mul_of_nonneg_right k d0
    linarith
  have k1 := push u w.1 p.1 w.2 p.2 q1 p1 q2 p2 w1 w2 G.slow.1
  have k2 := push v w.2 p.2 w.1 p.1 q2 p2 q1 p1 w2 w1 G.slow.2
  have det := (x4_system _ _ _ _ m 0 0 0 G.away s1 s2 (by simp) (by simp)).1
  have cr := x4_cramer _ _ _ _ E N p.1 p.2 det
  refine (x4_system (x4_own order u w.1) (x4_cross order u w.1 w.2) (x4_cross order v w.2 w.1) (x4_own order v w.2) m _ _ (d / 2) G.away s1 s2 ?_ ?_).2
  · refine le_of_eq_of_le (congrArg _ ?_) k1
    refine cr.1.trans ?_
    rw [hE]; ring
  · refine le_of_eq_of_le (congrArg _ ?_) k2
    refine cr.2.trans ?_
    rw [hN]; ring

/-- There and back through `horner` with two real polynomials of any degree up to 1000 and no polynomial for the way back: every point within `r` of the origin along the axes comes back to the tolerance of the file. -/
theorem x4_there_and_back (self : Horner ℝ) (c : RealCoefficients ℝ) (hc : self.poly.real = some c) (nc : self.poly.complex = none) (ninv : self.poly.has_inv = false) (order : ℕ) (ho : self.poly.order = order) (r m : ℝ)
    (G : X4Tame order c.fwd_u c.fwd_v r m self.poly.inverse_tolerance) (a : Gen.engine.Coord ℝ) (h1 : |a.x - self.poly.fwd_origin.1| ≤ r) (h2 : |a.y - self.poly.fwd_origin.2| ≤ r) (hr : r ≤ self.poly.range) :
    ∃ b, self.forward a = .ok b ∧ (|b.x| ≤ self.poly.range → |b.y| ≤ self.poly.range →
      ∃ d, self.inverse b = .ok d ∧ |d.x - a.x| ≤ self.poly.inverse_tolerance ∧ |d.y - a.y| ≤ self.poly.inverse_tolerance ∧ d.z = a.z ∧ d.t = a.t) := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ × ℝ, p = (a.x - self.poly.fwd_origin.1, a.y - self.poly.fwd_origin.2) := ⟨_, rfl⟩
  have p1 : |p.1| ≤ r := by rw [hp]; exact h1
  have p2 : |p.2| ≤ r := by rw [hp]; exact h2
  have o1 := G.degree.1
  have o2 := G.degree.2
  have single : ∀ (c : Array ℝ) (t : ℝ), single_real_eval (order : ℤ) c t 1 = x4_own order c t := by
    intro c t
    have := x4_single_real_eval order 1 o1 (by omega) c t
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  have double : ∀ (cx cy : Array ℝ) (e n : ℝ), double_real_eval (order : ℤ) cx cy e n 1 = (x4_cross order cx e n, x4_cross order cy n e) := by
    intro cx cy e n
    have := x4_double_real_eval order 1 o1 o2 cx cy e n
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  have val := x4_secant order o1 o2 c.fwd_u c.fwd_v p.1 p.2
  simp only [single, double] at val
  obtain ⟨E, hE⟩ : ∃ E, E = p.1 * x4_own order c.fwd_u p.1 + p.2 * x4_cross order c.fwd_u p.1 p.2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = p.2 * x4_own order c.fwd_v p.2 + p.1 * x4_cross order c.fwd_v p.2 p.1 := ⟨_, rfl⟩
  rw [add_assoc, add_assoc, ← hE, ← hN] at val
  have range : ∀ n e : ℝ, |n| ≤ self.poly.range → |e| ≤ self.poly.range → self.poly.in_range n e = .ok () := by
    intro n e i j
    unfold Polynomials.in_range
    simp only [num_abs, gt_iff_lt, num_lt]
    rw [if_neg (by push_neg; exact ⟨i, j⟩)]
  refine ⟨⟨Rs.idx c.fwd_u 0 + E, Rs.idx c.fwd_v 0 + N, a.z, a.t⟩, ?_, ?_⟩
  · unfold Horner.forward Polynomials.direct
    simp only [num_isFinite, not_true, or_self, if_false, if_true, nc, num_sub, hc, ho]
    rw [range _ _ (h2.trans hr) (h1.trans hr), show a.x - self.poly.fwd_origin.1 = p.1 by rw [hp], show a.y - self.poly.fwd_origin.2 = p.2 by rw [hp], val]
    rfl
  · intro b1 b2
    dsimp only at b1 b2
    have tol0 : 0 < self.poly.inverse_tolerance := by
      have := lt_of_le_of_lt G.radius G.enough
      linarith
    unfold Horner.inverse Polynomials.iterative_real
    simp only [num_isFinite, not_true, or_self, if_false, ninv, nc, Option.isSome_none, Bool.false_eq_true, hc, ho, Rs.okOr, range _ _ b2 b1, except_bind_ok, single, double, num_sub, num_mul, num_div, num_abs, num_lt,
      zero_lit, one_lit, add_sub_cancel_left]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    generalize hf : (fun (x : ℕ) (s : ℝ × ℝ × ℤ × Bool) => _) = f
    have half := x4_half order c.fwd_u c.fwd_v r m _ G p
    have run := x4_until f
      (fun n s => ((∃ l : ℤ, s = (s.1, s.2.1, l, true)) ∧ 1 ≤ n ∧ |s.1 - p.1| ≤ self.poly.inverse_tolerance ∧ |s.2.1 - p.2| ≤ self.poly.inverse_tolerance) ∨
        (s = (s.1, s.2.1, (n : ℤ) - 1, false) ∧ 2 ≤ n ∧ n ≤ 33 ∧ |s.1 - p.1| ≤ r / 2 ^ (33 - n) ∧ |s.2.1 - p.2| ≤ r / 2 ^ (33 - n)))
      (fun s => (∃ l : ℤ, s = (s.1, s.2.1, l, true)) ∧ |s.1 - p.1| ≤ self.poly.inverse_tolerance ∧ |s.2.1 - p.2| ≤ self.poly.inverse_tolerance)
      (fun s h => by rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> omega) (by
        rintro n x ⟨x0, y0, l, b⟩ (⟨⟨l', e⟩, n1, i, j⟩ | ⟨e, n1, n2, i, j⟩)
        · obtain ⟨rfl, rfl⟩ : l = l' ∧ b = true := by simpa using e
          refine ⟨(x0, y0, l, true), .inl ⟨?_, ⟨l, rfl⟩, i, j⟩⟩
          rw [← hf]
          simp only [not_true, and_false, not_false_eq_true, if_true]
          rfl
        · obtain ⟨rfl, rfl⟩ : l = ((n + 1 : ℕ) : ℤ) - 1 ∧ b = false := by simpa using e
          dsimp only at i j
          have d0 : 0 ≤ r / 2 ^ (33 - (n + 1)) := div_nonneg G.radius (by positivity)
          have dr : r / 2 ^ (33 - (n + 1)) ≤ r := div_le_self G.radius (one_le_pow₀ (by norm_num))
          obtain ⟨h1, h2⟩ := half (x0, y0) p1 p2 _ dr i j E N hE hN
          obtain ⟨w, hw⟩ : ∃ w, w = x4_next order c.fwd_u c.fwd_v E N (x0, y0) := ⟨_, rfl⟩
          rw [← hw] at h1 h2
          have go : f x (x0, y0, ((n + 1 : ℕ) : ℤ) - 1, false) = .ok (.yield (w.1, w.2, ((n + 1 : ℕ) : ℤ) - 1 - 1, decide (|w.1 - x0| < self.poly.inverse_tolerance) && decide (|w.2 - y0| < self.poly.inverse_tolerance))) := by
            rw [← hf, hw]
            dsimp only
            rw [if_neg (not_not.mpr ⟨by push_cast; omega, Bool.false_ne_true⟩)]
            rfl
          cases z : decide (|w.1 - x0| < self.poly.inverse_tolerance) && decide (|w.2 - y0| < self.poly.inverse_tolerance) with
          | true =>
            rw [z] at go
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at z
            have near := half (x0, y0) p1 p2 (max |x0 - p.1| |y0 - p.2|) (max_le (i.trans dr) (j.trans dr)) (le_max_left _ _) (le_max_right _ _) E N hE hN
            rw [← hw] at near
            have t1 := abs_sub_le x0 w.1 p.1
            have t2 := abs_sub_le y0 w.2 p.2
            rw [abs_sub_comm x0 w.1] at t1
            rw [abs_sub_comm y0 w.2] at t2
            have m1 : max |x0 - p.1| |y0 - p.2| ≤ self.poly.inverse_tolerance + max |x0 - p.1| |y0 - p.2| / 2 := max_le (by linarith [near.1, z.1]) (by linarith [near.2, z.2])
            refine ⟨_, .inr ⟨go, .inl ⟨⟨_, rfl⟩, by omega, ?_, ?_⟩⟩⟩
            · dsimp only; linarith [near.1]
            · dsimp only; linarith [near.2]
          | false =>
            rw [z] at go
            refine ⟨_, .inr ⟨go, .inr ⟨by push_cast; simp, ?_, by omega, ?_, ?_⟩⟩⟩
            · by_contra k
              obtain rfl : n = 1 := by omega
              have t1 := abs_sub_le w.1 p.1 x0
              have t2 := abs_sub_le w.2 p.2 y0
              rw [abs_sub_comm p.1] at t1
              rw [abs_sub_comm p.2] at t2
              have en := G.enough
              have : ¬ (|w.1 - x0| < self.poly.inverse_tolerance ∧ |w.2 - y0| < self.poly.inverse_tolerance) := by
                rw [← decide_eq_true_eq (p := |w.1 - x0| < _), ← decide_eq_true_eq (p := |w.2 - y0| < _), ← Bool.and_eq_true, z]; simp
              apply this
              norm_num at i j h1 h2 en
              constructor <;> linarith
            · dsimp only
              rw [show 33 - n = (33 - (n + 1)) + 1 by omega, pow_succ, ← div_div]; exact h1
            · dsimp only
              rw [show 33 - n = (33 - (n + 1)) + 1 by omega, pow_succ, ← div_div]; exact h2)
    obtain ⟨⟨x1, y1, l, b⟩, e, ⟨l', q⟩, i, j⟩ := run (List.range' 0 Rs.loopFuel) 33 (0, 0, 32, false) (.inr ⟨rfl, by omega, by omega, by simpa using p1, by simpa using p2⟩) (by simp [Rs.loopFuel])
    obtain ⟨rfl, rfl⟩ : l = l' ∧ b = true := by simpa using q
    refine ⟨⟨x1 + self.poly.fwd_origin.1, y1 + self.poly.fwd_origin.2, a.z, a.t⟩, ?_, ?_, ?_, rfl, rfl⟩
    · simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
      rw [e]
      simp only [except_bind_ok, not_true, if_false, num_add]
      rfl
    · dsimp only at i ⊢
      refine le_of_eq_of_le (congrArg _ ?_) i
      rw [hp]; ring
    · dsimp only at j ⊢
      refine le_of_eq_of_le (congrArg _ ?_) j
      rw [hp]; ring

end ProjModel.X4HornerReal

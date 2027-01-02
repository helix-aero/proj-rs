import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.tinshift.s00
import ProjModel.Gen.projections.models.horner.s00
import ProjModel.Gen.projections.models.horner.s01

/-! # Distance to a triangle side, complex division and the range check -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.models.tinshift

open LotC

/-- With `dist12` the squared length of the segment, `dist_segment` is the least squared distance from the point to the
points of the segment: it is reached, and no point of the segment is closer. -/
theorem dist_segment_is_min (x y x1 y1 x2 y2 : ℝ) (h : 0 < squared x1 y1 x2 y2) :
    (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ dist_segment x y x1 y1 x2 y2 (squared x1 y1 x2 y2) =
        squared x y (x1 + s * (x2 - x1)) (y1 + s * (y2 - y1))) ∧
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → dist_segment x y x1 y1 x2 y2 (squared x1 y1 x2 y2) ≤
        squared x y (x1 + s * (x2 - x1)) (y1 + s * (y2 - y1)) := by
  have zero : (0.0 : ℝ) = 0 := by norm_num
  have one : (1.0 : ℝ) = 1 := by norm_num
  unfold dist_segment
  simp only [num_mul, num_div, num_add, num_sub, zero, one]
  set L := squared x1 y1 x2 y2 with hL
  set t := ((x - x1) * (x2 - x1) + (y - y1) * (y2 - y1)) / L with ht
  have sq : ∀ a b c d : ℝ, squared a b c d = (a - c) * (a - c) + (b - d) * (b - d) := fun _ _ _ _ => rfl
  have len : L = (x2 - x1) * (x2 - x1) + (y2 - y1) * (y2 - y1) := by rw [hL, sq]; ring
  have dot : (x - x1) * (x2 - x1) + (y - y1) * (y2 - y1) = t * L := by
    rw [ht, div_mul_cancel₀ _ h.ne']
  have along : ∀ s : ℝ, squared x y (x1 + s * (x2 - x1)) (y1 + s * (y2 - y1)) =
      squared x y x1 y1 + L * ((s - t) * (s - t) - t * t) := by
    intro s
    rw [sq, sq]
    linear_combination (-2 * s) * dot - (s * s) * len
  have at0 : squared x y x1 y1 = squared x y (x1 + 0 * (x2 - x1)) (y1 + 0 * (y2 - y1)) := by simp
  have at1 : squared x y x2 y2 = squared x y (x1 + 1 * (x2 - x1)) (y1 + 1 * (y2 - y1)) := by
    congr 1 <;> ring
  by_cases a : t ≤ 0
  · rw [ite_eq_left a]
    refine ⟨⟨0, le_rfl, zero_le_one, at0⟩, fun s s0 s1 => ?_⟩
    rw [along s]
    have : 0 ≤ (s - t) * (s - t) - t * t := by nlinarith [mul_nonneg s0 (neg_nonneg.mpr a)]
    nlinarith [mul_nonneg h.le this]
  rw [ite_eq_right a]
  by_cases b : t ≥ 1
  · rw [ite_eq_left b]
    refine ⟨⟨1, zero_le_one, le_rfl, at1⟩, fun s s0 s1 => ?_⟩
    rw [at1, along s, along 1]
    have : (1 - t) * (1 - t) ≤ (s - t) * (s - t) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr s1) (show 0 ≤ 2 * t - 1 - s by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left this h.le]
  · rw [ite_eq_right b]
    refine ⟨⟨t, (not_le.mp a).le, (not_le.mp b).le, rfl⟩, fun s _ _ => ?_⟩
    rw [along s, along t]
    have : (t - t) * (t - t) ≤ (s - t) * (s - t) := by simpa using mul_self_nonneg (s - t)
    nlinarith [mul_le_mul_of_nonneg_left this h.le]

end ProjModel.Gen.projections.models.tinshift

namespace ProjModel.Gen.projections.models.horner

open LotC

/-- `cdiv` divides complex numbers: multiplying its result by a non-zero divisor gives the dividend. -/
theorem cdiv_mul (a b : ℝ × ℝ) (h : b.1 * b.1 + b.2 * b.2 ≠ 0) :
    (cdiv a b).1 * b.1 - (cdiv a b).2 * b.2 = a.1 ∧ (cdiv a b).1 * b.2 + (cdiv a b).2 * b.1 = a.2 := by
  unfold cdiv
  simp only [num_mul, num_div, num_add, num_sub]
  have h2 : b.1 ^ 2 + b.2 ^ 2 ≠ 0 := by simpa [sq] using h
  have h3 : b.2 ^ 2 + b.1 ^ 2 ≠ 0 := by rwa [add_comm]
  constructor <;> field_simp <;> ring

/-- The range check accepts exactly the offsets whose two parts are within `+range`. -/
theorem Polynomials.in_range_iff (self : Polynomials ℝ) (n e : ℝ) :
    self.in_range n e = .ok () ↔ |n| ≤ self.range ∧ |e| ≤ self.range := by
  have ab : ∀ x : ℝ, (Num.abs x : ℝ) = |x| := fun _ => rfl
  unfold Polynomials.in_range
  simp only [ab]
  split_ifs with c
  · simp only [reduceCtorEq, false_iff, not_and, not_le]
    intro h
    rcases c with c | c
    · exact absurd h (not_le.mpr c)
    · exact c
  · simp only [true_iff]
    exact ⟨not_lt.mp (fun h => c (.inl h)), not_lt.mp (fun h => c (.inr h))⟩

end ProjModel.Gen.projections.models.horner

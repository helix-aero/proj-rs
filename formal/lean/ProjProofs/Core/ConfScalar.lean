import ProjProofs.LemmasA
import ProjProofs.LemmasB
import ProjModel.Gen.fmath
import ProjModel.Gen.projmath

/-! # The guarded arcsine, arccosine and square root, and the fast `asinh` -/

namespace ProjModel.Gen

open Real LemmasB

set_option linter.all false

/-- `asqrt` is the square root: a negative argument gives 0, as the real square root does. -/
theorem projmath.asqrt_eq_sqrt (v : ℝ) : projmath.asqrt v = √v := by
  unfold projmath.asqrt
  num_goal
  split
  · rename_i h
    rw [sqrt_eq_zero_of_nonpos h]
  · rfl

/-- `aasin` refuses exactly the values beyond the tolerance. -/
theorem projmath.aasin_refusal (v : ℝ) :
    projmath.aasin v = .error () ↔ (projmath.ONE_TOL : ℝ) < |v| ∧ 1 ≤ |v| := by
  unfold projmath.aasin
  num_goal
  have one : (1.0 : ℝ) = 1 := by norm_num
  by_cases h1 : (1 : ℝ) ≤ |v|
  · simp only [one, if_pos h1, h1, and_true]
    by_cases h : (projmath.ONE_TOL : ℝ) < |v|
    · simp only [if_pos h, iff_true_intro h, iff_true]
      rfl
    · simp only [if_neg h, iff_false_intro h, iff_false]
      split <;> intro k <;> cases k
  · simp only [one, if_neg h1, h1, and_false, iff_false]
    intro k; cases k

/-- When `aacos` accepts, its result is an angle in `[0, π]`. -/
theorem projmath.aacos_range (v r : ℝ) (ok : projmath.aacos v = .ok r) : 0 ≤ r ∧ r ≤ π := by
  unfold projmath.aacos at ok
  num_at ok
  split at ok
  · split at ok
    · cases ok
    · split at ok <;> cases ok
      · exact ⟨pi_pos.le, le_rfl⟩
      · exact ⟨le_rfl, pi_pos.le⟩
  · cases ok
    exact ⟨arccos_nonneg v, arccos_le_pi v⟩

/-- The six auxiliary latitudes have six different indices, all below 6: the table of series is read at a distinct
place for each. -/
theorem projmath.AuxLat.index_injective (a b : projmath.AuxLat) :
    (0 ≤ (projmath.AuxLat.index (α := ℝ) a) ∧ projmath.AuxLat.index (α := ℝ) a < 6) ∧
      (projmath.AuxLat.index (α := ℝ) a = projmath.AuxLat.index (α := ℝ) b → a = b) := by
  cases a <;> cases b <;> simp [projmath.AuxLat.index]

/-- The series branch of the fast `asinh` is odd, like the function it replaces. -/
theorem fmath.asinh_odd (x : ℝ) : fmath.asinh (-x) = -fmath.asinh x := by
  unfold fmath.asinh
  num_goal
  rw [abs_neg]
  split
  · simp only [neg_mul_neg]
    ring
  · exact arsinh_neg x

end ProjModel.Gen

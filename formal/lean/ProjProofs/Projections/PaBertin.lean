import ProjProofs.Reals
import ProjModel.Gen.projections.sphere_ops.s01
import ProjModel.Gen.projections.sphere2.s01
import ProjModel.Gen.projections.sphere2.s02

/-!
# Bertin 1953: always answered, inside a box; the fixed Mollweide of `sphere2`
-/

namespace ProjModel.PaBert

open Real

section ops
variable (a b : ℝ)
theorem nadd : @HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Num.toAdd) a b = a + b := rfl
theorem nsub : @HSub.hSub ℝ ℝ ℝ (@instHSub ℝ Num.toSub) a b = a - b := rfl
theorem nmul : @HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Num.toMul) a b = a * b := rfl
theorem ndiv : @HDiv.hDiv ℝ ℝ ℝ (@instHDiv ℝ Num.toDiv) a b = a / b := rfl
theorem nneg : @Neg.neg ℝ Num.toNeg a = -a := rfl
theorem nlt : @LT.lt ℝ Num.toLT a b = (a < b) := rfl
theorem nle : @LE.le ℝ Num.toLE a b = (a ≤ b) := rfl
theorem ngt : @GT.gt ℝ Num.toLT a b = (b < a) := rfl
theorem nge : @GE.ge ℝ Num.toLE a b = (b ≤ a) := rfl
theorem lit0 : (0.0 : ℝ) = 0 := by norm_num
theorem lit1 : (1.0 : ℝ) = 1 := by norm_num
theorem lit2 : (2.0 : ℝ) = 2 := by norm_num
theorem lit05 : (0.5 : ℝ) = 1 / 2 := by norm_num
end ops

theorem fracPi4_real : (Rs.fracPi4 : ℝ) = π / 4 := by
  show π / (4.0 : ℝ) = π / 4
  norm_num

/-- Reads the generated term over `ℝ`. -/
macro "pa_bert" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub,
    nmul, ndiv, nneg, nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit05, num_eq, num_ofInt, num_pi, num_sqrt,
    num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_hypot, num_abs, num_powf, num_powi, num_copysign, fracPi2_real,
    fracPi4_real, not_true_eq_false, not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and,
    and_true, ite_false, ite_true] $[$loc]?)


/-- The Hammer point with `W = 1` is in the disk of radius 2. -/
theorem hammer_disk (l p : ℝ) :
    (√(2 / (1 + cos p * cos (l / 2))) * cos p * sin (l / 2)) ^ 2 + (√(2 / (1 + cos p * cos (l / 2))) * sin p) ^ 2 ≤ 4 := by
  have hq : (cos p * cos (l / 2)) ^ 2 ≤ 1 := by
    rw [mul_pow]
    nlinarith [cos_sq_le_one p, cos_sq_le_one (l / 2), sq_nonneg (cos p), sq_nonneg (cos (l / 2))]
  have h1 : -1 ≤ cos p * cos (l / 2) := (abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by rwa [← sq]))).1
  have hr : 0 ≤ 2 / (1 + cos p * cos (l / 2)) := div_nonneg zero_le_two (by linarith)
  have e : (√(2 / (1 + cos p * cos (l / 2))) * cos p * sin (l / 2)) ^ 2 +
      (√(2 / (1 + cos p * cos (l / 2))) * sin p) ^ 2 =
      2 / (1 + cos p * cos (l / 2)) * (1 - (cos p * cos (l / 2)) ^ 2) := by
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt hr, sin_sq (l / 2), sin_sq p]
    ring
  rw [e]
  rcases h1.eq_or_lt with h | h
  · rw [← h]; norm_num
  · have h0 : 1 + cos p * cos (l / 2) ≠ 0 := by linarith
    rw [show 2 / (1 + cos p * cos (l / 2)) * (1 - (cos p * cos (l / 2)) ^ 2) = 2 * (1 - cos p * cos (l / 2)) by
      field_simp; ring]
    linarith

/-- The two corrections of Bertin keep the point in the box. -/
theorem in_box {X Y D : ℝ} (h : X ^ 2 + Y ^ 2 ≤ 4) (h0 : 0 ≤ D) (h1 : D ≤ 1 / 6) :
    |1.68 * X| ≤ 3.92 ∧ |1.68 * X * (1 + D)| ≤ 3.92 ∧ |Y| ≤ 4.51 ∧
      |Y * (1 + D / 1.5 * (1.68 * X) * (1.68 * X))| ≤ 4.51 := by
  have hx : |X| ≤ 2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg Y]) zero_le_two
  have hy : |Y| ≤ 2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg X]) zero_le_two
  have hx0 := abs_nonneg X
  have hy0 := abs_nonneg Y
  have hs : X ^ 2 ≤ 4 := by nlinarith [sq_nonneg Y]
  have hDs : D * X ^ 2 ≤ 1 / 6 * 4 := mul_le_mul h1 hs (sq_nonneg _) (by norm_num)
  have hD0 : 0 ≤ D * X ^ 2 := by positivity
  refine ⟨?_, ?_, by linarith, ?_⟩
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1.68)]; linarith
  · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1.68), abs_of_nonneg (by linarith : 0 ≤ 1 + D)]
    nlinarith
  · have e : 1 + D / 1.5 * (1.68 * X) * (1.68 * X) = 1 + 1.8816 * (D * X ^ 2) := by ring
    rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + 1.8816 * (D * X ^ 2))]
    nlinarith

theorem in_box_as_written (l p : ℝ) :
    let q := √(2 / (1 + cos p * cos (l / 2)))
    |1.68 * q * cos p * sin (l / 2)| ≤ 3.92 ∧
      |1.68 * q * cos p * sin (l / 2) * (1 + (1 - cos (l * p)) / 12.0)| ≤ 3.92 ∧ |q * sin p| ≤ 4.51 ∧
      |q * sin p * (1 + (1 - cos (l * p)) / 12.0 / 1.5 * (1.68 * q * cos p * sin (l / 2)) *
        (1.68 * q * cos p * sin (l / 2)))| ≤ 4.51 := by
  intro q
  have hD := cos_le_one (l * p)
  have hD' := neg_one_le_cos (l * p)
  have := in_box (D := (1 - cos (l * p)) / 12.0) (hammer_disk l p) (div_nonneg (by linarith) (by norm_num))
    (by rw [div_le_iff₀ (by norm_num)]; linarith)
  rwa [show 1.68 * (√(2 / (1 + cos p * cos (l / 2))) * cos p * sin (l / 2)) = 1.68 * q * cos p * sin (l / 2) by
    simp only [q]; ring] at this

theorem add_sin_le {u : ℝ} (h : |u| ≤ π) : |u + sin u| ≤ π := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have a := sin_le (by linarith : 0 ≤ π - u)
  have b := sin_le (by linarith : 0 ≤ u + π)
  rw [sin_pi_sub] at a
  rw [sin_add_pi] at b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ProjModel.PaBert

namespace ProjModel.Gen.projections.sphere_ops

open Real PaBert

/-- Bertin 1953 answers every place, whatever the rotation stored, inside the box `|x| ≤ 3.92`, `|y| ≤ 4.51`. -/
theorem Bertin1953.pa_box (s : Bertin1953 ℝ) (lam phi : ℝ) :
    ∃ x y, Bertin1953.forward s lam phi = .ok (x, y) ∧ |x| ≤ 3.92 ∧ |y| ≤ 4.51 := by
  unfold Bertin1953.forward
  pa_bert
  generalize adjlon_proj (α := ℝ) _ = l0
  generalize arcsin _ = p0
  split
  all_goals
    split <;> split <;> first
      | exact ⟨_, _, rfl, (in_box_as_written _ _).2.1, (in_box_as_written _ _).2.2.1⟩
      | exact ⟨_, _, rfl, (in_box_as_written _ _).1, (in_box_as_written _ _).2.2.2⟩
      | exact ⟨_, _, rfl, (in_box_as_written _ _).1, (in_box_as_written _ _).2.2.1⟩
      | (exfalso; linarith)

end ProjModel.Gen.projections.sphere_ops

namespace ProjModel.Gen.projections.sphere2

open Real PaBert

/-- `mollweide_inverse` undoes the Mollweide formulas of the sphere of radius 1: `x = 2√2/π lam cos t`, `y = √2 sin t`,
`2 t + sin 2 t = π sin phi`. -/
theorem mollweide_inverse_pa (x y lam phi : ℝ) (hy : |y| < √2) (hx : |lam| < π)
    (ok : mollweide_inverse x y = .ok (lam, phi)) :
    let t := arcsin (y / √2)
    √2 * sin t = y ∧ 2 * √2 / π * lam * cos t = x ∧ 2 * t + sin (2 * t) = π * sin phi ∧ |phi| ≤ π / 2 := by
  intro t
  unfold mollweide_inverse Moll.inverse asin_or projmath.aasin projmath.half_turn at ok
  pa_bert at ok
  have hs2 : 0 < √2 := by positivity
  have hpi := pi_pos
  have e1 : π / 2 + π / 2 + sin (π / 2 + π / 2) = π := by rw [add_halves, sin_pi, add_zero]
  have e2 : √(2 * π * sin (π / 2) / (π / 2 + π / 2 + sin (π / 2 + π / 2))) = √2 := by
    rw [e1, sin_pi_div_two, mul_one, mul_div_cancel_right₀ _ hpi.ne']
  rw [e2, e1, sin_pi_div_two, div_one] at ok
  have hv : |y / √2| < 1 := by rwa [abs_div, abs_of_pos hs2, div_lt_one hs2]
  obtain ⟨v1, v2⟩ := abs_lt.mp hv
  rw [ite_eq_right (not_le.mpr hv)] at ok
  simp only [Except.mapError] at ok
  rw [show arcsin (y / √2) = t from rfl] at ok
  have ht1 : -(π / 2) < t := neg_pi_div_two_lt_arcsin.mpr v1
  have ht2 : t < π / 2 := arcsin_lt_pi_div_two.mpr v2
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨ht1, ht2⟩
  have hst : √2 * sin t = y := by rw [sin_arcsin v1.le v2.le]; field_simp
  have hw : |t + t + sin (t + t)| ≤ π := add_sin_le (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hw1 : |(t + t + sin (t + t)) / π| ≤ 1 := by rwa [abs_div, abs_of_pos hpi, div_le_one hpi]
  by_cases H : |x / (2 * √2 / π * cos t)| ≤ π + 1.0e-9
  swap
  · simp only [H, ite_false] at ok
    cases ok
  simp only [H, ite_true] at ok
  have third : ∀ r : ℝ, (if 1 ≤ |(t + t + sin (t + t)) / π| then
      if projmath.ONE_TOL < |(t + t + sin (t + t)) / π| then Except.error ()
      else Except.ok (if (t + t + sin (t + t)) / π < 0 then -(π / 2) else π / 2)
      else Except.ok (arcsin ((t + t + sin (t + t)) / π)) : Except Unit ℝ) = .ok r →
      sin r = (t + t + sin (t + t)) / π ∧ |r| ≤ π / 2 := by
    intro r hr
    split at hr
    · next h1 =>
      have h2 := le_antisymm hw1 h1
      split at hr
      · cases hr
      split at hr <;> next h3 =>
        simp only [Except.ok.injEq] at hr
        subst hr
        first
          | (rw [abs_of_neg h3] at h2
             exact ⟨by rw [sin_neg, sin_pi_div_two]; linarith, by rw [abs_neg, abs_of_pos (by positivity)]⟩)
          | (rw [abs_of_nonneg (not_lt.mp h3)] at h2
             exact ⟨by rw [sin_pi_div_two, h2], by rw [abs_of_pos (by positivity)]⟩)
    · simp only [Except.ok.injEq] at hr
      subst hr
      exact ⟨sin_arcsin (abs_le.mp hw1).1 (abs_le.mp hw1).2, abs_le.mpr ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩⟩
  split at ok
  · cases ok
  next v hv =>
  split at hv
  · cases hv
  next v' hv' =>
  simp only [Except.ok.injEq, Prod.mk.injEq] at hv ok
  obtain ⟨o1, o2⟩ := ok
  obtain ⟨g1, g2⟩ := third v' hv'
  rw [← o2, ← hv]
  refine ⟨hst, ?_, by rw [g1, two_mul]; field_simp, g2⟩
  have hl : lam = x / (2 * √2 / π * cos t) := by
    rw [← o1] at hx ⊢
    obtain ⟨x1, x2⟩ := abs_lt.mp hx
    unfold Rs.clampF at x1 x2 ⊢
    split at x1
    · linarith
    · next n1 =>
      rw [ite_eq_right n1] at x2 ⊢
      split at x2
      · linarith
      · next n2 => rw [ite_eq_right n2]
  rw [hl]
  field_simp

end ProjModel.Gen.projections.sphere2

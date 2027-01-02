import ProjProofs.Reals
import ProjModel.Gen.projections.nsper.s01

/-!
# The horizon circle of the spherical `nsper`
-/

namespace ProjModel.PaHor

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
macro "pa_hor" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub,
    nmul, ndiv, nneg, nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit05, num_eq, num_ofInt, num_pi, num_sqrt,
    num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_hypot, num_abs, num_powf, num_powi, num_copysign, fracPi2_real,
    fracPi4_real, not_true_eq_false, not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and,
    and_true, ite_false, ite_true] $[$loc]?)


/-- A direction at the angle `z` of the origin, `c = cos z`, drawn from the height `p - 1`, is inside the horizon circle. -/
theorem in_horizon {p c X Y : ℝ} (hp : 1 < p) (hc : c ≤ 1) (h : X ^ 2 + Y ^ 2 = 1 - c ^ 2) :
    (((p - 1) / (p - c)) * X) ^ 2 + (((p - 1) / (p - c)) * Y) ^ 2 ≤ (p - 1) / (p + 1) := by
  have h1 : 0 < p - c := by linarith
  rw [mul_pow, mul_pow, ← mul_add, h, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by linarith)]
  have : 0 ≤ (p - 1) * (p * c - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

end ProjModel.PaHor

namespace ProjModel.Gen.projections.nsper

open Real PaHor

/-- The forward of the untilted view from the height `h = p - 1` is refused exactly when the place is under the horizon,
`cos z < 1 / p`, and each point it draws is inside the horizon circle, `r² ≤ h / (h + 2)`. -/
theorem NsPer.pa_forward_horizon (s : NsPer ℝ) (ht : s.tilt = false) (hp : 1 < s.p) (hn : s.pn1 = s.p - 1)
    (hb : s.sinph0 ^ 2 + s.cosph0 ^ 2 = 1) (lam phi : ℝ) :
    let c := match s.mode with
      | .Oblique => s.sinph0 * sin phi + s.cosph0 * cos phi * cos lam
      | .Equator => cos phi * cos lam
      | .South => -sin phi
      | .North => sin phi
    (NsPer.forward s lam phi = .error .OutsideDomain ↔ c < s.rp) ∧
      ∀ x y, NsPer.forward s lam phi = .ok (x, y) → x ^ 2 + y ^ 2 ≤ (s.p - 1) / (s.p + 1) := by
  have e1 := sin_sq_add_cos_sq phi
  have e2 := sin_sq_add_cos_sq lam
  intro c
  have hc : c ^ 2 ≤ 1 := by
    simp only [c]
    split
    · have : (s.sinph0 * sin phi + s.cosph0 * cos phi * cos lam) ^ 2 + (cos phi * sin lam) ^ 2 +
          (s.cosph0 * sin phi - s.sinph0 * cos phi * cos lam) ^ 2 = 1 := by
        linear_combination (sin phi ^ 2 + (cos phi * cos lam) ^ 2) * hb + cos phi ^ 2 * e2 + e1
      nlinarith [sq_nonneg (cos phi * sin lam), sq_nonneg (s.cosph0 * sin phi - s.sinph0 * cos phi * cos lam)]
    · nlinarith [sq_nonneg (cos phi * sin lam), sq_nonneg (sin phi)]
    · nlinarith [sq_nonneg (cos phi)]
    · nlinarith [sq_nonneg (cos phi)]
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg (c - 1)]
  unfold NsPer.forward
  pa_hor
  simp only [ht, Bool.false_eq_true, ite_false, hn]
  cases hm : s.mode <;> simp only [hm, c] at hc1 ⊢
  all_goals
    constructor
    · split
      · next h => exact ⟨fun _ => h, fun _ => rfl⟩
      · next h => exact ⟨fun h' => (by cases h'), fun h' => absurd h' h⟩
    · intro x y ok
      split at ok
      · cases ok
      simp only [Except.ok.injEq, Prod.mk.injEq] at ok
      obtain ⟨rfl, rfl⟩ := ok
      first
        | (rw [mul_assoc _ (cos phi) (sin lam)]
           exact in_horizon hp hc1 (by
             linear_combination (sin phi ^ 2 + (cos phi * cos lam) ^ 2) * hb + cos phi ^ 2 * e2 + e1))
        | (rw [mul_assoc _ (cos phi) (sin lam)]
           exact in_horizon hp hc1 (by linear_combination cos phi ^ 2 * e2 + e1))
        | (rw [mul_assoc _ (cos phi), mul_assoc _ (cos phi)]
           exact in_horizon hp hc1 (by linear_combination cos phi ^ 2 * e2 + e1))

/-- The inverse of the untilted view is refused exactly outside the circle `pfact r² ≤ 1`, the horizon. -/
theorem NsPer.pa_inverse_horizon (s : NsPer ℝ) (ht : s.tilt = false) (hf1 : s.pfact ≤ 1e20) (x y : ℝ) :
    NsPer.inverse s x y = .error .OutsideDomain ↔ 1 < s.pfact * (x ^ 2 + y ^ 2) := by
  have hE : (EPS10 : ℝ) = 1e-10 := by unfold EPS10; norm_num
  have h0 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  unfold NsPer.inverse
  pa_hor
  simp only [ht, Bool.false_eq_true, ite_false, hE, abs_of_nonneg (sqrt_nonneg _), mul_self_sqrt h0]
  by_cases h1 : √(x ^ 2 + y ^ 2) ≤ 1e-10
  · have h2 : x ^ 2 + y ^ 2 ≤ 1e-20 := by
      have := mul_self_le_mul_self (sqrt_nonneg _) h1
      rw [mul_self_sqrt h0] at this
      exact this.trans (by norm_num)
    simp only [h1, ite_true, reduceCtorEq, false_iff, not_lt]
    calc s.pfact * (x ^ 2 + y ^ 2) ≤ 1e20 * 1e-20 := mul_le_mul hf1 h2 h0 (by norm_num)
      _ = 1 := by norm_num
  simp only [h1, ite_false]
  have h3 : 1 - (x ^ 2 + y ^ 2) * s.pfact < 0 ↔ 1 < s.pfact * (x ^ 2 + y ^ 2) := by
    rw [sub_neg, mul_comm]
  by_cases h4 : 1 < s.pfact * (x ^ 2 + y ^ 2)
  · simp only [h3.mpr h4, h4, ite_true]
  · simp only [mt h3.mp h4, h4, ite_false]
    cases s.mode <;> simp

end ProjModel.Gen.projections.nsper

import ProjProofs.Reals
import ProjModel.Gen.projections.laea.s01

/-!
# Where the ellipsoidal inverse of `laea` answers: exactly the disk or the ellipse of the map
-/

namespace ProjModel.PaLaea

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
macro "pa_laea" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub,
    nmul, ndiv, nneg, nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit05, num_eq, num_ofInt, num_pi, num_sqrt,
    num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_hypot, num_abs, num_powf, num_powi, num_copysign, fracPi2_real,
    fracPi4_real, not_true_eq_false, not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and,
    and_true, ite_false, ite_true] $[$loc]?)


theorem on_sphere {a b s c t : ℝ} (h1 : s ^ 2 + c ^ 2 = 1) (h2 : a ^ 2 + b ^ 2 = 1) (ht : |t| ≤ 1) :
    |a * s + t * b * c| ≤ 1 := by
  refine abs_le_of_sq_le_sq ?_ zero_le_one
  have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  nlinarith [sq_nonneg (a * c * t - b * s), mul_nonneg (sub_nonneg.mpr ht2) (add_nonneg (sq_nonneg (a * c)) (sq_nonneg (b * c))),
    mul_nonneg (sub_nonneg.mpr ht2) (sq_nonneg (b * c)), sq_nonneg (b * s), sq_nonneg (a * c)]

theorem two_tests {ε α : Type} {A B : Prop} [Decidable A] [Decidable B] {a b : α} {e : ε} :
    ((if A then Except.ok a else if B then Except.error e else Except.ok b) = Except.error e) ↔ ¬A ∧ B := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

theorem three_tests {ε α : Type} {A B C : Prop} [Decidable A] [Decidable B] [Decidable C] {a b : α} {e : ε} :
    ((if A then Except.ok a else if B then Except.error e else if C then Except.error e else Except.ok b) =
      Except.error e) ↔ ¬A ∧ (B ∨ C) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC]

/-- The two radius tests of the code are one, and the last test never refuses. -/
theorem ellipse {r R t : ℝ} {C : Prop} (hR : 1e-10 < 2 * R) (h : r = √t)
    (hC : ¬ r < 1e-10 → ¬ 1 < 1 / 2 * r / R → ¬ C) :
    (¬ r < 1e-10 ∧ (1 < 1 / 2 * r / R ∨ C)) ↔ (2 * R) ^ 2 < t := by
  have hR0 : 0 < R := by have : (0 : ℝ) < 1e-10 := by norm_num
                         linarith
  have e1 : 1 < 1 / 2 * r / R ↔ 2 * R < r := by
    rw [lt_div_iff₀ hR0]
    constructor <;> intro _ <;> linarith
  have e2 : 2 * R < r ↔ (2 * R) ^ 2 < t := by rw [h, lt_sqrt (by linarith)]
  rw [← e2, ← e1]
  constructor
  · rintro ⟨a, b | c⟩
    · exact b
    · by_contra hn
      exact hC a hn c
  · intro b
    exact ⟨by rw [e1] at b; linarith, .inl b⟩

end ProjModel.PaLaea

namespace ProjModel.Gen.projections.laea

open Real PaLaea

/-- Polar modes: the inverse is refused exactly outside the disk of radius `√(2 qp)`, taken with a margin of 1e-10 `qp` on
the square of the radius. -/
theorem Laea.pa_polar_refused (s : Laea ℝ) (hm : s.mode = .North ∨ s.mode = .South) (hq : 0 < s.qp) (x y : ℝ) :
    Laea.inverse_ellipsoid s x y = .error .OutsideDomain ↔ (2 + 1e-10) * s.qp < x ^ 2 + y ^ 2 := by
  have hE : (EPS10 : ℝ) = 1e-10 := by unfold EPS10; norm_num
  unfold Laea.inverse_ellipsoid
  pa_laea
  have key : ∀ q : ℝ, 0 ≤ q → (1 + (1e-10 : ℝ) < |1 - q / s.qp| ↔ (2 + 1e-10) * s.qp < q) := fun q h0 => by
    have h1 : 0 ≤ q / s.qp := div_nonneg h0 hq.le
    rw [← lt_div_iff₀ hq, lt_abs]
    constructor
    · rintro (h | h) <;> linarith
    · intro h; right; linarith
  rcases hm with hm | hm <;> simp only [hm, reduceCtorEq, ite_true, ite_false, hE]
  · rw [show x * x + -y * -y = x ^ 2 + y ^ 2 by ring, two_tests, key _ (by positivity)]
    exact ⟨fun h => h.2, fun h => ⟨(lt_trans (by positivity) h).ne', h⟩⟩
  · rw [show x * x + y * y = x ^ 2 + y ^ 2 by ring, abs_neg, two_tests, key _ (by positivity)]
    exact ⟨fun h => h.2, fun h => ⟨(lt_trans (by positivity) h).ne', h⟩⟩

/-- Oblique and equatorial modes: the inverse is refused exactly outside the ellipse `(x / dd)² + (y dd)² ≤ (2 rq)²`. -/
theorem Laea.pa_ellipse_refused (s : Laea ℝ) (hm : s.mode = .Equator ∨ s.mode = .Oblique) (hr : 1e-10 < 2 * s.rq)
    (hb : s.sinb1 ^ 2 + s.cosb1 ^ 2 = 1) (x y : ℝ) :
    Laea.inverse_ellipsoid s x y = .error .OutsideDomain ↔ (2 * s.rq) ^ 2 < (x / s.dd) ^ 2 + (y * s.dd) ^ 2 := by
  have hE : (EPS10 : ℝ) = 1e-10 := by unfold EPS10; norm_num
  unfold Laea.inverse_ellipsoid
  pa_laea
  rcases hm with hm | hm <;> simp only [hm, reduceCtorEq, ite_true, ite_false, hE]
  all_goals
    have hy : |y * s.dd / √((x / s.dd) ^ 2 + (y * s.dd) ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_nonneg (sqrt_nonneg _)]
      exact div_le_one_of_le₀ (abs_le_sqrt (by nlinarith [sq_nonneg (x / s.dd)])) (sqrt_nonneg _)
    rw [three_tests, ellipse hr rfl fun _ _ => ?_]
    generalize 2 * arcsin (1 / 2 * √((x / s.dd) ^ 2 + (y * s.dd) ^ 2) / s.rq) = a
    generalize √((x / s.dd) ^ 2 + (y * s.dd) ^ 2) = r at *
    rw [not_lt]
  · rw [show y * s.dd * sin a / r = y * s.dd / r * sin a by ring, abs_mul]
    have := mul_le_mul hy (abs_sin_le_one a) (abs_nonneg _) zero_le_one
    linarith [(by norm_num : (0 : ℝ) < 1e-10)]
  · rw [show cos a * s.sinb1 + y * s.dd * sin a * s.cosb1 / r = cos a * s.sinb1 + y * s.dd / r * sin a * s.cosb1 by ring]
    have := on_sphere hb (cos_sq_add_sin_sq a) hy
    linarith [(by norm_num : (0 : ℝ) < 1e-10)]

end ProjModel.Gen.projections.laea

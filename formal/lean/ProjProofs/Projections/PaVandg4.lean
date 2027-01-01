import ProjProofs.Reals
import ProjModel.Gen.projections.more.s01
import ProjModel.Gen.projections.more.s02

/-!
# `vandg4`: the drawn point is where the meridian arc meets the parallel arc

Van der Grinten IV: the meridian is the arc through the two poles `(0, ±π/2)` and `(lam, 0)`, the parallel the arc through
`(0, phi)` centred on the central meridian at a height that depends on the latitude alone.
-/

namespace ProjModel.PaVdg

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
macro "pa_vdg" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub,
    nmul, ndiv, nneg, nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit05, num_eq, num_ofInt, num_pi, num_sqrt,
    num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_hypot, num_abs, num_powf, num_powi, num_copysign, fracPi2_real,
    fracPi4_real, not_true_eq_false, not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and,
    and_true, ite_false, ite_true] $[$loc]?)

/-- The two roots of the code: the abscissa is not negative and the point is on the two circles. -/
theorem circles_meet {D B C : ℝ} (hB : 0 < B) (hC : 0 < C) (hF : 1 + B ^ 2 + 2 * B * C < 2 * (B + C)) :
    let ft := (B + C) * (B + C) * (B * B + C * C * (D * D) - 1) +
      (1 - B * B) * (B * B * ((B + 3 * C) * (B + 3 * C) + 4 * (C * C)) + C * C * (12 * B * C + 4 * (C * C)))
    let X := (D * ((B + C) * (B + C) + C * C - 1) + 2 * √ft) / (4 * ((B + C) * (B + C)) + D * D)
    let Y := √(1 + D * |X| - X * X)
    0 ≤ X ∧ X ^ 2 + Y ^ 2 - D * X = 1 ∧ X ^ 2 + (Y - B) * (Y - B - 2 * C) = 0 := by
  intro ft X Y
  have hc : 0 < B + C := by linarith
  have hA : 0 < 4 * ((B + C) * (B + C)) + D * D := by nlinarith [mul_self_nonneg D, mul_pos hc hc]
  have hK : 0 < 1 + B ^ 2 + 2 * B * C := by positivity
  have hF' : 0 < 4 * (B + C) ^ 2 - (1 + B ^ 2 + 2 * B * C) ^ 2 := by nlinarith
  have h4 : 4 * ft = (D * ((B + C) * (B + C) + C * C - 1)) ^ 2 +
      (4 * ((B + C) * (B + C)) + D * D) * (4 * (B + C) ^ 2 - (1 + B ^ 2 + 2 * B * C) ^ 2) := by
    simp only [ft]
    ring
  have hft : 0 ≤ ft := by nlinarith [mul_pos hA hF', sq_nonneg (D * ((B + C) * (B + C) + C * C - 1))]
  have hS := sq_sqrt hft
  have hAX : (4 * ((B + C) * (B + C)) + D * D) * X = D * ((B + C) * (B + C) + C * C - 1) + 2 * √ft :=
    mul_div_cancel₀ _ hA.ne'
  have hX : 0 ≤ X := by
    refine div_nonneg ?_ hA.le
    have : |D * ((B + C) * (B + C) + C * C - 1)| ≤ 2 * √ft :=
      abs_le_of_sq_le_sq (by nlinarith [mul_pos hA hF']) (by positivity)
    linarith [neg_abs_le (D * ((B + C) * (B + C) + C * C - 1))]
  generalize √ft = S at *
  have hquad : (4 * ((B + C) * (B + C)) + D * D) * X ^ 2 - 2 * (D * ((B + C) * (B + C) + C * C - 1)) * X -
      (4 * (B + C) ^ 2 - (1 + B ^ 2 + 2 * B * C) ^ 2) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hA.ne'
    linear_combination ((4 * ((B + C) * (B + C)) + D * D) * X - D * ((B + C) * (B + C) + C * C - 1) + 2 * S) * hAX +
      4 * hS + h4
  have hrad : 4 * (B + C) ^ 2 * (1 + D * X - X * X) = (D * X + (1 + B ^ 2 + 2 * B * C)) ^ 2 := by
    linear_combination -hquad
  have hw : 0 ≤ D * X + (1 + B ^ 2 + 2 * B * C) := by
    by_contra h
    have hk : 0 < B ^ 2 + 2 * B * C := by positivity
    have h1 : 1 + D * X - X * X < 0 := by nlinarith [mul_self_nonneg X]
    nlinarith [mul_pos hc hc, sq_nonneg (D * X + (1 + B ^ 2 + 2 * B * C))]
  have hY : Y = (D * X + (1 + B ^ 2 + 2 * B * C)) / (2 * (B + C)) := by
    show √_ = _
    rw [abs_of_nonneg hX, show 1 + D * X - X * X = ((D * X + (1 + B ^ 2 + 2 * B * C)) / (2 * (B + C))) ^ 2 by
      rw [div_pow, ← hrad]; field_simp; ring, sqrt_sq (by positivity)]
  have hY2 : 2 * (B + C) * Y = D * X + (1 + B ^ 2 + 2 * B * C) := by rw [hY]; field_simp
  have hYY : Y ^ 2 = 1 + D * X - X * X := by
    rw [hY, div_pow, ← hrad]
    field_simp
    ring
  exact ⟨hX, by linear_combination hYY, by linear_combination hYY - hY2⟩

/-- The signed `dt` of the code is `2 lam / π - π / (2 lam)`. -/
theorem signed_dt {l : ℝ} (hl : 0 < l) :
    (if l - π / 2 < 0 then
      -√((2 / π * l + 1 / (2 / π * l)) * (2 / π * l + 1 / (2 / π * l)) - 4)
      else √((2 / π * l + 1 / (2 / π * l)) * (2 / π * l + 1 / (2 / π * l)) - 4)) = 2 / π * l - 1 / (2 / π * l) := by
  have hu : 0 < 2 / π * l := by positivity
  have h1 : l - π / 2 < 0 ↔ 2 / π * l < 1 := by
    rw [sub_neg, lt_div_iff₀ two_pos, div_mul_eq_mul_div, div_lt_one pi_pos, mul_comm]
  rw [show (2 / π * l + 1 / (2 / π * l)) * (2 / π * l + 1 / (2 / π * l)) - 4 = (2 / π * l - 1 / (2 / π * l)) ^ 2 by
    field_simp; ring, sqrt_sq_eq_abs]
  simp only [h1]
  generalize 2 / π * l = u at *
  split
  · next h =>
    have : 1 < 1 / u := by rw [lt_div_iff₀ hu]; linarith
    rw [abs_of_neg (by linarith), neg_neg]
  · next h =>
    have : 1 / u ≤ 1 := by rw [div_le_one hu]; linarith
    rw [abs_of_nonneg (by linarith)]

end ProjModel.PaVdg

namespace ProjModel.Gen.projections.more

open Real PaVdg

/-- `vandg4` north of the equator and east of the central meridian (1e-10 rad and more), at any longitude: always answered,
in the first quadrant, on the meridian circle through the poles `(0, ±π/2)` and `(lam, 0)`, and on a parallel circle that
passes through `(0, phi)` and whose diameter on the central meridian depends on the latitude alone. -/
theorem Vandg4.pa_arcs (lam phi : ℝ) (h1 : 1e-10 ≤ lam) (h3 : 1e-10 ≤ phi) (h4 : phi ≤ π / 2 - 1e-10) :
    ∃ x y, Vandg4.forward Vandg4.mk lam phi = .ok (x, y) ∧ 0 ≤ x ∧ 0 ≤ y ∧
      x ^ 2 + y ^ 2 - (lam - (π / 2) ^ 2 / lam) * x = (π / 2) ^ 2 ∧
      let b := 2 * phi / π
      x ^ 2 + (y - phi) * (y - phi - π / 2 * ((1 - b) * (b ^ 2 + 2 * b + 5) / b ^ 2)) = 0 := by
  have he : (1.0e-10 : ℝ) = 1e-10 := by norm_num
  have hp : (0 : ℝ) < 1e-10 := by norm_num
  have hl : 0 < lam := by linarith
  have hf : 0 < phi := by linarith
  have a1 : ¬ lam < 1.0e-10 := by rw [he]; linarith
  have a2 : ¬ |phi| < 1.0e-10 := by rw [he, abs_of_pos hf]; linarith
  have a4 : ¬ |(|phi| - π / 2)| < 1.0e-10 := by
    rw [he, abs_of_pos hf, abs_of_nonpos (by linarith)]; linarith
  have hb0 : 0 < 2 / π * phi := by positivity
  have hb1 : 2 / π * phi < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one pi_pos]; linarith
  have hbb : 2 * phi / π = 2 / π * phi := by ring
  have hbf : phi = π / 2 * (2 / π * phi) := by field_simp
  have hD : lam - (π / 2) ^ 2 / lam = π / 2 * (2 / π * lam - 1 / (2 / π * lam)) := by field_simp
  unfold Vandg4.forward
  pa_vdg
  have sd := signed_dt hl
  have l3 : (3.0 : ℝ) = 3 := by norm_num
  have l4 : (4.0 : ℝ) = 4 := by norm_num
  have l5 : (5.0 : ℝ) = 5 := by norm_num
  have l8 : (8.0 : ℝ) = 8 := by norm_num
  have l12 : (12.0 : ℝ) = 12 := by norm_num
  simp only [abs_of_pos hl, a1, a2, a4, or_self, ite_false, not_lt.mpr hl.le, not_lt.mpr hf.le, abs_of_pos hb0, hbb, hD,
    l3, l4, l5, l8, l12]
  by_cases hw : lam - π / 2 < 0 <;> simp only [hw, ite_true, ite_false] at sd ⊢ <;> rw [sd]
  all_goals
    generalize 2 / π * lam - 1 / (2 / π * lam) = D
    generalize 2 / π * phi = b at *
    have hC : 1 / 2 * (b * (8 - b * (2 + b * b)) - 5) / (b * b * (b - 1)) = (1 - b) * (b ^ 2 + 2 * b + 5) / (2 * b ^ 2) := by
      have : b - 1 ≠ 0 := by linarith
      field_simp
      ring
    have h1b : 0 < 1 - b := by linarith
    have hC4 : 4 * (1 - b) ≤ (1 - b) * (b ^ 2 + 2 * b + 5) / (2 * b ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_pos h1b hb0]
    have hCC : π / 2 * ((1 - b) * (b ^ 2 + 2 * b + 5) / b ^ 2) =
        π / 2 * (2 * ((1 - b) * (b ^ 2 + 2 * b + 5) / (2 * b ^ 2))) := by field_simp
    rw [hC, hCC]
    generalize (1 - b) * (b ^ 2 + 2 * b + 5) / (2 * b ^ 2) = C at *
    obtain ⟨c0, c1, c2⟩ := circles_meet (D := D) (B := b) (C := C) hb0 (by linarith) (by nlinarith)
    refine ⟨_, _, rfl, by positivity, by positivity, ?_, ?_⟩
    · linear_combination (π / 2) ^ 2 * c1
    · rw [hbf]
      linear_combination (π / 2) ^ 2 * c2

/-- `vandg4` is symmetric about the equator. -/
theorem Vandg4.pa_symmetric_ns (lam phi x y : ℝ) (ok : Vandg4.forward Vandg4.mk lam phi = .ok (x, y)) :
    Vandg4.forward Vandg4.mk lam (-phi) = .ok (x, -y) := by
  have he : (0 : ℝ) < 1.0e-10 := by norm_num
  unfold Vandg4.forward at ok ⊢
  pa_vdg at ok
  pa_vdg
  simp only [abs_neg, mul_neg, neg_mul, neg_neg] at ok ⊢
  by_cases a2 : |phi| < 1.0e-10
  · simp only [a2, ite_true, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
    obtain ⟨rfl, rfl⟩ := ok
    simp
  by_cases a4 : |lam| < 1.0e-10 ∨ |(|phi| - π / 2)| < 1.0e-10
  · simp only [a2, a4, ite_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
    obtain ⟨rfl, rfl⟩ := ok
    simp
  have hp : phi ≠ 0 := by rintro rfl; exact a2 (by simpa using he)
  rcases lt_or_gt_of_ne hp with h | h
  · have h' : ¬ -phi < 0 := by linarith
    by_cases hw : |lam| - π / 2 < 0 <;> by_cases hv : lam < 0 <;>
      simp only [hw, hv, h, h', a2, a4, ite_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at ok ⊢ <;>
      exact ⟨ok.1, by rw [← ok.2, neg_neg]⟩
  · have h1 : ¬ phi < 0 := by linarith
    have h' : -phi < 0 := by linarith
    by_cases hw : |lam| - π / 2 < 0 <;> by_cases hv : lam < 0 <;>
      simp only [hw, hv, h1, h', a2, a4, ite_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at ok ⊢ <;>
      exact ⟨ok.1, by rw [← ok.2]⟩

/-- `vandg4` is symmetric about the central meridian. -/
theorem Vandg4.pa_symmetric_ew (lam phi x y : ℝ) (ok : Vandg4.forward Vandg4.mk lam phi = .ok (x, y)) :
    Vandg4.forward Vandg4.mk (-lam) phi = .ok (-x, y) := by
  have he : (0 : ℝ) < 1.0e-10 := by norm_num
  unfold Vandg4.forward at ok ⊢
  pa_vdg at ok
  pa_vdg
  have hu : -(2 / π * lam) + 1 / -(2 / π * lam) = -(2 / π * lam + 1 / (2 / π * lam)) := by rw [div_neg]; ring
  simp only [abs_neg, hu, mul_neg, neg_mul, neg_neg] at ok ⊢
  by_cases a2 : |phi| < 1.0e-10
  · simp only [a2, ite_true, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
    obtain ⟨rfl, rfl⟩ := ok
    simp
  by_cases a4 : |lam| < 1.0e-10 ∨ |(|phi| - π / 2)| < 1.0e-10
  · simp only [a2, a4, ite_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
    obtain ⟨rfl, rfl⟩ := ok
    simp
  have hp : lam ≠ 0 := by rintro rfl; exact a4 (Or.inl (by simpa using he))
  rcases lt_or_gt_of_ne hp with h | h
  · have h' : ¬ -lam < 0 := by linarith
    by_cases hw : |lam| - π / 2 < 0 <;> by_cases hv : phi < 0 <;>
      simp only [hw, hv, h, h', a2, a4, ite_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at ok ⊢ <;>
      exact ⟨by rw [← ok.1, neg_neg], ok.2⟩
  · have h1 : ¬ lam < 0 := by linarith
    have h' : -lam < 0 := by linarith
    by_cases hw : |lam| - π / 2 < 0 <;> by_cases hv : phi < 0 <;>
      simp only [hw, hv, h1, h', a2, a4, ite_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at ok ⊢ <;>
      exact ⟨by rw [← ok.1], ok.2⟩

end ProjModel.Gen.projections.more

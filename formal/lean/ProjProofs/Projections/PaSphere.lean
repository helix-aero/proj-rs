import ProjProofs.Reals
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.projections.misc.s02

/-!
# Winkel II, Boggs and the bounded arcs of `sphere2`
-/

namespace ProjModel.PaSph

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
macro "pa_sph" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub,
    nmul, ndiv, nneg, nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit05, num_eq, num_ofInt, num_pi, num_sqrt,
    num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_hypot, num_abs, num_powf, num_powi, num_copysign, fracPi2_real,
    fracPi4_real, not_true_eq_false, not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and,
    and_true, ite_false, ite_true] $[$loc]?)


theorem sqrt2_real : (Rs.sqrt2 : ℝ) = √2 := by
  unfold Rs.sqrt2
  pa_sph

/-- One Newton step for `t + sin t = k`. -/
noncomputable def newton (k t : ℝ) : ℝ := (t + sin t - k) / (1 + cos t)

theorem newton_odd (k t : ℝ) : newton (-k) (-t) = -newton k t := by
  unfold newton
  rw [sin_neg, cos_neg, ← neg_div]
  congr 1
  ring

/-- The loop of Winkel II, given enough turns for its guard, ends on a guard of 0 or on a step below `e`. -/
theorem wink_loop (k e : ℝ) (l : List ℕ) : ∀ s : ℝ × ℤ, 0 ≤ s.2 → s.2 ≤ l.length →
    let r : ℝ × ℤ := forIn (m := Id) l s fun _ s =>
      if ¬ s.2 ≠ 0 then ForInStep.done (s.1, s.2)
      else if |newton k s.1| < e then ForInStep.done (s.1 - newton k s.1, s.2)
      else ForInStep.yield (s.1 - newton k s.1, s.2 - 1)
    r.2 = 0 ∨ ∃ u, |newton k u| < e ∧ r.1 = u - newton k u := by
  induction l with
  | nil => intro s h0 h1; left; simp only [List.length_nil, Nat.cast_zero] at h1; exact le_antisymm h1 h0
  | cons a l ih =>
    intro s h0 h1
    simp only [List.forIn_cons]
    by_cases hs : s.2 = 0
    · left
      simp only [hs, ne_eq, not_true_eq_false, not_false_eq_true, ite_true]
      rfl
    · simp only [hs, ne_eq, not_false_eq_true, not_true_eq_false, ite_false]
      by_cases hn : |newton k s.1| < e
      · right
        simp only [hn, ite_true]
        exact ⟨s.1, hn, rfl⟩
      · simp only [hn, ite_false]
        refine ih (s.1 - newton k s.1, s.2 - 1) (by simp only; omega) ?_
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h1
        simp only
        omega

/-- The loop of Boggs is odd. -/
theorem boggs_loop_odd {ε : Type} (k e : ℝ) (l : List ℤ) : ∀ t : ℝ,
    (forIn l (-t) fun _ t => if |newton (-k) t| < e then (Except.ok (ForInStep.done (t - newton (-k) t)) : Except ε _)
      else Except.ok (ForInStep.yield (t - newton (-k) t))) =
    (forIn l t fun _ t => if |newton k t| < e then (Except.ok (ForInStep.done (t - newton k t)) : Except ε _)
      else Except.ok (ForInStep.yield (t - newton k t))).map (fun t => -t) := by
  induction l with
  | nil => intro t; rfl
  | cons a l ih =>
    intro t
    have hn : -t - -newton k t = -(t - newton k t) := by ring
    simp only [List.forIn_cons, newton_odd, abs_neg]
    by_cases h : |newton k t| < e
    · simp only [h, ite_true, hn]
      rfl
    · simp only [h, ite_false, hn]
      exact ih _

theorem boggs_loop_ok {ε : Type} (k e : ℝ) (l : List ℤ) : ∀ t : ℝ,
    ∃ v, (forIn l t fun _ t => if |newton k t| < e then (Except.ok (ForInStep.done (t - newton k t)) : Except ε _)
      else Except.ok (ForInStep.yield (t - newton k t))) = Except.ok v := by
  induction l with
  | nil => intro t; exact ⟨t, rfl⟩
  | cons a l ih =>
    intro t
    simp only [List.forIn_cons]
    by_cases h : |newton k t| < e
    · simp only [h, ite_true]
      exact ⟨_, rfl⟩
    · simp only [h, ite_false]
      exact ih _

end ProjModel.PaSph

namespace ProjModel.Gen.projections.sphere2

open Real PaSph

/-- `clamp_asin` with a tolerance of 1 or more: refused exactly past the tolerance, else the arc sine of the value brought
back to `[-1, 1]`. -/
theorem clamp_asin_pa (v tol : ℝ) (ht : 1 ≤ tol) :
    clamp_asin v tol = if tol < |v| then .error .OutsideDomain else .ok (arcsin v) := by
  unfold clamp_asin
  pa_sph
  by_cases h : tol < |v|
  · simp [h, ht.trans h.le]
  · simp only [h, ite_false]
    split
    · next h1 =>
      split
      · next h0 => rw [abs_of_neg h0] at h1; rw [arcsin_of_le_neg_one (by linarith)]
      · next h0 => rw [abs_of_nonneg (not_lt.mp h0)] at h1; rw [arcsin_of_one_le h1]
    · rfl

/-- Winkel II: a parallel is a straight line with evenly spaced meridians, half-way between the Mollweide parallel of an
angle `t` that depends on the latitude alone and the equirectangular one. `2 t` is the last Newton iterate for
`2 t + sin 2 t = π sin phi`, after a step below 1e-7, or `t` is a quarter turn. -/
theorem wink2_xy_pa (phi : ℝ) :
    ∃ t, (t = π / 2 ∨ t = -(π / 2) ∨ ∃ u, |newton (π * sin phi) u| < 1e-7 ∧ 2 * t = u - newton (π * sin phi) u) ∧
      ∀ c lam, wink2_xy c lam phi = (lam * ((cos t + c) / 2), (π / 2 * sin t + phi) / 2) := by
  have he : (1.0e-7 : ℝ) = 1e-7 := by norm_num
  have key := wink_loop (π * sin phi) 1e-7 (List.range' [:Rs.loopFuel].start [:Rs.loopFuel].size [:Rs.loopFuel].step)
    (phi * 1.8, 10) (by norm_num) (by simp [Rs.loopFuel])
  simp only at key
  unfold wink2_xy
  pa_sph
  simp only [Id.run, he, Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' [:Rs.loopFuel].start [:Rs.loopFuel].size [:Rs.loopFuel].step = L at key ⊢
  have hform : ∀ t : ℝ, (t + sin t - π * sin phi) / (1 + cos t) = newton (π * sin phi) t := fun _ => rfl
  simp only [hform]
  generalize (forIn (m := Id) L (phi * 1.8, (10 : ℤ)) fun _ (s : ℝ × ℤ) =>
      if ¬ s.2 ≠ 0 then ForInStep.done (s.1, s.2)
      else if |newton (π * sin phi) s.1| < 1e-7 then ForInStep.done (s.1 - newton (π * sin phi) s.1, s.2)
      else ForInStep.yield (s.1 - newton (π * sin phi) s.1, s.2 - 1)) = r at key ⊢
  have hv : ∀ t c lam : ℝ, (1 / 2 * lam * (cos t + c), π / 4 * (sin t + phi * (2 / π))) =
      (lam * ((cos t + c) / 2), (π / 2 * sin t + phi) / 2) := fun t c lam => by
    refine Prod.ext (by simp only; ring) ?_
    simp only
    field_simp
    ring
  simp only [hv]
  by_cases h0 : r.2 = 0
  · by_cases h1 : r.1 < 0
    · exact ⟨-(π / 2), .inr (.inl rfl), fun c lam => by simp only [h0, h1, ite_true]⟩
    · exact ⟨π / 2, .inl rfl, fun c lam => by simp only [h0, h1, ite_true, ite_false]⟩
  · obtain ⟨u, h2, h3⟩ := key.resolve_left h0
    exact ⟨r.1 * (1 / 2), .inr (.inr ⟨u, h2, by rw [← h3]; ring⟩), fun c lam => by simp only [h0, ite_false]⟩

end ProjModel.Gen.projections.sphere2

namespace ProjModel.Gen.projections.misc

open Real PaSph

/-- Boggs: within 1e-7 of a pole the parallel is a point of the central meridian. -/
theorem Boggs.pa_pole (lam phi : ℝ) (h : |(|phi| - π / 2)| < 1e-7) :
    Boggs.forward Boggs.mk lam phi = .ok (0, 0.49931 * (phi + √2 * sin phi)) := by
  have he : (1.0e-7 : ℝ) = 1e-7 := by norm_num
  unfold Boggs.forward
  pa_sph
  simp only [he, h, ite_true, sqrt2_real]

/-- Boggs: a parallel is a straight line with evenly spaced meridians. -/
theorem Boggs.pa_linear (phi : ℝ) :
    ∃ k y, ∀ lam, Boggs.forward Boggs.mk lam phi = .ok (lam * k, y) := by
  unfold Boggs.forward
  pa_sph
  by_cases h : |(|phi| - π / 2)| < 1.0e-7
  · exact ⟨0, _, fun lam => by simp only [h, ite_true, mul_zero]; rfl⟩
  simp only [h, ite_false]
  split
  · next hf =>
    rw [← Array.forIn_toList] at hf
    obtain ⟨v, hv⟩ := boggs_loop_ok (ε := engine.TransformError) (sin phi * π) 1.0e-7 (Rs.rangeI 0 20).toList phi
    unfold newton at hv
    rw [hv] at hf
    cases hf
  · next v hf => exact ⟨2.00276 / (1 / cos phi + 1.11072 / cos (v * (1 / 2))), _, fun lam => by
      rw [mul_comm 2.00276 lam, mul_div_assoc]⟩

/-- Boggs is symmetric about its centre. -/
theorem Boggs.pa_odd (lam phi x y : ℝ) (ok : Boggs.forward Boggs.mk lam phi = .ok (x, y)) :
    Boggs.forward Boggs.mk (-lam) (-phi) = .ok (-x, -y) := by
  unfold Boggs.forward at ok ⊢
  pa_sph at ok
  pa_sph
  rw [abs_neg]
  by_cases h : |(|phi| - π / 2)| < 1.0e-7
  · simp only [h, ite_true, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
    obtain ⟨rfl, rfl⟩ := ok
    exact ⟨neg_zero.symm, by rw [sin_neg]; ring⟩
  simp only [h, ite_false, ← Array.forIn_toList] at ok ⊢
  have := boggs_loop_odd (ε := engine.TransformError) (sin phi * π) 1.0e-7 (Rs.rangeI 0 20).toList phi
  unfold newton at this
  rw [sin_neg, neg_mul, this]
  split at ok
  · cases ok
  next v hf =>
  rw [hf]
  simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at ok ⊢
  obtain ⟨rfl, rfl⟩ := ok
  rw [cos_neg, neg_mul v, cos_neg, sin_neg]
  exact ⟨by ring, by ring⟩

end ProjModel.Gen.projections.misc

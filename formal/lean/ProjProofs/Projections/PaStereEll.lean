import ProjProofs.Reals
import ProjModel.Gen.projections.stere.s01

/-!
# What an answer of the ellipsoidal inverse of `stere` is, in the polar modes
-/

namespace ProjModel.PaStEll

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
macro "pa_se" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub,
    nmul, ndiv, nneg, nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit05, num_eq, num_ofInt, num_pi, num_sqrt,
    num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_hypot, num_abs, num_powf, num_powi, num_copysign, fracPi2_real,
    fracPi4_real, not_true_eq_false, not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and,
    and_true, ite_false, ite_true] $[$loc]?)

theorem list_inv {ι σ ε : Type} (l : List ι) (f : ι → σ → Except ε (ForInStep σ)) (P Q : σ → Prop)
    (hy : ∀ a s s', P s → f a s = .ok (.yield s') → P s')
    (hd : ∀ a s s', P s → f a s = .ok (.done s') → Q s') :
    ∀ s r, P s → forIn l s f = .ok r → P r ∨ Q r := by
  induction l with
  | nil => intro s r hs h; rw [List.forIn_nil] at h; cases h; exact .inl hs
  | cons a l ih =>
    intro s r hs h
    rw [List.forIn_cons] at h
    match hf : f a s with
    | .error e => rw [hf] at h; cases h
    | .ok (.done s') => rw [hf] at h; cases h; exact .inr (hd a s _ hs hf)
    | .ok (.yield s') => rw [hf] at h; exact ih s' r (hy a s s' hs hf) h

theorem fixed_loop {ε : Type} (F : ℝ → ℝ) (out : ℝ → ℝ × ℝ) (c u0 : ℝ) (l : List ℤ) (v : Option (ℝ × ℝ) × ℝ)
    (h : (forIn l (none, u0) fun _ (s : Option (ℝ × ℝ) × ℝ) =>
      if |s.2 - F s.2| < c then (Except.ok (ForInStep.done (some (out s.2), s.2)) : Except ε _)
      else Except.ok (ForInStep.yield (none, F s.2))) = .ok v) :
    v.1 = none ∨ ∃ u, |u - F u| < c ∧ v.1 = some (out u) := by
  refine list_inv l _ (fun s => s.1 = none) (fun s => ∃ u, |u - F u| < c ∧ s.1 = some (out u)) ?_ ?_ _ _ rfl h
  · intro _ s s' _ hf
    split at hf
    · simp at hf
    · simp only [Except.ok.injEq, ForInStep.yield.injEq] at hf
      exact hf ▸ rfl
  · intro _ s s' _ hf
    split at hf
    · next hc =>
      simp only [Except.ok.injEq, ForInStep.done.injEq] at hf
      exact hf ▸ ⟨s.2, hc, rfl⟩
    · simp at hf

theorem lon_range {x y : ℝ} : |if x = 0 ∧ y = 0 then 0 else Complex.arg ⟨y, x⟩| ≤ π := by
  split
  · rw [abs_zero]; exact pi_pos.le
  · exact Complex.abs_arg_le_pi _

/-- The latitude of the iteration, as a colatitude. -/
theorem colat {r k e u : ℝ} (hr : 0 ≤ r) (hk : 0 < k) (h0 : 0 ≤ e) (h1 : e < 1) :
    2 * arctan (-r / k * ((1 + e * sin u) / (1 - e * sin u)) ^ (-(1 / 2) * e)) - -(π / 2) =
        π / 2 - 2 * arctan (r / k * ((1 + e * sin u) / (1 - e * sin u)) ^ (-(e / 2))) ∧
      |π / 2 - 2 * arctan (r / k * ((1 + e * sin u) / (1 - e * sin u)) ^ (-(e / 2)))| ≤ π / 2 := by
  have hu := abs_le.mp (abs_sin_le_one u)
  have hq : 0 ≤ (1 + e * sin u) / (1 - e * sin u) := div_nonneg (by nlinarith) (by nlinarith)
  have ht : 0 ≤ r / k * ((1 + e * sin u) / (1 - e * sin u)) ^ (-(e / 2)) :=
    mul_nonneg (div_nonneg hr hk.le) (rpow_nonneg hq _)
  constructor
  · rw [show -(1 / 2) * e = -(e / 2) by ring, neg_div, neg_mul, arctan_neg]
    ring
  · have a := arctan_nonneg.mpr ht
    have b := arctan_lt_pi_div_two (r / k * ((1 + e * sin u) / (1 - e * sin u)) ^ (-(e / 2)))
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end ProjModel.PaStEll

namespace ProjModel.Gen.projections.stere

open Real PaStEll

/-- Polar modes: an answer is within `CONV` = 1e-10 rad of a latitude `u` it was computed from by the closed formula of the
colatitude, `2 atan(r / akm1 ((1 + e sin u) / (1 - e sin u))^(-e/2))`; it is in `[-π/2, π/2]` and the longitude in
`[-π, π]`. -/
theorem Stere.pa_polar_answer (s : Stere ℝ) (hm : s.mode = .North ∨ s.mode = .South) (h0 : 0 ≤ s.e) (h1 : s.e < 1)
    (hk : 0 < s.akm1) (x y lam phi : ℝ) (ok : Stere.inverse_ellipsoid s x y = .ok (lam, phi)) :
    ∃ u v, |u - v| < 1e-10 ∧
      v = π / 2 - 2 * arctan (√(x ^ 2 + y ^ 2) / s.akm1 * ((1 + s.e * sin u) / (1 - s.e * sin u)) ^ (-(s.e / 2))) ∧
      phi = (if s.mode = .South then -v else v) ∧ |phi| ≤ π / 2 ∧ |lam| ≤ π := by
  have hC : (CONV : ℝ) = 1e-10 := by unfold CONV; norm_num
  unfold Stere.inverse_ellipsoid at ok
  pa_se at ok
  rcases hm with hm | hm <;> simp only [hm, reduceCtorEq, ite_true, ite_false] at ok
  all_goals
    split at ok
    · cases ok
    rename_i v hv
    rw [← Array.forIn_toList] at hv
  · obtain h | ⟨u, h2, h3⟩ := fixed_loop
      (fun t => 2 * arctan (-√(x ^ 2 + y ^ 2) / s.akm1 *
        ((1 + s.e * sin t) / (1 - s.e * sin t)) ^ (-(1 / 2) * s.e)) - -(π / 2))
      (fun t => (if x = 0 ∧ -y = 0 then 0 else Complex.arg ⟨-y, x⟩, 2 * arctan (-√(x ^ 2 + y ^ 2) / s.akm1 *
        ((1 + s.e * sin t) / (1 - s.e * sin t)) ^ (-(1 / 2) * s.e)) - -(π / 2))) _ _ _ _ hv
    · rw [h] at ok; cases ok
    rw [h3] at ok
    obtain ⟨c1, c2⟩ := colat (u := u) (sqrt_nonneg (x ^ 2 + y ^ 2)) hk h0 h1
    simp only [c1, Except.ok.injEq, Prod.mk.injEq] at ok h2
    rw [hC] at h2
    refine ⟨u, _, h2, rfl, by simp only [hm, reduceCtorEq, ite_false]; exact ok.2.symm, by rwa [← ok.2], ?_⟩
    rw [← ok.1]
    exact lon_range
  · obtain h | ⟨u, h2, h3⟩ := fixed_loop
      (fun t => 2 * arctan (-√(x ^ 2 + y ^ 2) / s.akm1 *
        ((1 + s.e * sin t) / (1 - s.e * sin t)) ^ (-(1 / 2) * s.e)) - -(π / 2))
      (fun t => (if x = 0 ∧ y = 0 then 0 else Complex.arg ⟨y, x⟩, -(2 * arctan (-√(x ^ 2 + y ^ 2) / s.akm1 *
        ((1 + s.e * sin t) / (1 - s.e * sin t)) ^ (-(1 / 2) * s.e)) - -(π / 2)))) _ _ _ _ hv
    · rw [h] at ok; cases ok
    rw [h3] at ok
    obtain ⟨c1, c2⟩ := colat (u := u) (sqrt_nonneg (x ^ 2 + y ^ 2)) hk h0 h1
    simp only [c1, Except.ok.injEq, Prod.mk.injEq] at ok h2
    rw [hC] at h2
    refine ⟨u, _, h2, rfl, by simp only [hm, ite_true]; exact ok.2.symm, by rwa [← ok.2, abs_neg], ?_⟩
    rw [← ok.1]
    exact lon_range

end ProjModel.Gen.projections.stere

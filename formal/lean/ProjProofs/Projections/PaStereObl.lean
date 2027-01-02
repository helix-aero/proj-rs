import ProjProofs.Reals
import ProjModel.Gen.projections.stere.s01

/-!
# What an answer of the ellipsoidal inverse of `stere` is, in the oblique and equatorial modes
-/

namespace ProjModel.PaStObl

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
macro "pa_so" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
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

/-- The latitude of the iteration is in the quarter turns. -/
theorem lat_range {chi e u : ℝ} (hc : |chi| ≤ π / 2) (h0 : 0 ≤ e) (h1 : e < 1) :
    |2 * arctan (tan (1 / 2 * (π / 2 + chi)) * ((1 + e * sin u) / (1 - e * sin u)) ^ (1 / 2 * e)) - π / 2| ≤ π / 2 := by
  have hu := abs_le.mp (abs_sin_le_one u)
  obtain ⟨c1, c2⟩ := abs_le.mp hc
  have hq : 0 ≤ (1 + e * sin u) / (1 - e * sin u) := div_nonneg (by nlinarith) (by nlinarith)
  have ht : 0 ≤ tan (1 / 2 * (π / 2 + chi)) := tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith)
  have a := arctan_nonneg.mpr (mul_nonneg ht (rpow_nonneg hq (1 / 2 * e)))
  have b := arctan_lt_pi_div_two (tan (1 / 2 * (π / 2 + chi)) * ((1 + e * sin u) / (1 - e * sin u)) ^ (1 / 2 * e))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem at_centre (r a b : ℝ) : (if r = 0 then arcsin a else arcsin (a + b / r)) = arcsin (a + b / r) := by
  split
  · next h => rw [h, div_zero, add_zero]
  · rfl

end ProjModel.PaStObl

namespace ProjModel.Gen.projections.stere

open Real PaStObl

/-- Oblique and equatorial modes: with `c` the angle to the centre on the conformal sphere and `χ` the conformal latitude of
the point (the inverse of the sphere, `sin χ = cos c sin χ₁ + y sin c cos χ₁ / ρ`), an answer is within 1e-10 rad of a
latitude `u` it was computed from by `tan (π/4 + φ/2) = tan (π/4 + χ/2) ((1 + e sin u) / (1 - e sin u))^(e/2)`. -/
theorem Stere.pa_oblique_answer (s : Stere ℝ) (hm : s.mode = .Oblique ∨ s.mode = .Equator) (h0 : 0 ≤ s.e) (h1 : s.e < 1)
    (x y lam phi : ℝ) (ok : Stere.inverse_ellipsoid s x y = .ok (lam, phi)) :
    let ρ := √(x ^ 2 + y ^ 2)
    let c := 2 * Complex.arg ⟨s.akm1, ρ * s.cos_x1⟩
    let χ := arcsin (cos c * s.sin_x1 + y * sin c * s.cos_x1 / ρ)
    (∃ u, |u - phi| < 1e-10 ∧
      phi = 2 * arctan (tan (1 / 2 * (π / 2 + χ)) * ((1 + s.e * sin u) / (1 - s.e * sin u)) ^ (1 / 2 * s.e)) - π / 2) ∧
      |phi| ≤ π / 2 ∧ |lam| ≤ π := by
  intro ρ c χ
  have hC : (CONV : ℝ) = 1e-10 := by unfold CONV; norm_num
  have hχ : |χ| ≤ π / 2 := abs_le.mpr ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩
  unfold Stere.inverse_ellipsoid at ok
  pa_so at ok
  rcases hm with hm | hm <;> simp only [hm, reduceCtorEq, ite_false, at_centre] at ok
  all_goals
    split at ok
    · cases ok
    rename_i v hv
    rw [← Array.forIn_toList] at hv
    obtain h | ⟨u, h2, h3⟩ := fixed_loop
      (fun t => 2 * arctan (tan (1 / 2 * (π / 2 + χ)) * ((1 + s.e * sin t) / (1 - s.e * sin t)) ^ (1 / 2 * s.e)) - π / 2)
      (fun t => (if x * sin c = 0 ∧ ρ * s.cos_x1 * cos c - y * s.sin_x1 * sin c = 0 then 0 else
        Complex.arg ⟨ρ * s.cos_x1 * cos c - y * s.sin_x1 * sin c, x * sin c⟩,
        2 * arctan (tan (1 / 2 * (π / 2 + χ)) * ((1 + s.e * sin t) / (1 - s.e * sin t)) ^ (1 / 2 * s.e)) - π / 2))
      _ _ _ _ hv
    · rw [h] at ok; cases ok
    rw [h3] at ok
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    rw [hC] at h2
    refine ⟨⟨u, by rw [← ok.2]; exact h2, ok.2.symm⟩, ?_, ?_⟩
    · rw [← ok.2]
      exact lat_range hχ h0 h1
    · rw [← ok.1]
      exact lon_range

end ProjModel.Gen.projections.stere

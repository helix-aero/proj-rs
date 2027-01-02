import ProjProofs.Reals
import ProjModel.Gen.projections.bipc.s01

/-!
# What an answer of `Cone::unroll` of `bipc` is
-/

namespace ProjModel.PaBipcU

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
macro "pa_bu" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub,
    nmul, ndiv, nneg, nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit05, num_eq, num_ofInt, num_pi, num_sqrt,
    num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_hypot, num_abs, num_powf, num_powi, num_copysign, fracPi2_real,
    fracPi4_real, not_true_eq_false, not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and,
    and_true, ite_false, ite_true] $[$loc]?)


/-- A loop that iterates `r := G r` from `r0`, given enough turns for its guard, ends on a guard of 0 or on the `Z` of a
place that `G` moves by less than `e`. -/
theorem roll_loop {ε : Type} (G Z : ℝ → ℝ) (e : ℝ) (l : List ℕ) : ∀ (s v : ℝ × ℝ × ℝ × ℤ), s.2.1 = s.1 → 0 ≤ s.2.2.2 →
    s.2.2.2 ≤ l.length → (forIn l s fun _ s =>
      if ¬ s.2.2.2 ≠ 0 then (Except.ok (ForInStep.done (s.1, s.2.1, s.2.2.1, s.2.2.2)) : Except ε _)
      else if |s.2.1 - G s.1| < e then Except.ok (ForInStep.done (G s.1, s.2.1, Z s.1, s.2.2.2))
      else Except.ok (ForInStep.yield (G s.1, G s.1, Z s.1, s.2.2.2 - 1))) = .ok v →
    v.2.2.2 = 0 ∨ ∃ r, |r - G r| < e ∧ v.2.2.1 = Z r := by
  induction l with
  | nil =>
    intro s v _ h0 h1 h
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    simp only [List.length_nil, Nat.cast_zero] at h1
    exact .inl (h ▸ le_antisymm h1 h0)
  | cons a l ih =>
    intro s v hp h0 h1 h
    simp only [List.forIn_cons, bind, Except.bind, pure, Except.pure] at h
    by_cases hs : s.2.2.2 = 0
    · simp only [hs, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, Except.ok.injEq] at h
      exact .inl (h ▸ rfl)
    · simp only [hs, ne_eq, not_false_eq_true, not_true_eq_false, ite_false] at h
      by_cases hn : |s.2.1 - G s.1| < e
      · simp only [hn, ite_true, Except.ok.injEq] at h
        exact .inr ⟨s.1, hp ▸ hn, h ▸ rfl⟩
      · simp only [hn, ite_false] at h
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h1
        exact ih _ v rfl (by simp only; omega) (by simp only; omega) h

end ProjModel.PaBipcU

namespace ProjModel.Gen.projections.bipc

open Real PaBipcU

/-- The angle from the pole of the cone to the parallel drawn at the radius `r`. -/
noncomputable def paZ (r : ℝ) : ℝ := 2 * arctan ((r / F) ^ (1 / (N : ℝ)))

/-- The half-width of the correction at the radius `r`. -/
noncomputable def paAl (r : ℝ) : ℝ := arccos ((tan (1 / 2 * paZ r) ^ (N : ℝ) + tan (1 / 2 * (R104 - paZ r)) ^ (N : ℝ)) / T)

/-- The radius on the cone of a point drawn at the distance `ρ` in the direction `a`, corrected as at the radius `r`. -/
noncomputable def paNext (ρ a r : ℝ) : ℝ := if |a| < paAl r then ρ * cos (paAl r + a) else ρ

/-- Cone A: the place answered is on the great circle that leaves the pole of the cone, at 45° north, in the azimuth
`AZ_BA - a / N`, at the angle `paZ r`, for a radius `r` that the correction moves by less than `EPS`. -/
theorem Cone.pa_unroll_a (x y lam phi : ℝ) (ok : Cone.unroll .A x y = .ok (lam, phi)) :
    let a := Complex.arg ⟨y + RHO_C, x⟩
    let az := AZ_BA - a / N
    ∃ r, |r - paNext √(x ^ 2 + (y + RHO_C) ^ 2) (-a) r| < EPS ∧
      phi = arcsin (S45 * cos (paZ r) + C45 * sin (paZ r) * cos az) ∧
      lam = LAM_B - Complex.arg ⟨C45 / tan (paZ r) - S45 * cos az, sin az⟩ := by
  intro a az
  unfold Cone.unroll at ok
  pa_bu at ok
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  split at ok
  · cases ok
  next v hv =>
  have := roll_loop (paNext √(x ^ 2 + (y + RHO_C) ^ 2) (-Complex.arg ⟨y + RHO_C, x⟩)) paZ EPS (List.range' 0 [:Rs.loopFuel].size)
    (√(x ^ 2 + (y + RHO_C) ^ 2), √(x ^ 2 + (y + RHO_C) ^ 2), 0, 50) v rfl (by norm_num) (by simp [Rs.loopFuel])
    (by simpa only [paNext, paAl, paZ, abs_neg] using hv)
  split at ok
  · cases ok
  next hg =>
  obtain ⟨r, h1, h2⟩ := this.resolve_left hg
  simp only [Except.ok.injEq, Prod.mk.injEq, h2] at ok
  exact ⟨r, h1, ok.2.symm, ok.1.symm⟩

/-- Cone B: the same from the other pole, at 20° south, with the direction turned the other way. -/
theorem Cone.pa_unroll_b (x y lam phi : ℝ) (ok : Cone.unroll .B x y = .ok (lam, phi)) :
    let a := Complex.arg ⟨RHO_C - y, x⟩
    let az := AZ_AB - a / N
    ∃ r, |r - paNext √(x ^ 2 + (RHO_C - y) ^ 2) a r| < EPS ∧
      phi = arcsin (S20 * cos (paZ r) + C20 * sin (paZ r) * cos az) ∧
      lam = Complex.arg ⟨C20 / tan (paZ r) - S20 * cos az, sin az⟩ - R110 := by
  intro a az
  unfold Cone.unroll at ok
  pa_bu at ok
  simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  split at ok
  · cases ok
  next v hv =>
  have := roll_loop (paNext √(x ^ 2 + (RHO_C - y) ^ 2) (Complex.arg ⟨RHO_C - y, x⟩)) paZ EPS (List.range' 0 [:Rs.loopFuel].size)
    (√(x ^ 2 + (RHO_C - y) ^ 2), √(x ^ 2 + (RHO_C - y) ^ 2), 0, 50) v rfl (by norm_num) (by simp [Rs.loopFuel])
    hv
  split at ok
  · cases ok
  next hg =>
  obtain ⟨r, h1, h2⟩ := this.resolve_left hg
  simp only [Except.ok.injEq, Prod.mk.injEq, h2] at ok
  exact ⟨r, h1, ok.2.symm, ok.1.symm⟩

end ProjModel.Gen.projections.bipc

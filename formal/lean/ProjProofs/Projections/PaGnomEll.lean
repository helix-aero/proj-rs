import ProjProofs.Reals
import ProjModel.Gen.projections.gnom.s01

/-!
# The ellipsoidal gnomonic projection, on any geodesic solver

The forward puts a place at the distance `m / M` of the geodesic to it, in its azimuth. The inverse walks along the geodesic
of the azimuth asked: whatever the solver, an answer is a place of that geodesic where a last Newton step is below 1.5e-10.
-/

namespace ProjModel.PaGnomEll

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
macro "pa_gnom" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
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

/-- The loop of the inverse for any position and any step: it leaves with `trip` set only after a small step. -/
theorem walk {ε : Type} (pos : ℝ → ℝ × ℝ × ℝ × ℝ × ℝ) (step : ℝ → ℝ) (eps d0 : ℝ) (l : List ℕ)
    (v : ℝ × ℤ × Bool × ℝ × ℝ)
    (h : (forIn l (d0, 10, false, 0, 0) fun _ (s : ℝ × ℤ × Bool × ℝ × ℝ) =>
      if ¬ s.2.1 > 0 then (Except.ok (ForInStep.done (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2)) : Except ε _)
      else if s.2.2.1 = true then
        Except.ok (ForInStep.done (s.1, s.2.1 - 1, s.2.2.1, (pos s.1).1, (pos s.1).2.1))
      else if ¬ eps ≤ |step s.1| then
        Except.ok (ForInStep.yield (s.1 - step s.1, s.2.1 - 1, true, (pos s.1).1, (pos s.1).2.1))
      else Except.ok (ForInStep.yield (s.1 - step s.1, s.2.1 - 1, s.2.2.1, (pos s.1).1, (pos s.1).2.1))) = .ok v)
    (ht : v.2.2.1 = true) :
    ∃ d e, |step d| < eps ∧ (e = d ∨ e = d - step d) ∧ v.2.2.2.1 = (pos e).1 ∧ v.2.2.2.2 = (pos e).2.1 := by
  have := list_inv l _
    (fun s => s.2.2.1 = true → ∃ d, |step d| < eps ∧ s.1 = d - step d ∧ s.2.2.2.1 = (pos d).1 ∧ s.2.2.2.2 = (pos d).2.1)
    (fun s => s.2.2.1 = true →
      ∃ d e, |step d| < eps ∧ (e = d ∨ e = d - step d) ∧ s.2.2.2.1 = (pos e).1 ∧ s.2.2.2.2 = (pos e).2.1)
    ?_ ?_ _ _ (by simp) h
  · rcases this with h | h
    · obtain ⟨d, h1, -, h2, h3⟩ := h ht
      exact ⟨d, d, h1, .inl rfl, h2, h3⟩
    · exact h ht
  · intro _ s s' hs hf
    split at hf
    · simp at hf
    split at hf
    · simp at hf
    split at hf
    · next hst =>
      simp only [Except.ok.injEq, ForInStep.yield.injEq] at hf
      subst hf
      exact fun _ => ⟨s.1, not_le.mp hst, rfl, rfl, rfl⟩
    · next hn _ =>
      simp only [Except.ok.injEq, ForInStep.yield.injEq] at hf
      subst hf
      exact fun ht => absurd ht hn
  · intro _ s s' hs hf
    split at hf
    · simp only [Except.ok.injEq, ForInStep.done.injEq] at hf
      subst hf
      intro ht
      obtain ⟨d, h1, -, h2, h3⟩ := hs ht
      exact ⟨d, d, h1, .inl rfl, h2, h3⟩
    split at hf
    · next hn =>
      simp only [Except.ok.injEq, ForInStep.done.injEq] at hf
      subst hf
      intro _
      obtain ⟨d, h1, h2, -, -⟩ := hs hn
      exact ⟨d, s.1, h1, .inr h2, rfl, rfl⟩
    split at hf <;> simp at hf

end ProjModel.PaGnomEll

namespace ProjModel.Gen.projections.gnom

open Real PaGnomEll

/-- The forward is refused exactly when the geodesic scale `M` is not positive; else the point is at the distance `|m / M|`
of the origin, on the line of the azimuth. -/
theorem ellipsoid_forward_pa (earth : geodesic.Geodesic ℝ) (phi0 lam phi azimuth reduced scale : ℝ)
    (h : geodesic.Geodesic.inverse_scale earth (geodesic.degrees phi0) 0 (geodesic.degrees phi) (geodesic.degrees lam) =
      (azimuth, reduced, scale)) :
    (ellipsoid_forward earth phi0 lam phi = .error .OutsideDomain ↔ scale ≤ 0) ∧
      ∀ x y, ellipsoid_forward earth phi0 lam phi = .ok (x, y) →
        x ^ 2 + y ^ 2 = (reduced / scale) ^ 2 ∧
          x * cos (geodesic.radians azimuth) = y * sin (geodesic.radians azimuth) := by
  unfold ellipsoid_forward
  pa_gnom
  rw [h]
  by_cases hs : scale ≤ 0
  · simp [hs]
  · simp only [hs, ite_false, reduceCtorEq, true_and, Except.ok.injEq, Prod.mk.injEq]
    rintro x y ⟨rfl, rfl⟩
    exact ⟨by linear_combination (reduced / scale) ^ 2 * sin_sq_add_cos_sq (geodesic.radians azimuth), by ring⟩

/-- The Newton step of the inverse at a distance along the line. -/
noncomputable def paStep (line : geodesic.GeodesicLine ℝ) (r d : ℝ) : ℝ :=
  let p := geodesic.GeodesicLine.position line d
  if r ≤ 1 then (p.2.2.2.1 - r * p.2.2.2.2) * p.2.2.2.2 else (1 / r * p.2.2.2.1 - p.2.2.2.2) * p.2.2.2.1

/-- An answer of the inverse is a place of the geodesic that leaves the origin in the azimuth of the point asked, at a
distance `d` where the Newton step is below `eps`, or one such step further. -/
theorem ellipsoid_inverse_pa (earth : geodesic.Geodesic ℝ) (phi0 x y lam phi : ℝ)
    (ok : ellipsoid_inverse earth phi0 x y = .ok (lam, phi)) :
    let line := geodesic.GeodesicLine.from_azimuth earth (geodesic.degrees phi0) 0 (geodesic.degrees (Num.atan2 x y))
    ∃ d e, |paStep line (Num.hypot x y) d| < 0.01 * √(Num.epsilon : ℝ) ∧
      (e = d ∨ e = d - paStep line (Num.hypot x y) d) ∧
      lam = geodesic.radians (geodesic.GeodesicLine.position line e).2.1 ∧
      phi = geodesic.radians (geodesic.GeodesicLine.position line e).1 := by
  intro line
  unfold ellipsoid_inverse at ok
  have hh : (Num.hypot x y : ℝ) = √(x ^ 2 + y ^ 2) := by pa_gnom
  have ha : (Num.atan2 x y : ℝ) = Complex.arg ⟨y, x⟩ := by pa_gnom
  have he : (1e-2 : ℝ) = 0.01 := by norm_num
  simp only [line, hh, ha]
  clear line hh ha
  pa_gnom at ok
  rw [he] at ok
  generalize geodesic.GeodesicLine.from_azimuth earth (geodesic.degrees phi0) 0 (geodesic.degrees (Complex.arg ⟨y, x⟩)) =
    L at *
  generalize √(x ^ 2 + y ^ 2) = r at *
  by_cases hr : r ≤ 1
  all_goals
    simp only [hr, decide_true, decide_false, not_true_eq_false, not_false_eq_true, Bool.false_eq_true, ite_true,
      ite_false] at ok
    simp only [Std.Legacy.Range.forIn_eq_forIn_range'] at ok
    split at ok
    · cases ok
    rename_i v hv
    split at ok
    on_goal 2 => cases ok
    rename_i ht
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  · obtain ⟨d, e, h1, h2, h3, h4⟩ := walk (L.position) (fun d => ((L.position d).2.2.2.1 - r * (L.position d).2.2.2.2) *
      (L.position d).2.2.2.2) _ _ _ _ hv ht
    simp only [paStep, hr, ite_true]
    exact ⟨d, e, h1, h2, by rw [← ok.1, h4], by rw [← ok.2, h3]⟩
  · obtain ⟨d, e, h1, h2, h3, h4⟩ := walk (L.position) (fun d => (1 / r * (L.position d).2.2.2.1 -
      (L.position d).2.2.2.2) * (L.position d).2.2.2.1) _ _ _ _ hv ht
    simp only [paStep, hr, ite_false]
    exact ⟨d, e, h1, h2, by rw [← ok.1, h4], by rw [← ok.2, h3]⟩

end ProjModel.Gen.projections.gnom

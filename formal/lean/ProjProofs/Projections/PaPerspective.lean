import ProjProofs.Reals
import ProjModel.Gen.projections.nsper.s01

/-!
# `nsper +ellipsoidal`: the perspective of the ellipsoid (EPSG 9838)

The point drawn is where the line from the eye to the place meets the plane tangent at the origin; a place is refused when
the eye is under its horizon; what the inverse answers is on that line, at the height asked.
-/

namespace ProjModel.PaPersp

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
macro "pa_per" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub,
    nmul, ndiv, nneg, nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit05, num_eq, num_ofInt, num_pi, num_sqrt,
    num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_hypot, num_abs, num_powf, num_powi, num_copysign, fracPi2_real,
    fracPi4_real, not_true_eq_false, not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and,
    and_true, ite_false, ite_true] $[$loc]?)

@[simp] theorem idx0 (a b c : ℝ) : Rs.idx #[a, b, c] 0 = a := rfl
@[simp] theorem idx1 (a b c : ℝ) : Rs.idx #[a, b, c] 1 = b := rfl
@[simp] theorem idx2 (a b c : ℝ) : Rs.idx #[a, b, c] 2 = c := rfl

theorem ite_error {ε β : Type} {p : Prop} [Decidable p] {e : ε} {b : Except ε β} {o : β}
    (h : (if p then .error e else b) = .ok o) : b = .ok o := by
  split at h
  · cases h
  · exact h

theorem ite_or {β : Type} {p : Prop} [Decidable p] {a b c : β} (h : (if p then a else b) = c) :
    p ∧ a = c ∨ ¬ p ∧ b = c := by
  split at h
  · exact .inl ⟨‹_›, h⟩
  · exact .inr ⟨‹_›, h⟩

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

end ProjModel.PaPersp

namespace ProjModel.Gen.projections.nsper

open Real PaPersp

/-- The perspective is refused exactly for a height of the eye that is not above 0. -/
theorem Perspective.pa_new_refused (frame : engine.Frame ℝ) (h z : ℝ) :
    (∃ e, Perspective.new frame h z = .error e) ↔ h ≤ 0 := by
  unfold Perspective.new
  pa_per
  by_cases hh : 0 < h
  · simp [hh, not_le.mpr hh]
  · simp [hh, not_lt.mp hh]

/-- What `new` stores, for the two directions of the local frame. -/
theorem Perspective.pa_new_unit (frame : engine.Frame ℝ) (h z : ℝ) (p : Perspective ℝ)
    (ok : Perspective.new frame h z = .ok p) :
    0 < p.h ∧ p.sin_phi0 ^ 2 + p.cos_phi0 ^ 2 = 1 ∧ p.frame = frame ∧ ∃ a b c, p.origin = #[a, b, c] := by
  unfold Perspective.new at ok
  pa_per at ok
  split at ok
  · cases ok
  rename_i hh
  simp only [Except.ok.injEq] at ok
  subst ok
  exact ⟨by simpa using hh, sin_sq_add_cos_sq _, rfl, _, _, _, rfl⟩

/-- East, north, up to geocentric is a rigid motion that takes 0 to the origin of the projection. -/
theorem Perspective.pa_geocentric_rigid (p : Perspective ℝ) (hu : p.sin_phi0 ^ 2 + p.cos_phi0 ^ 2 = 1)
    (e n u e' n' u' : ℝ) :
    let a := Perspective.geocentric p #[e, n, u]
    let b := Perspective.geocentric p #[e', n', u']
    (Rs.idx a 0 - Rs.idx b 0) ^ 2 + (Rs.idx a 1 - Rs.idx b 1) ^ 2 + (Rs.idx a 2 - Rs.idx b 2) ^ 2 =
        (e - e') ^ 2 + (n - n') ^ 2 + (u - u') ^ 2 ∧
      Perspective.geocentric p #[0, 0, 0] = #[Rs.idx p.origin 0, Rs.idx p.origin 1, Rs.idx p.origin 2] := by
  unfold Perspective.geocentric
  simp only [Id.run, idx0, idx1, idx2]
  pa_per
  constructor
  · simp only [idx0, idx1, idx2]
    linear_combination ((n - n') ^ 2 + (u - u') ^ 2) * hu
  · simp

/-- A place whose coordinates `prepare_forward` accepts is refused exactly when the eye does not see it. -/
theorem Perspective.pa_forward_refused (p : Perspective ℝ) (coord : engine.Coord ℝ) (lam phi X Y Z : ℝ)
    (hp : engine.prepare_forward p.frame coord.x coord.y = .ok (lam, phi))
    (hP : engine.geodetic_to_cartesian p.frame.earth lam phi coord.z = (X, Y, Z)) :
    Perspective.forward p coord = .error .OutsideDomain ↔ Perspective.sees p #[X, Y, Z] (vertical lam phi) = false := by
  unfold Perspective.forward
  simp only [hp]
  pa_per
  simp only [hP]
  split
  · rename_i h; simpa using h
  · rename_i h; simpa using h

/-- The geometry of the projection: the eye, the place and the point drawn, put back in the plane tangent at the origin,
are on one line. `k` is where on that line, the place being at 1; the only case left out is a place at the very height of
the eye, whose line never meets the plane. -/
theorem Perspective.pa_forward_central (p : Perspective ℝ) (hu : p.sin_phi0 ^ 2 + p.cos_phi0 ^ 2 = 1)
    (hm : p.frame.to_meter * p.frame.fr_meter = 1)
    (coord out : engine.Coord ℝ) (lam phi X Y Z : ℝ)
    (hp : engine.prepare_forward p.frame coord.x coord.y = .ok (lam, phi))
    (hP : engine.geodetic_to_cartesian p.frame.earth lam phi coord.z = (X, Y, Z))
    (ok : Perspective.forward p coord = .ok out) :
    let up := (X - Rs.idx p.origin 0) * p.cos_phi0 + (Z - Rs.idx p.origin 2) * p.sin_phi0
    let eye := p.viewpoint
    let drawn := Perspective.geocentric p #[p.frame.to_meter * out.x - p.frame.x0, p.frame.to_meter * out.y - p.frame.y0, 0]
    let k := p.h / (p.h - up)
    up ≠ p.h →
      Rs.idx drawn 0 = Rs.idx eye 0 + k * (X - Rs.idx eye 0) ∧ Rs.idx drawn 1 = Rs.idx eye 1 + k * (Y - Rs.idx eye 1) ∧
        Rs.idx drawn 2 = Rs.idx eye 2 + k * (Z - Rs.idx eye 2) := by
  intro up eye drawn k hne
  unfold Perspective.forward Perspective.up at ok
  simp only [hp] at ok
  pa_per at ok
  simp only [hP, idx0, idx1, idx2] at ok
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  have hk : k * (p.h - up) = p.h := div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)
  have hx : p.frame.to_meter * out.x - p.frame.x0 = k * (Y - Rs.idx p.origin 1) := by
    rw [← ok]; linear_combination (k * (Y - Rs.idx p.origin 1) + p.frame.x0) * hm
  have hy : p.frame.to_meter * out.y - p.frame.y0 =
      k * ((Z - Rs.idx p.origin 2) * p.cos_phi0 - (X - Rs.idx p.origin 0) * p.sin_phi0) := by
    rw [← ok]
    linear_combination (k * ((Z - Rs.idx p.origin 2) * p.cos_phi0 - (X - Rs.idx p.origin 0) * p.sin_phi0) + p.frame.y0) * hm
  have he : eye = Perspective.viewpoint p := rfl
  have hd : drawn = Perspective.geocentric p #[k * (Y - Rs.idx p.origin 1),
      k * ((Z - Rs.idx p.origin 2) * p.cos_phi0 - (X - Rs.idx p.origin 0) * p.sin_phi0), 0] := by
    rw [← hx, ← hy]
  rw [he, hd]
  unfold Perspective.viewpoint Perspective.geocentric
  simp only [Id.run]
  pa_per
  simp only [idx0, idx1, idx2]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination p.cos_phi0 * hk + k * (X - Rs.idx p.origin 0) * hu
  · ring
  · linear_combination p.sin_phi0 * hk + k * (Z - Rs.idx p.origin 2) * hu

/-- What the inverse answers is a place whose ellipsoidal height is the one asked to `CLOSE` = 1e-7 m, met on the line from
the eye through the point of the plane that is asked, and that the eye sees. -/
theorem Perspective.pa_inverse_on_ray (p : Perspective ℝ) (coord out : engine.Coord ℝ)
    (ok : Perspective.inverse p coord = .ok out) :
    let height := p.frame.vto_meter * coord.z - p.frame.z0
    let eye := p.viewpoint
    let plane := Perspective.geocentric p #[p.frame.to_meter * coord.x - p.frame.x0, p.frame.to_meter * coord.y - p.frame.y0, 0]
    ∃ along lam phi found, engine.cartesian_to_geodetic p.frame.earth
        (Rs.idx eye 0 + along * (Rs.idx plane 0 - Rs.idx eye 0)) (Rs.idx eye 1 + along * (Rs.idx plane 1 - Rs.idx eye 1))
        (Rs.idx eye 2 + along * (Rs.idx plane 2 - Rs.idx eye 2)) = (lam, phi, found) ∧
      |found - height| < 1e-7 ∧ (out.x, out.y) = engine.finish_angular p.frame lam phi ∧ out.z = height ∧
        Perspective.sees p #[Rs.idx eye 0 + along * (Rs.idx plane 0 - Rs.idx eye 0), Rs.idx eye 1 + along * (Rs.idx plane 1 - Rs.idx eye 1),
          Rs.idx eye 2 + along * (Rs.idx plane 2 - Rs.idx eye 2)] (vertical lam phi) = true ∧
        out.t = coord.t := by
  intro height eye plane
  have h7 : (1e-7 : ℝ) = 1.0e-7 := by norm_num
  unfold Perspective.inverse at ok
  pa_per at ok
  simp only [idx0, idx1, idx2] at ok
  replace ok := ite_error ok
  split at ok
  · cases ok
  rename_i r hr
  rw [← Array.forIn_toList] at hr
  have := list_inv _ _ (fun s => s.1 = none) (fun s => ∃ v, s.1 = some v ∧
    ∃ along lam phi found, engine.cartesian_to_geodetic p.frame.earth
        (Rs.idx eye 0 + along * (Rs.idx plane 0 - Rs.idx eye 0)) (Rs.idx eye 1 + along * (Rs.idx plane 1 - Rs.idx eye 1))
        (Rs.idx eye 2 + along * (Rs.idx plane 2 - Rs.idx eye 2)) = (lam, phi, found) ∧
      |found - height| < 1e-7 ∧ (v.x, v.y) = engine.finish_angular p.frame lam phi ∧ v.z = height ∧
        Perspective.sees p #[Rs.idx eye 0 + along * (Rs.idx plane 0 - Rs.idx eye 0), Rs.idx eye 1 + along * (Rs.idx plane 1 - Rs.idx eye 1),
          Rs.idx eye 2 + along * (Rs.idx plane 2 - Rs.idx eye 2)] (vertical lam phi) = true ∧
        v.t = coord.t) ?_ ?_ _ _ rfl hr
  · clear hr
    obtain ⟨r1, r2⟩ := r
    rcases this with h | ⟨v, h, hv⟩
    · simp only at h
      subst h
      cases ok
    · simp only at h
      subst h
      simp only [Except.ok.injEq] at ok
      exact ok ▸ hv
  · clear hr
    intro _ s s' hs hf
    rcases ite_or hf with ⟨-, hf⟩ | ⟨-, hf⟩
    · rcases ite_or hf with ⟨-, hf⟩ | ⟨-, hf⟩ <;> cases hf
    · simp only [Except.ok.injEq, ForInStep.yield.injEq] at hf
      exact hf ▸ rfl
  · clear hr
    intro _ s s' hs hf
    rcases ite_or hf with ⟨hc, hf⟩ | ⟨-, hf⟩
    · rcases ite_or hf with ⟨-, hf⟩ | ⟨seen, hf⟩
      · cases hf
      simp only [Except.ok.injEq, ForInStep.done.injEq] at hf
      subst hf
      exact ⟨_, rfl, s.2, _, _, _, rfl, by rw [h7]; exact hc, rfl, rfl, not_not.mp seen, rfl⟩
    · cases hf

end ProjModel.Gen.projections.nsper

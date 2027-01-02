import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame

/-! # What the written offsets, scale and units become in a `Frame`, and in a classic step -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.engine.ParamG5

open LotC ellipsoid

/-- The scale key that is read: `+k_0` when written, else `+k`. -/
noncomputable def scaleKey (p : Params) : String := if Params.flag (α := ℝ) p "k_0" then "k_0" else "k"

private theorem past_refusal {c : Prop} [Decidable c] {e : CreateError} {x : Except CreateError (Frame ℝ)} {f : Frame ℝ}
    (h : (if c then .error e else x) = .ok f) : ¬c ∧ x = .ok f := by
  by_cases hc : c
  · rw [if_pos hc] at h; cases h
  · exact ⟨hc, by rwa [if_neg hc] at h⟩

set_option hygiene false in
local macro "frame_close" : tactic => `(tactic| (
  cases h9 : Params.number (α := ℝ) p "x_0" with
  | error err => simp only [h9] at h; cases h
  | ok x0 =>
  simp only [h9] at h
  cases h10 : Params.number (α := ℝ) p "y_0" with
  | error err => simp only [h10] at h; cases h
  | ok y0 =>
  simp only [h10] at h
  cases h11 : Params.number (α := ℝ) p "z_0" with
  | error err => simp only [h11] at h; cases h
  | ok z0 =>
  simp only [h11] at h
  cases h
  exact ⟨⟨x0, rfl, by rw [z]⟩, ⟨y0, rfl, by rw [z]⟩, ⟨z0, rfl, by rw [z]⟩, rfl, by rw [o], by first | rw [o] | simp [o],
    V1, V2, rfl, rfl, K1, K2⟩))

set_option hygiene false in
local macro "frame_end" : tactic => `(tactic| (
  cases h6 : prime_meridian (α := ℝ) p with
  | error err => simp only [h6] at h; cases h
  | ok pm =>
  simp only [h6] at h
  cases h7 : spherify p earth0 with
  | error err => simp only [h7] at h; cases h
  | ok earth1 =>
  simp only [h7] at h
  by_cases f4 : Params.flag (α := ℝ) p "lon_wrap" = true
  · rw [if_pos f4] at h
    cases h8 : Params.radians (α := ℝ) p "lon_wrap" with
    | error err => simp only [h8] at h; cases h
    | ok o8 =>
      simp only [h8] at h
      obtain ⟨c3, h⟩ := past_refusal h
      frame_close
  · rw [if_neg f4] at h
    frame_close))

set_option hygiene false in
local macro "frame_tail" : tactic => `(tactic| (
  obtain ⟨c2, h⟩ := past_refusal h
  cases h4 : linear_unit (α := ℝ) p "units" "to_meter" with
  | error err => simp only [h4] at h; cases h
  | ok tm =>
  simp only [h4] at h
  by_cases f3 : Params.flag (α := ℝ) p "vunits" = true ∨ Params.flag (α := ℝ) p "vto_meter" = true
  · rw [if_pos f3] at h
    cases h12 : linear_unit (α := ℝ) p "vunits" "vto_meter" with
    | error err => simp only [h12] at h; cases h
    | ok vm =>
      simp only [h12] at h
      have V1 : (Params.flag (α := ℝ) p "vunits" = false ∧ Params.flag (α := ℝ) p "vto_meter" = false) → vm = tm :=
        fun c => by rcases f3 with f3 | f3 <;> simp [c.1, c.2] at f3
      have V2 : (Params.flag (α := ℝ) p "vunits" = true ∨ Params.flag (α := ℝ) p "vto_meter" = true) →
          Except.ok vm = (Except.ok vm : Except CreateError ℝ) := fun _ => rfl
      frame_end
  · rw [if_neg f3] at h
    have V1 : (Params.flag (α := ℝ) p "vunits" = false ∧ Params.flag (α := ℝ) p "vto_meter" = false) → tm = tm :=
      fun _ => rfl
    have V2 : (Params.flag (α := ℝ) p "vunits" = true ∨ Params.flag (α := ℝ) p "vto_meter" = true) →
        linear_unit (α := ℝ) p "vunits" "vto_meter" = .ok tm := fun c => (f3 c).elim
    frame_end))

/-- A successful `Frame::from_params` keeps the written values: offsets in metres (not converted by the unit),
`k_0` before `k` with default 1, and the vertical unit equal to the horizontal one unless `+vunits` or
`+vto_meter` is written. -/
theorem frame_keeps (p : Params) (f : Frame ℝ) (h : Frame.from_params (α := ℝ) p = .ok f) :
    (∃ x, Params.number (α := ℝ) p "x_0" = .ok x ∧ f.x0 = x.getD 0) ∧
    (∃ y, Params.number (α := ℝ) p "y_0" = .ok y ∧ f.y0 = y.getD 0) ∧
    (∃ z, Params.number (α := ℝ) p "z_0" = .ok z ∧ f.z0 = z.getD 0) ∧
    linear_unit (α := ℝ) p "units" "to_meter" = .ok f.to_meter ∧
    f.fr_meter = 1 / f.to_meter ∧ f.vfr_meter = 1 / f.vto_meter ∧
    ((Params.flag (α := ℝ) p "vunits" = false ∧ Params.flag (α := ℝ) p "vto_meter" = false) →
      f.vto_meter = f.to_meter) ∧
    ((Params.flag (α := ℝ) p "vunits" = true ∨ Params.flag (α := ℝ) p "vto_meter" = true) →
      linear_unit (α := ℝ) p "vunits" "vto_meter" = .ok f.vto_meter) ∧
    f.over = Params.is_on (α := ℝ) p "over" ∧
    prime_meridian (α := ℝ) p = .ok f.from_greenwich ∧
    ((Params.flag (α := ℝ) p "k_0" = true ∨ Params.flag (α := ℝ) p "k" = true) →
      ∃ k, Params.number (α := ℝ) p (scaleKey p) = .ok k ∧ f.k0 = k.getD 1) ∧
    ((Params.flag (α := ℝ) p "k_0" = false ∧ Params.flag (α := ℝ) p "k" = false) → f.k0 = 1) := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have o : (1.0 : ℝ) = 1 := by norm_num
  unfold Frame.from_params at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  case' h_1 => replace h := (past_refusal h).2
  all_goals
    cases h1 : earth_from_params (α := ℝ) p with
    | error err => simp only [h1] at h; cases h
    | ok earth0 =>
    simp only [h1] at h
    cases h2 : Params.radians (α := ℝ) p "lon_0" with
    | error err => simp only [h2] at h; cases h
    | ok o1 =>
    simp only [h2] at h
    cases h3 : Params.radians (α := ℝ) p "lat_0" with
    | error err => simp only [h3] at h; cases h
    | ok o2 =>
    simp only [h3] at h
    obtain ⟨c1, h⟩ := past_refusal h
    by_cases f1 : Params.flag (α := ℝ) p "k_0" = true
    · rw [if_pos f1] at h
      cases h5 : Params.number (α := ℝ) p "k_0" with
      | error err => simp only [h5] at h; cases h
      | ok o5 =>
        simp only [h5] at h
        have K1 : (Params.flag (α := ℝ) p "k_0" = true ∨ Params.flag (α := ℝ) p "k" = true) →
            ∃ k, Params.number (α := ℝ) p (scaleKey p) = .ok k ∧ o5.getD 1.0 = k.getD 1 :=
          fun _ => ⟨o5, by simp [scaleKey, f1, h5], by rw [o]⟩
        have K2 : (Params.flag (α := ℝ) p "k_0" = false ∧ Params.flag (α := ℝ) p "k" = false) →
            o5.getD 1.0 = 1 := fun c => absurd f1 (by rw [c.1]; simp)
        frame_tail
    · rw [if_neg f1] at h
      by_cases f2 : Params.flag (α := ℝ) p "k" = true
      · rw [if_pos f2] at h
        cases h5 : Params.number (α := ℝ) p "k" with
        | error err => simp only [h5] at h; cases h
        | ok o5 =>
          simp only [h5] at h
          have K1 : (Params.flag (α := ℝ) p "k_0" = true ∨ Params.flag (α := ℝ) p "k" = true) →
              ∃ k, Params.number (α := ℝ) p (scaleKey p) = .ok k ∧ o5.getD 1.0 = k.getD 1 :=
            fun _ => ⟨o5, by simp [scaleKey, f1, h5], by rw [o]⟩
          have K2 : (Params.flag (α := ℝ) p "k_0" = false ∧ Params.flag (α := ℝ) p "k" = false) →
              o5.getD 1.0 = 1 := fun c => absurd f2 (by rw [c.2]; simp)
          frame_tail
      · rw [if_neg f2] at h
        have K1 : (Params.flag (α := ℝ) p "k_0" = true ∨ Params.flag (α := ℝ) p "k" = true) →
            ∃ k, Params.number (α := ℝ) p (scaleKey p) = .ok k ∧ (1.0 : ℝ) = k.getD 1 :=
          fun c => (c.elim f1 f2).elim
        have K2 : (Params.flag (α := ℝ) p "k_0" = false ∧ Params.flag (α := ℝ) p "k" = false) →
            (1.0 : ℝ) = 1 := fun _ => o
        frame_tail

/-- In a classic step on such a frame, the written `x_0`, `y_0` are metres added before the unit
conversion: the output times `to_meter` is `a X + x_0`, `(X, Y)` what the kernel returns. -/
theorem classic_offsets (p : Params) (self : Classic ℝ) (h : Frame.from_params (α := ℝ) p = .ok self.frame)
    (c out : Coord ℝ) (ho : Classic.forward self c = .ok out) :
    ∃ lam phi X Y x0 y0,
      prepare_forward self.frame c.x c.y = .ok (lam, phi) ∧ self.kernel.forward lam phi = .ok (X, Y) ∧
      Params.number (α := ℝ) p "x_0" = .ok x0 ∧ Params.number (α := ℝ) p "y_0" = .ok y0 ∧
      out.x * self.frame.to_meter = self.frame.earth.a * X + x0.getD 0 ∧
      out.y * self.frame.to_meter = self.frame.earth.a * Y + y0.getD 0 := by
  obtain ⟨⟨x0, hx, ex⟩, ⟨y0, hy, ey⟩, -, -, efr, -⟩ := frame_keeps p _ h
  have htm : self.frame.to_meter ≠ 0 := (Frame.from_params_sound p _ h).2.2.2.1.ne'
  unfold Classic.forward at ho
  simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, if_false, bind, Except.bind, pure, Except.pure] at ho
  cases hp : prepare_forward self.frame c.x c.y with
  | error e => rw [hp] at ho; cases ho
  | ok q =>
    obtain ⟨lam, phi⟩ := q
    rw [hp] at ho
    simp only at ho
    cases hk : self.kernel.forward lam phi with
    | error e => rw [hk] at ho; cases ho
    | ok w =>
      obtain ⟨X, Y⟩ := w
      rw [hk] at ho
      simp only [Except.ok.injEq] at ho
      subst ho
      refine ⟨lam, phi, X, Y, x0, y0, rfl, hk, hx, hy, ?_, ?_⟩
      · simp only [num_mul, num_add, efr, ex, Ellipsoid.a']
        field_simp
      · simp only [num_mul, num_add, efr, ey, Ellipsoid.a']
        field_simp

end ProjModel.Gen.engine.ParamG5

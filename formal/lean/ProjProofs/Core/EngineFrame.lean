import ProjProofs.LemmasC
import ProjProofs.Core.Ellipsoid
import ProjModel.Gen.engine.s01

/-! # What `Frame::from_params` puts in the frame: the facts the round trips of the steps assume -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.engine

open LotC ellipsoid

private theorem mapError_valid {o : Ellipsoid ℝ} {a es : ℝ}
    (h : Except.mapError (ell_err (α := ℝ)) (Ellipsoid.try_from_a_es a es) = .ok o) : o.Valid := by
  cases hb : Ellipsoid.try_from_a_es a es with
  | error e => rw [hb] at h; cases h
  | ok x =>
    rw [hb] at h
    cases h
    exact ((Ellipsoid.try_from_a_es_spec a es).1 _ hb).1

private theorem past_refusal {c : Prop} [Decidable c] {e : CreateError} {x : Except CreateError (Frame ℝ)} {f : Frame ℝ}
    (h : (if c then .error e else x) = .ok f) : ¬c ∧ x = .ok f := by
  by_cases hc : c
  · rw [if_pos hc] at h; cases h
  · exact ⟨hc, by rwa [if_neg hc] at h⟩

/-- A unit factor that is accepted is positive. -/
theorem linear_unit_pos (params : Params) (u m : String) (v : ℝ) (h : linear_unit params u m = .ok v) : 0 < v := by
  unfold linear_unit at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       rename_i c
       simp only [num_gt, not_not, show (0.0 : ℝ) = 0 by norm_num] at c
       exact c)

/-- The ellipsoid of `pj_init` satisfies the relations of an ellipsoid. -/
theorem earth_from_params_valid (params : Params) (e : Ellipsoid ℝ) (h : earth_from_params params = .ok e) : e.Valid := by
  have given : ∀ e' : Ellipsoid ℝ, given_ellipsoid params = .ok e' → e'.Valid := by
    intro e' h
    unfold given_ellipsoid at h
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | exact mapError_valid h
      | (cases h; exact mapError_valid (by assumption))
  unfold earth_from_params at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact given _ h
    | exact mapError_valid h
    | (cases h; exact mapError_valid (by assumption))

/-- Spherification keeps an ellipsoid an ellipsoid. -/
theorem spherify_valid (params : Params) (earth out : Ellipsoid ℝ) (phi0 : ℝ) (v : earth.Valid)
    (h : spherify params earth phi0 = .ok out) : out.Valid := by
  unfold spherify at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact mapError_valid h
    | (cases h; exact v)
    | (cases h; exact mapError_valid (by assumption))

set_option hygiene false in
local macro "frame_close" : tactic => `(tactic| (
  cases h9 : Params.number (α := ℝ) params "x_0" with
  | error err => simp only [h9] at h; cases h
  | ok x0 =>
  simp only [h9] at h
  cases h10 : Params.number (α := ℝ) params "y_0" with
  | error err => simp only [h10] at h; cases h
  | ok y0 =>
  simp only [h10] at h
  cases h11 : Params.number (α := ℝ) params "z_0" with
  | error err => simp only [h11] at h; cases h
  | ok z0 =>
  simp only [h11] at h
  cases h
  exact ⟨hv1, hk, hphi, htm, inv _ htm, inv _ (by first | exact hvm | exact htm), one, fun c hc' => by cases hc' <;> exact hc, rfl⟩))

set_option hygiene false in
local macro "frame_end" : tactic => `(tactic| (
  cases h6 : prime_meridian (α := ℝ) params with
  | error err => simp only [h6] at h; cases h
  | ok pm =>
  simp only [h6] at h
  cases h7 : spherify params earth0 (o2.getD 0.0) with
  | error err => simp only [h7] at h; cases h
  | ok earth1 =>
  simp only [h7] at h
  have hv1 := spherify_valid params earth0 earth1 _ (earth_from_params_valid params earth0 h1) h7
  have hphi : |o2.getD 0.0| ≤ Real.pi / 2 := by
    simpa only [num_abs, fracPi2_real, gt_iff_lt, not_lt] using c1
  have inv : ∀ q : ℝ, 0 < q → (1.0 / q) * q = 1 := fun q hq => by
    rw [show (1.0 : ℝ) = 1 by norm_num, one_div, inv_mul_cancel₀ hq.ne']
  have one : earth1.one_es = 1 - earth1.es := by
    simp only [Ellipsoid.one_es, num_sub]
    rw [show (1.0 : ℝ) = 1 by norm_num]
  by_cases f4 : Params.flag (α := ℝ) params "lon_wrap" = true
  · rw [if_pos f4] at h
    cases h8 : Params.radians (α := ℝ) params "lon_wrap" with
    | error err => simp only [h8] at h; cases h
    | ok o8 =>
      simp only [h8] at h
      obtain ⟨c3, h⟩ := past_refusal h
      have hc : |o8.getD 0.0| < 20 * Real.pi := by
        have := not_not.mp c3
        simpa only [num_abs, num_mul, num_pi, show (20.0 : ℝ) = 20 by norm_num] using this
      frame_close
  · rw [if_neg f4] at h
    frame_close))

set_option hygiene false in
local macro "frame_tail" : tactic => `(tactic| (
  obtain ⟨c2, h⟩ := past_refusal h
  have hk : (0 : ℝ) < _ := lt_of_eq_of_lt (by norm_num) (not_le.mp c2)
  cases h4 : linear_unit (α := ℝ) params "units" "to_meter" with
  | error err => simp only [h4] at h; cases h
  | ok tm =>
  simp only [h4] at h
  have htm := linear_unit_pos params _ _ tm h4
  by_cases f3 : Params.flag (α := ℝ) params "vunits" = true ∨ Params.flag (α := ℝ) params "vto_meter" = true
  · rw [if_pos f3] at h
    cases h5 : linear_unit (α := ℝ) params "vunits" "vto_meter" with
    | error err => simp only [h5] at h; cases h
    | ok vm =>
      simp only [h5] at h
      have hvm := linear_unit_pos params _ _ vm h5
      frame_end
  · rw [if_neg f3] at h
    frame_end))

/-- A frame built from parameters: an ellipsoid, `k0 > 0`, `lat_0` at most a right angle, unit factors that are positive and
inverse of each other, a bounded `lon_wrap`, and points that are prepared. -/
theorem Frame.from_params_sound (params : Params) (f : Frame ℝ) (h : Frame.from_params params = .ok f) :
    f.earth.Valid ∧ 0 < f.k0 ∧ |f.phi0| ≤ Real.pi / 2 ∧ 0 < f.to_meter ∧ f.fr_meter * f.to_meter = 1 ∧
      f.vfr_meter * f.vto_meter = 1 ∧ f.factor_one_es = 1 - f.earth.es ∧ (∀ c, f.lon_wrap = some c → |c| < 20 * Real.pi) ∧
      f.prepare = .Run := by
  unfold Frame.from_params at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  case' h_1 => replace h := (past_refusal h).2
  all_goals
    cases h1 : earth_from_params (α := ℝ) params with
    | error err => simp only [h1] at h; cases h
    | ok earth0 =>
    simp only [h1] at h
    cases h2 : Params.radians (α := ℝ) params "lon_0" with
    | error err => simp only [h2] at h; cases h
    | ok o1 =>
    simp only [h2] at h
    cases h3 : Params.radians (α := ℝ) params "lat_0" with
    | error err => simp only [h3] at h; cases h
    | ok o2 =>
    simp only [h3] at h
    obtain ⟨c1, h⟩ := past_refusal h
    by_cases f1 : Params.flag (α := ℝ) params "k_0" = true
    · rw [if_pos f1] at h
      cases hn : Params.number (α := ℝ) params "k_0" with
      | error err => simp only [hn] at h; cases h
      | ok o3 =>
        simp only [hn] at h
        frame_tail
    · rw [if_neg f1] at h
      by_cases f2 : Params.flag (α := ℝ) params "k" = true
      · rw [if_pos f2] at h
        cases hn : Params.number (α := ℝ) params "k" with
        | error err => simp only [hn] at h; cases h
        | ok o3 =>
          simp only [hn] at h
          frame_tail
      · rw [if_neg f2] at h
        frame_tail

end ProjModel.Gen.engine

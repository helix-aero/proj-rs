import ProjProofs.Projections.Topocentric
import ProjProofs.LemmasB
import ProjModel.Gen.projections.topocentric.s02

/-! # `topocentric`: what `build` stores and refuses -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.topocentric

open LotC Gen.engine

/-- A successful `build` stores the sines and cosines of one longitude and latitude: the hypothesis `Topo.At` of the
round trips and of the isometry. With `lon_0` the origin is the geocentric image of `(lon_0, lat_0, h_0)`. -/
theorem build_at (params : Params) (frame : Frame ℝ) (st : Step ℝ) (h : build "topocentric" params frame = .ok (some st)) :
    ∃ o : Topo ℝ, st = o.toStep ∧ (∃ lam phi, o.At lam phi) ∧
      (Params.flag (α := ℝ) params "X_0" = false → o.At frame.lam0 frame.phi0 ∧ ∃ h0 : ℝ,
        geodetic_to_cartesian frame.earth frame.lam0 frame.phi0 h0 = (o.x0, o.y0, o.z0)) := by
  unfold build at h
  simp only [ne_eq, not_true, ite_false] at h
  cases hx : Params.flag (α := ℝ) params "X_0" <;> cases hy : Params.flag (α := ℝ) params "Y_0" <;>
    cases hz : Params.flag (α := ℝ) params "Z_0" <;> cases hl : Params.flag (α := ℝ) params "lon_0" <;>
    cases hb : Params.flag (α := ℝ) params "lat_0" <;> cases hh : Params.flag (α := ℝ) params "h_0" <;>
    simp [hx, hy, hz, hl, hb, hh, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  all_goals
    first
    | (cases n1 : Params.number (α := ℝ) params "h_0" with
        | error e => simp [n1] at h
        | ok v =>
          simp only [n1, Except.ok.injEq, Option.some.injEq] at h
          exact ⟨_, h.symm, ⟨_, _, rfl, rfl, rfl, rfl⟩, fun _ => ⟨⟨rfl, rfl, rfl, rfl⟩, _, rfl⟩⟩)
    | (cases n1 : Params.number (α := ℝ) params "X_0" with
        | error e => simp [n1] at h
        | ok v1 =>
        cases n2 : Params.number (α := ℝ) params "Y_0" with
        | error e => simp [n1, n2] at h
        | ok v2 =>
        cases n3 : Params.number (α := ℝ) params "Z_0" with
        | error e => simp [n1, n2, n3] at h
        | ok v3 =>
          simp only [n1, n2, n3, Except.ok.injEq, Option.some.injEq] at h
          exact ⟨_, h.symm, ⟨_, _, rfl, rfl, rfl, rfl⟩, fun c => by simp at c⟩)

/-- Without `X_0` nor `lon_0`, or with keys of both forms of origin, `build` refuses. -/
theorem build_refuses (params : Params) (frame : Frame ℝ)
    (h : (Params.flag (α := ℝ) params "X_0" = false ∧ Params.flag (α := ℝ) params "lon_0" = false) ∨
      (Params.flag (α := ℝ) params "X_0" = true ∧ Params.flag (α := ℝ) params "lon_0" = true)) :
    ∃ e, build "topocentric" params frame = .error e := by
  unfold build
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [h1, h2, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

end ProjModel.Gen.projections.topocentric

import ProjProofs.Core.Ellipsoid
import ProjModel.Gen.projections.s2.s02

/-! # `s2`: what `build` stores -/

namespace ProjModel.Gen.projections.s2

/-- What `build` stores: the frame it was given, the face of its origin, and the quadratic map when `+UVtoST` is absent. -/
theorem build_ok (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ)
    (h : Gen.engine.Params.text (α := ℝ) params "UVtoST" = none) :
    build "s2" params frame = .ok (some (S2.toStep ⟨frame, face_from_origin frame.phi0 frame.lam0, .Quadratic⟩)) := by
  unfold build
  rw [h]
  rfl

/-- A `+UVtoST` other than the four names is refused. -/
theorem build_refuses (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (v : String)
    (h : Gen.engine.Params.text (α := ℝ) params "UVtoST" = some v)
    (h1 : v ≠ "quadratic") (h2 : v ≠ "linear") (h3 : v ≠ "tangent") (h4 : v ≠ "none") :
    ∃ e, build "s2" params frame = .error e := by
  unfold build
  rw [h]
  simp only [ne_eq, not_true_eq_false, ite_false]
  exact ⟨_, rfl⟩

end ProjModel.Gen.projections.s2

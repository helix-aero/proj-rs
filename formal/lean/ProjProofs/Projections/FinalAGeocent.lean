import ProjProofs.Core.EngineSteps
import ProjProofs.Core.EngineFrame

/-! # `+proj=geocent` under `+break_cs2cs_recursion`, from its parameters -/

namespace ProjModel.Gen.projections.FinalA

open ProjModel.Gen.engine

/-- The step built is the identity on angles, in both directions: longitude and latitude come back, the height comes
back as `vto_meter * z - z_0` (so `z` itself exactly when `vto_meter = 1` and `z_0 = 0`). -/
theorem geocent_identity_final (params : Params) (f : Frame ℝ) (st : Step ℝ)
    (hf : Frame.from_params params = .ok f) (hrec : Params.flag (α := ℝ) params "break_cs2cs_recursion" = true)
    (hb : build_geocent params f = .ok st) (hg : f.geoc = false) (c d : Coord ℝ)
    (hx : |c.x| < Real.pi - 1.0e-12) (hy : |c.y| ≤ Real.pi / 2) (ok : st.forward c = .ok d) :
    st.inverse d = .ok { c with z := f.vto_meter * c.z - f.z0 } := by
  obtain ⟨-, -, -, -, hu, -, -, -, hr⟩ := Frame.from_params_sound params f hf
  have e : st = GeocentIdentity.toStep ({ frame := f } : GeocentIdentity ℝ) := by
    unfold build_geocent at hb
    simp only [hrec, if_true, pure, Except.pure, Except.ok.injEq] at hb
    exact hb.symm
  subst e
  exact GeocentIdentity.round_trip { frame := f } c d hu hr hg hx hy ok

end ProjModel.Gen.projections.FinalA

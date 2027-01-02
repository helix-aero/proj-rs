import ProjProofs.Projections.Z3Steps
import ProjProofs.Core.Z3Latitude
import ProjProofs.Projections.Z2WrapFinal

/-! # The angular steps as their parameters build them, there and back, for every longitude

`+lon_0`, `+pm`, `+lon_wrap`, `+over`, `+geoc`, units: whatever `Frame::from_params` accepts. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

/-- `+proj=longlat`. -/
theorem z3_longlat_built (params p : Params) (f : Frame ℝ) (st : Step ℝ) (hf : Frame.from_params params = .ok f)
    (hb : build_longlat p f = .ok st) (c q : Coord ℝ) (ok : st.forward c = .ok q) :
    ∃ d, st.inverse q = .ok d ∧ Z3Back f (0 - f.from_greenwich - f.lam0) c d := by
  obtain ⟨h1, h2, -⟩ := z2_wrap_frame_built params f hf
  cases hb
  exact z3_longlat ⟨f⟩ c q h1 h2 ok

/-- `+proj=geogoffset`. -/
theorem z3_geogoffset_built (params p : Params) (f : Frame ℝ) (a : Gen.projections.affine.Affine ℝ)
    (hf : Frame.from_params params = .ok f) (hb : Gen.projections.affine.geogoffset_from p f = .ok a) (c q : Coord ℝ)
    (ok : a.toStep.forward c = .ok q) :
    ∃ d, a.toStep.inverse q = .ok d ∧ Z3Back f (a.off.x - f.from_greenwich - f.lam0) c d := by
  obtain ⟨h1, h2, -⟩ := z2_wrap_frame_built params f hf
  obtain ⟨ha, rfl, hfw, hrv, ht, -⟩ := Gen.projections.affine.geogoffset_from_spec p f a hb
  exact z3_geogoffset a ha hfw hrv ht c q h1 h2 ok

/-- `+proj=geoc`: forward then inverse. -/
theorem z3_geoc_built (params p : Params) (f : Frame ℝ) (st : Step ℝ) (hf : Frame.from_params params = .ok f)
    (hb : Gen.projections.spheroid.build "geoc" p f = .ok (some st)) (c q : Coord ℝ) (ok : st.forward c = .ok q) :
    ∃ d, st.inverse q = .ok d ∧ Z3Back f (0 - f.from_greenwich - f.lam0) c d := by
  obtain ⟨h1, h2, -, -, -, -, h3, h4⟩ := z2_wrap_frame_built params f hf
  cases hb
  exact z3_geoc ⟨f⟩ c q h1 h2 h3 h4 ok

/-- `+proj=geoc`: inverse then forward, for every latitude between the poles. -/
theorem z3_geoc_built_forth (params p : Params) (f : Frame ℝ) (st : Step ℝ) (hf : Frame.from_params params = .ok f)
    (hb : Gen.projections.spheroid.build "geoc" p f = .ok (some st)) (q : Coord ℝ) (hy : |q.y| ≤ π / 2)
    (hx : f.over = true → |q.x + f.from_greenwich + f.lam0| ≤ 10) :
    ∃ c r, st.inverse q = .ok c ∧ st.forward c = .ok r ∧ Z2WrapForth f 0 q { r with y := q.y } ∧
      |r.y - q.y| ≤ 1e-9 * (1 / f.earth.one_es - 1) := by
  obtain ⟨h1, h2, -, -, g0, g1, h3, h4⟩ := z2_wrap_frame_built params f hf
  cases hb
  obtain ⟨c, r, a1, a2, a3, -, a5⟩ := z3_geoc_forth ⟨f⟩ q h1 (by rw [mul_comm]; exact h2) g0 g1 h3 h4 hy hx
  exact ⟨c, r, a1, a2, a3, a5⟩

/-- `+proj=vertoffset`, without any condition, height included. -/
theorem z3_vertoffset_built (params p : Params) (f : Frame ℝ) (v : Gen.projections.affine.VertOffset ℝ)
    (hf : Frame.from_params params = .ok f) (hb : Gen.projections.affine.vertoffset_from p f = .ok v) (c q : Coord ℝ)
    (ok : v.toStep.forward c = .ok q) :
    ∃ d, v.toStep.inverse q = .ok d ∧ Z3Back f (f.lam0 - f.from_greenwich - f.lam0) c d := by
  obtain ⟨h1, h2, -⟩ := z2_wrap_frame_built params f hf
  obtain ⟨rfl, -⟩ := Gen.projections.affine.vertoffset_from_spec p f v hb
  exact z3_vertoffset v c q h1 h2 ok

end ProjModel

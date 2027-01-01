import ProjProofs.Projections.Laea
import ProjProofs.Projections.EllALaeaS
import ProjProofs.Projections.Z3Kernel

/-! # `laea` on a sphere from its parameters, there and back, at the edge of the turn too -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections

open Real LemmasB LotC

/-- `+proj=laea` on a sphere, the four aspects, for every longitude. With `+over` it must be within half a turn of the central meridian. -/
theorem z3_laea_sphere_any (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : laea.build "laea" params f = .ok (some st))
    (hes : f.earth.es = 0) (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| < π / 2)
    (hl : f.over = true → -π < c.x - f.from_greenwich - f.lam0 ∧ c.x - f.from_greenwich - f.lam0 ≤ π)
    (far : 1.0e-10 < √(((f.to_meter * d.x - f.x0) * f.earth.ra) ^ 2 + ((f.to_meter * d.y - f.y0) * f.earth.ra) ^ 2))
    (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  obtain ⟨-, hp, -⟩ := z3_frame_facts params f hf
  obtain ⟨o, hbo, built, -⟩ := laea.build_sphere params f hes hp
  have key : st = Gen.engine.classic_step f (laea.Laea.toKernel o) := by
    rcases hbo with h | h <;> (rw [h] at hb; cases hb; rfl)
  subst key
  refine z3_full_turns params f hf hg _ c d c.y hy.le hl (fun l i => ?_) ok fun l x y _ h1 h2 hF ex ey => ?_
  · show laea.Laea.forward o _ _ = laea.Laea.forward o _ _
    unfold laea.Laea.forward laea.Laea.forward_sphere laea.Laea.forward_ellipsoid
    simp only [num_sin, num_cos, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  cases hm : o.mode with
  | North => exact laea.Laea.round_trip_polar o built.1 (Or.inl hm) _ _ x y h1 h2 hy hF
  | South => exact laea.Laea.round_trip_polar o built.1 (Or.inr hm) _ _ x y h1 h2 hy hF
  | Oblique => exact laea.Laea.round_trip_oblique o built (Or.inl hm) _ _ x y h1 h2 hy (by rw [ex, ey]; exact far) hF
  | Equator => exact laea.Laea.round_trip_oblique o built (Or.inr hm) _ _ x y h1 h2 hy (by rw [ex, ey]; exact far) hF

end ProjModel.Gen.projections

import ProjProofs.Core.Infinite
import ProjProofs.Core.EngineFrame
import ProjProofs.Core.Frame
import ProjProofs.Projections.Sphere3
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.sphere3.s02
import ProjModel.Gen.engine.s03
import ProjProofs.Projections.Z3Kernel

/-! # `aitoff`, there and back

Each from its parameters: any `+lon_0`, `+pm`, `+lon_wrap`, with or without `+over`, no `+geoc`. `Z3Comes` says what comes back, for every
longitude up to 10 rad, the edge of its turn included. -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Gen.projections

section

open Real LemmasB LotC

/-- `+proj=aitoff` from the parameters. -/
theorem z3_aitoff (params : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (hf : Gen.engine.Frame.from_params params = .ok f) (hb : sphere3.build "aitoff" params f = .ok (some st))
    (hg : f.geoc = false) (c d : Gen.engine.Coord ℝ) (hy : |c.y| < π / 2)
    (h1 : -π < z3_lam f c.x) (h2 : z3_lam f c.x < π) (ok : st.forward c = .ok d) : Z3Comes st f c d c.y := by
  have e : st = Gen.engine.classic_step f (sphere3.Aitoff.toKernel { wintri := false, cosphi1 := 1.0 }) := by
    unfold sphere3.build at hb
    simp only [sphere3.step, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hb
    rw [← hb]
  subst e
  refine z3_full params f hf hg _ c d c.y hy.le ok fun x y hF _ _ => ?_
  exact sphere3.Aitoff.round_trip { wintri := false, cosphi1 := 1.0 } _ _ x y rfl hy h1 h2 hF

end

end ProjModel.Gen.projections

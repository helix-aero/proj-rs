-- Written by formal/extract from src/projections/eqc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.eqc.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.eqc.Eqc.forward {α : Type} [Num α] (self : (Gen.projections.eqc.Eqc α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let y := match self.meridian with | some meridian => (Gen.projmath.Meridian.forward (α := α) meridian phi) - self.origin | _ => phi - self.phi0; .ok (self.rc * lam, y))

end ProjModel

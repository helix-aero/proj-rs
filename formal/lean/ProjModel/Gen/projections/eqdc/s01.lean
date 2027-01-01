-- Written by formal/extract from src/projections/eqdc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.eqdc.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.eqdc.Eqdc.forward {α : Type} [Num α] (self : (Gen.projections.eqdc.Eqdc α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let along := match self.meridian with | some meridian => Gen.projmath.Meridian.forward (α := α) meridian phi | _ => phi; let rho := self.c - along; let angle := lam * self.n; .ok (rho * (Num.sin angle), self.rho0 - (rho * (Num.cos angle))))

end ProjModel

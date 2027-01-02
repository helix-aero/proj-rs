-- Written by formal/extract from src/projections/lcca.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.lcca.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.lcca.Lcca.forward {α : Type} [Num α] (self : (Gen.projections.lcca.Lcca α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let distance := (Gen.projmath.Meridian.forward (α := α) self.meridian phi) - self.m0; let radius := self.r0 - (distance * ((1.0 : α) + ((distance * distance) * self.c_coeff))); let angle := lam * self.cone; .ok ((self.k0 * radius) * (Num.sin angle), self.k0 * (self.r0 - (radius * (Num.cos angle)))))

end ProjModel

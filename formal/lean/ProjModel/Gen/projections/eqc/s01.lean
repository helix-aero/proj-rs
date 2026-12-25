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

@[nospecialize] def Gen.projections.eqc.Eqc.inverse {α : Type} [Num α] (self : (Gen.projections.eqc.Eqc α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  if Num.eq self.rc (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let phi := match self.meridian with | some meridian => Gen.projmath.Meridian.inverse (α := α) meridian (y + self.origin) | _ => y + self.phi0
  return (x / self.rc, phi)

@[nospecialize] def Gen.projections.eqc.Eqc.toKernel {α : Type} [Num α] (self : (Gen.projections.eqc.Eqc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.eqc.Eqc.forward (α := α) self, inverse := Gen.projections.eqc.Eqc.inverse (α := α) self }
  base

end ProjModel

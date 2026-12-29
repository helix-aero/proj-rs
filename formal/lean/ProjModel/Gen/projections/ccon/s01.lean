-- Written by formal/extract from src/projections/ccon.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.ccon.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.ccon.Ccon.forward {α : Type} [Num α] (self : (Gen.projections.ccon.Ccon α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  if (Num.abs (phi - self.phi1)) ≥ (Rs.fracPi2 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let radius := self.cot_phi1 - (Num.tan (phi - self.phi1))
  let angle := lam * self.sin_phi1
  return (radius * (Num.sin angle), self.cot_phi1 - (radius * (Num.cos angle)))

@[nospecialize] def Gen.projections.ccon.Ccon.inverse {α : Type} [Num α] (self : (Gen.projections.ccon.Ccon α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let side := Num.signum self.sin_phi1; let y'1 := self.cot_phi1 - y; let phi := self.phi1 - (Num.atan ((side * (Num.hypot x y'1)) - self.cot_phi1)); let lam := (Num.atan2 (side * x) (side * y'1)) / self.sin_phi1; .ok (lam, phi))

@[nospecialize] def Gen.projections.ccon.Ccon.toKernel {α : Type} [Num α] (self : (Gen.projections.ccon.Ccon α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.ccon.Ccon.forward (α := α) self, inverse := Gen.projections.ccon.Ccon.inverse (α := α) self }
  base

end ProjModel

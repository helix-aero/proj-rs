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

@[nospecialize] def Gen.projections.eqdc.Eqdc.inverse {α : Type} [Num α] (self : (Gen.projections.eqdc.Eqdc α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  y := self.rho0 - y
  let mut rho := Num.hypot x y
  if Num.eq rho (0.0 : α) then
    let phi := if self.n > (0.0 : α) then (Rs.fracPi2 : α) else (-(Rs.fracPi2 : α))
    return ((0.0 : α), phi)
  if self.n < (0.0 : α) then
    rho := -rho
    x := -x
    y := -y
  let mut phi := self.c - rho
  match self.meridian with
  | some meridian =>
    phi := Gen.projmath.Meridian.inverse (α := α) meridian phi
  | _ =>
    pure ()
  return ((Num.atan2 x y) / self.n, phi)

@[nospecialize] def Gen.projections.eqdc.Eqdc.toKernel {α : Type} [Num α] (self : (Gen.projections.eqdc.Eqdc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.eqdc.Eqdc.forward (α := α) self, inverse := Gen.projections.eqdc.Eqdc.inverse (α := α) self }
  base

end ProjModel

-- Written by formal/extract from src/projections/eqdc.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.engine
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.eqdc

def KEYS {α : Type} [Num α] : (Array String) :=
  #["lat_1", "lat_2"]

def EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

structure Eqdc (α : Type) where
  n : α
  rho0 : α
  c : α
  meridian : (Option (Gen.projmath.Meridian α))
deriving Inhabited

def Eqdc.forward {α : Type} [Num α] (self : (Gen.projections.eqdc.Eqdc α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut t'1 : α := default
  match self.meridian with
  | .some meridian =>
    t'1 := Gen.projmath.Meridian.forward (α := α) meridian phi
  | _ =>
    t'1 := phi
  let along := t'1
  let rho := self.c - along
  let angle := lam * self.n
  return (rho * (Num.sin angle), self.rho0 - (rho * (Num.cos angle)))

def Eqdc.inverse {α : Type} [Num α] (self : (Gen.projections.eqdc.Eqdc α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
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
  | .some meridian =>
    phi := Gen.projmath.Meridian.inverse (α := α) meridian phi
  | _ =>
    pure ()
  return ((Num.atan2 x y) / self.n, phi)

end Gen.projections.eqdc

end ProjModel

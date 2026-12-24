-- Written by formal/extract from src/projections/aea.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.aea.KEYS {α : Type} [Num α] : (Array String) :=
  #["lat_1", "lat_2", "south"]

structure Gen.projections.aea.Aea (α : Type) where
  ellips : Bool
  cone_n : α
  n2 : α
  c : α
  dd : α
  rho0 : α
  ec : α
  qp : α
  e : α
  es : α
  one_es : α
  third_n : α
deriving Inhabited

def Gen.projections.aea.Aea.forward {α : Type} [Num α] (self : (Gen.projections.aea.Aea α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let rho_arg := self.c - (if self.ellips = true then (self.cone_n * ((Gen.projmath.authalic_q (α := α)) (Num.sin phi) self.e self.one_es)) else (self.n2 * (Num.sin phi)))
  if rho_arg < (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let rho := self.dd * (Num.sqrt rho_arg)
  let lam_n := lam * self.cone_n
  return (rho * (Num.sin lam_n), self.rho0 - (rho * (Num.cos lam_n)))

def Gen.projections.aea.TOL7 {α : Type} [Num α] : α :=
  (1.0e-7 : α)

def Gen.projections.aea.Aea.inverse {α : Type} [Num α] (self : (Gen.projections.aea.Aea α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  y := self.rho0 - y
  let mut rho := Num.hypot x y
  if Num.eq rho (0.0 : α) then
    let phi := if self.cone_n > (0.0 : α) then (Rs.fracPi2 : α) else (-(Rs.fracPi2 : α))
    return ((0.0 : α), phi)
  if self.cone_n < (0.0 : α) then
    rho := -rho
    x := -x
    y := -y
  let ratio := rho / self.dd
  let mut t'1 : α := default
  if self.ellips = true then
    let qs := (self.c - (ratio * ratio)) / self.cone_n
    if (Num.abs (self.ec - (Num.abs qs))) > (Gen.projections.aea.TOL7 (α := α) : α) then
      if (Num.abs qs) > (2.0 : α) then
        throw Gen.engine.TransformError.OutsideDomain
      t'1 := (Gen.projmath.authalic_inverse (α := α)) (Num.asin (qs / self.qp)) self.third_n self.e self.es self.one_es self.qp
    else
      if qs < (0.0 : α) then
        t'1 := -(Rs.fracPi2 : α)
      else
        t'1 := (Rs.fracPi2 : α)
  else
    let qs := (self.c - (ratio * ratio)) / self.n2
    if (Num.abs qs) ≤ (1.0 : α) then
      t'1 := Num.asin qs
    else
      if qs < (0.0 : α) then
        t'1 := -(Rs.fracPi2 : α)
      else
        t'1 := (Rs.fracPi2 : α)
  let phi := t'1
  return ((Num.atan2 x y) / self.cone_n, phi)

def Gen.projections.aea.EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

end ProjModel

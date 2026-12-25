-- Written by formal/extract from src/projections/hourglass.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.hourglass.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.hourglass.Hourglass.forward {α : Type} [Num α] (self : (Gen.projections.hourglass.Hourglass α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let beta := if self.ellips = true then ((Gen.projmath.authalic_forward (α := α)) phi (Num.sin phi) self.en self.e self.one_es self.qp) else phi; let sign := if phi ≥ (0.0 : α) then (1.0 : α) else (-1.0 : α); let q := self.qp * (Num.abs (Num.sin beta)); let lead := ((Rs.fracPi2 : α) * self.np1) / self.n; let x := ((lam / self.sqrts) / (Num.pi : α)) * (Num.powf ((lead * (Num.powf self.l (self.n - (1.0 : α)))) * q) ((1.0 : α) / self.np1)); let y := (sign * self.sqrts) * (Num.powf ((lead * (Num.powf self.l (((1.0 : α) - self.n) / self.n))) * q) (self.n / self.np1)); .ok (x, y))

@[nospecialize] def Gen.projections.hourglass.Hourglass.inverse {α : Type} [Num α] (self : (Gen.projections.hourglass.Hourglass α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  if (Num.abs y) ≤ (Gen.projections.hourglass.ORIGIN_Y (α := α) : α) then
    return ((0.0 : α), (0.0 : α))
  let sign := if y ≥ (0.0 : α) then (1.0 : α) else (-1.0 : α)
  let t := Num.powf ((Num.abs y) / self.sqrts) (self.np1 / self.n)
  let sinbeta := (((((t * self.n) / self.np1) / (Num.pi : α)) * (2.0 : α)) / self.qp) * self.l_nm1_n
  if sinbeta > (1.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let u := (((((self.n / self.np1) / (Num.pi : α)) * (2.0 : α)) / self.qp) * self.l_1mn) / sinbeta
  let lam := ((x * (Num.pi : α)) * self.sqrts) * (Num.powf u ((1.0 : α) / self.np1))
  let beta := Num.asin sinbeta
  let mut phi := if self.ellips = true then ((Gen.projmath.authalic_inverse (α := α)) beta self.en self.e self.es self.one_es self.qp) else beta
  phi := phi * sign
  if self.outinvalid ≠ (0 : Int) then
    let limit := ((((Num.ofInt self.outinvalid : α) * (2.0 : α)) - (1.0 : α)) * (Num.pi : α)) + (Gen.projections.hourglass.LAM_SLOP (α := α) : α)
    if (Num.abs lam) > limit then
      throw Gen.engine.TransformError.OutsideDomain
  return (lam, phi)

@[nospecialize] def Gen.projections.hourglass.Hourglass.toKernel {α : Type} [Num α] (self : (Gen.projections.hourglass.Hourglass α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.hourglass.Hourglass.forward (α := α) self, inverse := Gen.projections.hourglass.Hourglass.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.hourglass.positive_param {α : Type} [Num α] (params : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError α) := do
  let mut t'1 : α := default
  if (Gen.engine.Params.flag (α := α) params key) = true then
    let t'2 ← Gen.engine.Params.number (α := α) params key
    t'1 := t'2.getD (0.0 : α)
  else
    t'1 := (1.0 : α)
  let value := t'1
  if value ≤ (0.0 : α) then
    throw (Gen.engine.CreateError.IllegalValue key)
  else
    return value

end ProjModel

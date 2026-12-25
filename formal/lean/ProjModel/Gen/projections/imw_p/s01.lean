-- Written by formal/extract from src/projections/imw_p.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.imw_p.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.imw_p.Imw.forward {α : Type} [Num α] (self : (Gen.projections.imw_p.Imw α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let (x, y, _) := Gen.projections.imw_p.Imw.locate (α := α) self lam phi (0.0 : α); .ok (x, y))

@[nospecialize] def Gen.projections.imw_p.Imw.inverse {α : Type} [Num α] (self : (Gen.projections.imw_p.Imw α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut phi := self.phi2
  let mut lam := x / (Num.cos phi)
  let mut yc := (0.0 : α)
  let mut tx : α := default
  let mut ty : α := default
  let mut i := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    let located := Gen.projections.imw_p.Imw.locate (α := α) self lam phi yc
    tx := located.1
    ty := located.2.1
    yc := located.2.2
    let denom := ty - yc
    if (¬ Num.eq denom (0.0 : α)) ∨ ((Num.abs (ty - y)) > (Gen.projections.imw_p.TOL (α := α) : α)) then
      if Num.eq denom (0.0 : α) then
        throw Gen.engine.TransformError.OutsideDomain
      phi := (((phi - self.phi1) * (y - yc)) / denom) + self.phi1
    if (¬ Num.eq tx (0.0 : α)) ∧ ((Num.abs (tx - x)) > (Gen.projections.imw_p.TOL (α := α) : α)) then
      lam := (lam * x) / tx
    i := i + (1 : Int)
    if (i ≥ (1000 : Int)) ∨ (((Num.abs (tx - x)) ≤ (Gen.projections.imw_p.TOL (α := α) : α)) ∧ ((Num.abs (ty - y)) ≤ (Gen.projections.imw_p.TOL (α := α) : α))) then
      break
  if i = (1000 : Int) then
    throw Gen.engine.TransformError.OutsideDomain
  else
    return (lam, phi)

@[nospecialize] def Gen.projections.imw_p.Imw.toKernel {α : Type} [Num α] (self : (Gen.projections.imw_p.Imw α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.imw_p.Imw.forward (α := α) self, inverse := Gen.projections.imw_p.Imw.inverse (α := α) self }
  base

end ProjModel

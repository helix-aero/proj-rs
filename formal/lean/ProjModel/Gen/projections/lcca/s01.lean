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

@[nospecialize] def Gen.projections.lcca.Lcca.inverse {α : Type} [Num α] (self : (Gen.projections.lcca.Lcca α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let x'1 := x / self.k0
  let y'2 := y / self.k0
  let side := Num.signum self.r0
  let theta := Num.atan2 (side * x'1) (side * (self.r0 - y'2))
  let dr := y'2 - (x'1 * (Num.tan ((0.5 : α) * theta)))
  let lam := theta / self.cone
  let mut distance := dr
  let mut converged := false
  for _ in Rs.rangeI (0 : Int) (10 : Int) do
    let slope := (1.0 : α) + ((((3.0 : α) * distance) * distance) * self.c_coeff)
    let delta := ((distance * ((1.0 : α) + ((distance * distance) * self.c_coeff))) - dr) / slope
    distance := distance - delta
    if (Num.abs delta) < (Gen.projections.lcca.DEL_TOL (α := α) : α) then
      converged := true
      break
  if ¬ (converged = true) then
    throw Gen.engine.TransformError.OutsideDomain
  return (lam, Gen.projmath.Meridian.inverse (α := α) self.meridian (distance + self.m0))

@[nospecialize] def Gen.projections.lcca.Lcca.toKernel {α : Type} [Num α] (self : (Gen.projections.lcca.Lcca α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.lcca.Lcca.forward (α := α) self, inverse := Gen.projections.lcca.Lcca.inverse (α := α) self }
  base

end ProjModel

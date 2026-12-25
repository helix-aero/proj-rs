-- Written by formal/extract from src/projections/bonne.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.bonne.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.bonne.Bonne.forward {α : Type} [Num α] (self : (Gen.projections.bonne.Bonne α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let sinphi := Num.sin phi
  let cosphi := Num.cos phi
  let (rh, scale) := match self.meridian with | some meridian => (let rh := (self.am1 + self.m1) - (Gen.projmath.Meridian.forward (α := α) meridian phi); let scale := Num.sqrt ((1.0 : α) - ((self.es * sinphi) * sinphi)); (rh, scale)) | _ => ((self.am1 + self.phi1) - phi, (1.0 : α))
  if (Num.abs rh) ≤ (Gen.projections.bonne.EPS10 (α := α) : α) then
    return ((0.0 : α), (0.0 : α))
  let angle := if self.meridian.isSome = true then ((cosphi * lam) / (rh * scale)) else ((lam * cosphi) / rh)
  let y0 := if self.meridian.isSome = true then self.am1 else self.am1
  return (rh * (Num.sin angle), y0 - (rh * (Num.cos angle)))

@[nospecialize] def Gen.projections.bonne.Bonne.inverse {α : Type} [Num α] (self : (Gen.projections.bonne.Bonne α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut y := y
  let origin := if self.meridian.isSome = true then self.am1 else self.am1
  y := origin - y
  let rh := Num.copysign (Num.hypot x y) self.phi1
  let phi := match self.meridian with | some meridian => Gen.projmath.Meridian.inverse (α := α) meridian ((self.am1 + self.m1) - rh) | _ => (self.am1 + self.phi1) - rh
  let abs_phi := Num.abs phi
  if self.meridian.isSome = true then
    if abs_phi < (Rs.fracPi2 : α) then
      let sinphi := Num.sin phi
      let lm := (rh * (Num.sqrt ((1.0 : α) - ((self.es * sinphi) * sinphi)))) / (Num.cos phi)
      let lam := if self.phi1 > (0.0 : α) then (lm * (Num.atan2 x y)) else (lm * (Num.atan2 (-x) (-y)))
      return (lam, phi)
    if (abs_phi - (Rs.fracPi2 : α)) ≤ (Gen.projections.bonne.EPS10 (α := α) : α) then
      return ((0.0 : α), phi)
    throw Gen.engine.TransformError.OutsideDomain
  if abs_phi > (Rs.fracPi2 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  if ((Rs.fracPi2 : α) - abs_phi) ≤ (Gen.projections.bonne.EPS10 (α := α) : α) then
    return ((0.0 : α), phi)
  let lm := rh / (Num.cos phi)
  let lam := if self.phi1 > (0.0 : α) then (lm * (Num.atan2 x y)) else (lm * (Num.atan2 (-x) (-y)))
  return (lam, phi)

@[nospecialize] def Gen.projections.bonne.Bonne.toKernel {α : Type} [Num α] (self : (Gen.projections.bonne.Bonne α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.bonne.Bonne.forward (α := α) self, inverse := Gen.projections.bonne.Bonne.inverse (α := α) self }
  base

end ProjModel

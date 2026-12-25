-- Written by formal/extract from src/projections/mod_ster.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.mod_ster.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.mod_ster.ModSter.forward {α : Type} [Num α] (self : (Gen.projections.mod_ster.ModSter α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let chi := (Gen.projections.mod_ster.conformal (α := α)) phi self.e
  let (schi, cchi) := (Num.sin chi, Num.cos chi)
  let (sinlon, coslon) := (Num.sin lam, Num.cos lam)
  let denom := ((1.0 : α) + (self.schio * schi)) + ((self.cchio * cchi) * coslon)
  if Num.eq denom (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let scale := (2.0 : α) / denom
  let point := (Gen.projections.mod_ster.zpoly1 (α := α)) ({ re := (scale * cchi) * sinlon, im := scale * ((self.cchio * schi) - ((self.schio * cchi) * coslon)) } : (Gen.projections.mod_ster.Complex α)) self.coeff
  return (point.re, point.im)

@[nospecialize] def Gen.projections.mod_ster.aasin {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) := do
  let magnitude := Num.abs value
  if magnitude ≥ (1.0 : α) then
    if magnitude > (Gen.projections.mod_ster.ONE_TOL (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    return if value < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)
  return Num.asin value

@[nospecialize] def Gen.projections.mod_ster.ModSter.inverse {α : Type} [Num α] (self : (Gen.projections.mod_ster.ModSter α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let (x'1, y'2) := (x * self.inverse_scale, y * self.inverse_scale)
  let mut point := ({ re := x'1, im := y'2 } : (Gen.projections.mod_ster.Complex α))
  let mut converged := false
  for _ in Rs.rangeI (0 : Int) (20 : Int) do
    let (value, derivative) := (Gen.projections.mod_ster.zpolyd1 (α := α)) point self.coeff
    let mut value := value
    value := ({ value with re := value.re - x'1 } : (Gen.projections.mod_ster.Complex α))
    value := ({ value with im := value.im - y'2 } : (Gen.projections.mod_ster.Complex α))
    let den := (derivative.re * derivative.re) + (derivative.im * derivative.im)
    if Num.eq den (0.0 : α) then
      throw Gen.engine.TransformError.OutsideDomain
    let d_re := (-((value.re * derivative.re) + (value.im * derivative.im))) / den
    let d_im := (-((value.im * derivative.re) - (value.re * derivative.im))) / den
    point := ({ point with re := point.re + d_re } : (Gen.projections.mod_ster.Complex α))
    point := ({ point with im := point.im + d_im } : (Gen.projections.mod_ster.Complex α))
    if ((Num.abs d_re) + (Num.abs d_im)) ≤ (Gen.projections.mod_ster.EPSLN (α := α) : α) then
      converged := true
      break
  if ¬ (converged = true) then
    throw Gen.engine.TransformError.OutsideDomain
  let rh := Num.hypot point.re point.im
  if rh ≤ (Gen.projections.mod_ster.EPSLN (α := α) : α) then
    return ((0.0 : α), self.phi0)
  let z := (2.0 : α) * (Num.atan ((0.5 : α) * rh))
  let (sinz, cosz) := (Num.sin z, Num.cos z)
  let t'3 ← (Gen.projections.mod_ster.aasin (α := α)) ((cosz * self.schio) + (((point.im * sinz) * self.cchio) / rh))
  let chi := t'3
  let mut phi := chi
  let mut phi_ok := false
  for _ in Rs.rangeI (0 : Int) (20 : Int) do
    let esphi := self.e * (Num.sin phi)
    let dphi := (Gen.projections.mod_ster.conformal_inverse_step (α := α)) chi phi esphi self.e
    phi := phi + dphi
    if (Num.abs dphi) ≤ (Gen.projections.mod_ster.EPSLN (α := α) : α) then
      phi_ok := true
      break
  if ¬ (phi_ok = true) then
    throw Gen.engine.TransformError.OutsideDomain
  let lam := Num.atan2 (point.re * sinz) (((rh * self.cchio) * cosz) - ((point.im * self.schio) * sinz))
  return (lam, phi)

@[nospecialize] def Gen.projections.mod_ster.ModSter.toKernel {α : Type} [Num α] (self : (Gen.projections.mod_ster.ModSter α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.mod_ster.ModSter.forward (α := α) self, inverse := Gen.projections.mod_ster.ModSter.inverse (α := α) self }
  base

end ProjModel

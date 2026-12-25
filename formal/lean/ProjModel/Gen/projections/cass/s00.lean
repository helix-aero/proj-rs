-- Written by formal/extract from src/projections/cass.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.cass.Cass (α : Type) where
  phi0 : α
  es : α
  m0 : α
  meridian : (Option (Gen.projmath.Meridian α))
  hyperbolic : Bool
deriving Inhabited

@[nospecialize] def Gen.projections.cass.C1 {α : Type} [Num α] : α :=
  (0.16666666666666666666 : α)

@[nospecialize] def Gen.projections.cass.C2 {α : Type} [Num α] : α :=
  (0.00833333333333333333 : α)

@[nospecialize] def Gen.projections.cass.C3 {α : Type} [Num α] : α :=
  (0.04166666666666666666 : α)

@[nospecialize] def Gen.projections.cass.Cass.forward_ellipsoid {α : Type} [Num α] (self : (Gen.projections.cass.Cass α)) (lam : α) (phi : α) : (α × α) := Id.run do
  let meridian : (Gen.projmath.Meridian α) := self.meridian.getD default
  let sinphi := Num.sin phi
  let cosphi := Num.cos phi
  let nu_square := (1.0 : α) / ((1.0 : α) - ((self.es * sinphi) * sinphi))
  let nu := Num.sqrt nu_square
  let tanphi := Num.tan phi
  let t := tanphi * tanphi
  let a := lam * cosphi
  let c := ((self.es * cosphi) * cosphi) / ((1.0 : α) - self.es)
  let a2 := a * a
  let x := (nu * a) * ((1.0 : α) - ((a2 * t) * ((Gen.projections.cass.C1 (α := α) : α) + (((((8.0 : α) - t) + ((8.0 : α) * c)) * a2) * (Gen.projections.cass.C2 (α := α) : α)))))
  let mut y := ((Gen.projmath.Meridian.forward (α := α) meridian phi) - self.m0) + (((nu * tanphi) * a2) * ((0.5 : α) + (((((5.0 : α) - t) + ((6.0 : α) * c)) * a2) * (Gen.projections.cass.C3 (α := α) : α))))
  if self.hyperbolic = true then
    let rho := (nu_square * ((1.0 : α) - self.es)) * nu
    y := y - (((y * y) * y) / (((6.0 : α) * rho) * nu))
  return (x, y)

@[nospecialize] def Gen.projections.cass.C4 {α : Type} [Num α] : α :=
  (0.33333333333333333333 : α)

@[nospecialize] def Gen.projections.cass.C5 {α : Type} [Num α] : α :=
  (0.06666666666666666666 : α)

@[nospecialize] def Gen.projections.cass.KEYS {α : Type} [Num α] : (Array String) :=
  #["hyperbolic"]

@[nospecialize] def Gen.projections.cass.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "cass" then (some (Gen.projections.cass.KEYS (α := α) : (Array String))) else none

end ProjModel

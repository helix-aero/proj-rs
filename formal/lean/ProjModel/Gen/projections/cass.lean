-- Written by formal/extract from src/projections/cass.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.projections.generic_inverse
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.cass.KEYS {α : Type} [Num α] : (Array String) :=
  #["hyperbolic"]

def Gen.projections.cass.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "cass" then (some (Gen.projections.cass.KEYS (α := α) : (Array String))) else none

def Gen.projections.cass.C1 {α : Type} [Num α] : α :=
  (0.16666666666666666666 : α)

def Gen.projections.cass.C2 {α : Type} [Num α] : α :=
  (0.00833333333333333333 : α)

def Gen.projections.cass.C3 {α : Type} [Num α] : α :=
  (0.04166666666666666666 : α)

def Gen.projections.cass.C4 {α : Type} [Num α] : α :=
  (0.33333333333333333333 : α)

def Gen.projections.cass.C5 {α : Type} [Num α] : α :=
  (0.06666666666666666666 : α)

structure Gen.projections.cass.Cass (α : Type) where
  phi0 : α
  es : α
  m0 : α
  meridian : (Option (Gen.projmath.Meridian α))
  hyperbolic : Bool
deriving Inhabited

def Gen.projections.cass.Cass.forward_ellipsoid {α : Type} [Num α] (self : (Gen.projections.cass.Cass α)) (lam : α) (phi : α) : (α × α) := Id.run do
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

def Gen.projections.cass.Cass.forward {α : Type} [Num α] (self : (Gen.projections.cass.Cass α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  if self.meridian.isNone = true then
    let x := Num.asin ((Num.cos phi) * (Num.sin lam))
    let y := (Num.atan2 (Num.tan phi) (Num.cos lam)) - self.phi0
    return (x, y)
  return Gen.projections.cass.Cass.forward_ellipsoid (α := α) self lam phi

def Gen.projections.cass.Cass.inverse {α : Type} [Num α] (self : (Gen.projections.cass.Cass α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let .some meridian := self.meridian
    | let dd := y + self.phi0
      let phi := Num.asin ((Num.sin dd) * (Num.cos x))
      let lam := Num.atan2 (Num.tan x) (Num.cos dd)
      return (lam, phi)
  let phi1 := Gen.projmath.Meridian.inverse (α := α) meridian (self.m0 + y)
  let tanphi1 := Num.tan phi1
  let t1 := tanphi1 * tanphi1
  let sinphi1 := Num.sin phi1
  let nu1_square := (1.0 : α) / ((1.0 : α) - ((self.es * sinphi1) * sinphi1))
  let nu1 := Num.sqrt nu1_square
  let rho1 := (nu1_square * ((1.0 : α) - self.es)) * nu1
  let d := x / nu1
  let d2 := d * d
  let phi := phi1 - ((((nu1 * tanphi1) / rho1) * d2) * ((0.5 : α) - ((((1.0 : α) + ((3.0 : α) * t1)) * d2) * (Gen.projections.cass.C3 (α := α) : α))))
  let lam := (d * ((1.0 : α) + ((t1 * d2) * ((-(Gen.projections.cass.C4 (α := α) : α)) + ((((1.0 : α) + ((3.0 : α) * t1)) * d2) * (Gen.projections.cass.C5 (α := α) : α)))))) / (Num.cos phi1)
  (Gen.projections.generic_inverse.generic_inverse_2d (α := α)) x y lam phi (1.0e-12 : α) (fun (lam'1 : α) (phi'2 : α) => .ok (Gen.projections.cass.Cass.forward_ellipsoid (α := α) self lam'1 phi'2))

def Gen.projections.cass.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "cass" then
    return none
  let meridian := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then none else (let meridian := (Gen.projmath.Meridian.new (α := α)) (Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth); some meridian)
  let m0 := (Option.map (fun (meridian'1 : (Gen.projmath.Meridian α)) => Gen.projmath.Meridian.forward (α := α) meridian'1 frame.phi0) meridian).getD (0.0 : α)
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.cass.Cass.forward (α := α) ({ phi0 := frame.phi0, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth, m0 := m0, meridian := meridian, hyperbolic := Gen.engine.Params.flag (α := α) params "hyperbolic" } : (Gen.projections.cass.Cass α))) (Gen.projections.cass.Cass.inverse (α := α) ({ phi0 := frame.phi0, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth, m0 := m0, meridian := meridian, hyperbolic := Gen.engine.Params.flag (α := α) params "hyperbolic" } : (Gen.projections.cass.Cass α))))

end ProjModel

-- Written by formal/extract from src/projections/lcca.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.lcca.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "lcca" then (some #["lat_1", "lat_2"]) else none

def Gen.projections.lcca.DEL_TOL {α : Type} [Num α] : α :=
  (1.0e-12 : α)

structure Gen.projections.lcca.Lcca (α : Type) where
  meridian : (Gen.projmath.Meridian α)
  r0 : α
  cone : α
  m0 : α
  c_coeff : α
  k0 : α
deriving Inhabited

def Gen.projections.lcca.Lcca.forward {α : Type} [Num α] (self : (Gen.projections.lcca.Lcca α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let distance := (Gen.projmath.Meridian.forward (α := α) self.meridian phi) - self.m0; let radius := self.r0 - (distance * ((1.0 : α) + ((distance * distance) * self.c_coeff))); let angle := lam * self.cone; .ok ((self.k0 * radius) * (Num.sin angle), self.k0 * (self.r0 - (radius * (Num.cos angle)))))

def Gen.projections.lcca.Lcca.inverse {α : Type} [Num α] (self : (Gen.projections.lcca.Lcca α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let x'1 := x / self.k0
  let y'2 := y / self.k0
  let theta := Num.atan2 x'1 (self.r0 - y'2)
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

def Gen.projections.lcca.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "lcca" then
    return none
  if Num.eq frame.phi0 (0.0 : α) then
    throw (Gen.engine.CreateError.IllegalValue "lat_0")
  let meridian := (Gen.projmath.Meridian.new (α := α)) (Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth)
  let cone := Num.sin frame.phi0
  let m0 := Gen.projmath.Meridian.forward (α := α) meridian frame.phi0
  let s2 := cone * cone
  let mut radius := (1.0 : α) / ((1.0 : α) - ((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) * s2))
  let n0 := Num.sqrt radius
  radius := radius * ((Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth) * n0)
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.lcca.Lcca.forward (α := α) ({ meridian := meridian, r0 := n0 / (Num.tan frame.phi0), cone := cone, m0 := m0, c_coeff := (1.0 : α) / (((6.0 : α) * radius) * n0), k0 := frame.k0 } : (Gen.projections.lcca.Lcca α))) (Gen.projections.lcca.Lcca.inverse (α := α) ({ meridian := meridian, r0 := n0 / (Num.tan frame.phi0), cone := cone, m0 := m0, c_coeff := (1.0 : α) / (((6.0 : α) * radius) * n0), k0 := frame.k0 } : (Gen.projections.lcca.Lcca α))))

end ProjModel

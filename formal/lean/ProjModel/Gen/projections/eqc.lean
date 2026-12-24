-- Written by formal/extract from src/projections/eqc.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.eqc

def KEYS {α : Type} [Num α] : (Array String) :=
  #["lat_ts"]

structure Eqc (α : Type) where
  rc : α
  phi0 : α
  meridian : (Option (Gen.projmath.Meridian α))
  origin : α
deriving Inhabited

def Eqc.forward {α : Type} [Num α] (self : (Gen.projections.eqc.Eqc α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut t'1 : α := default
  match self.meridian with
  | .some meridian =>
    t'1 := (Gen.projmath.Meridian.forward (α := α) meridian phi) - self.origin
  | _ =>
    t'1 := phi - self.phi0
  let y := t'1
  return (self.rc * lam, y)

def Eqc.inverse {α : Type} [Num α] (self : (Gen.projections.eqc.Eqc α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  if Num.eq self.rc (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let mut t'1 : α := default
  match self.meridian with
  | .some meridian =>
    t'1 := Gen.projmath.Meridian.inverse (α := α) meridian (y + self.origin)
  | _ =>
    t'1 := y + self.phi0
  let phi := t'1
  return (x / self.rc, phi)

def build {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_ts"
  let lat_ts := t'1.getD (0.0 : α)
  let cos_ts := Num.cos lat_ts
  if cos_ts ≤ (0.0 : α) then
    throw (Gen.engine.CreateError.IllegalValue "lat_ts")
  let (rc, meridian, origin) := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then (cos_ts, none, (0.0 : α)) else (let sin_ts := Num.sin lat_ts; let nu := (1.0 : α) / (Num.sqrt ((1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) * sin_ts) * sin_ts))); let meridian := (Gen.projmath.Meridian.new (α := α)) (Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth); let origin := Gen.projmath.Meridian.forward (α := α) meridian frame.phi0; (nu * cos_ts, some meridian, origin))
  return Gen.engine.classic_step (α := α) frame (Gen.projections.eqc.Eqc.forward (α := α) ({ rc := rc, phi0 := frame.phi0, meridian := meridian, origin := origin } : (Gen.projections.eqc.Eqc α))) (Gen.projections.eqc.Eqc.inverse (α := α) ({ rc := rc, phi0 := frame.phi0, meridian := meridian, origin := origin } : (Gen.projections.eqc.Eqc α)))

end Gen.projections.eqc

end ProjModel

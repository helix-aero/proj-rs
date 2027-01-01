-- Written by formal/extract from src/projections/eqc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.eqc.s00
import ProjModel.Gen.projections.eqc.s01
import ProjModel.Gen.projections.globe.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.eqc.Eqc.inverse {α : Type} [Num α] (self : (Gen.projections.eqc.Eqc α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  if Num.eq self.rc (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let phi := match self.meridian with | some meridian => Gen.projmath.Meridian.inverse (α := α) meridian (y + self.origin) | _ => y + self.phi0
  (Gen.projections.globe.on_globe (α := α)) (x / self.rc) phi

@[nospecialize] def Gen.projections.eqc.Eqc.toKernel {α : Type} [Num α] (self : (Gen.projections.eqc.Eqc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.eqc.Eqc.forward (α := α) self, inverse := Gen.projections.eqc.Eqc.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.eqc.build {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_ts"
  let lat_ts := t'1.getD (0.0 : α)
  let cos_ts := Num.cos lat_ts
  if cos_ts ≤ (0.0 : α) then
    throw (Gen.engine.CreateError.IllegalValue "lat_ts")
  let (rc, meridian, origin) := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then (cos_ts, none, (0.0 : α)) else (let sin_ts := Num.sin lat_ts; let nu := (1.0 : α) / (Num.sqrt ((1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) * sin_ts) * sin_ts))); let meridian := (Gen.projmath.Meridian.new (α := α)) (Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth); let origin := Gen.projmath.Meridian.forward (α := α) meridian frame.phi0; (nu * cos_ts, some meridian, origin))
  return (Gen.engine.classic_step (α := α)) frame (Gen.projections.eqc.Eqc.toKernel (α := α) ({ rc := rc, phi0 := frame.phi0, meridian := meridian, origin := origin } : (Gen.projections.eqc.Eqc α)))

end ProjModel

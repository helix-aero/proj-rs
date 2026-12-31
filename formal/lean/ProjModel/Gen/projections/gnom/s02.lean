-- Written by formal/extract from src/projections/gnom.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.geodesic.s00
import ProjModel.Gen.projections.gnom.s00
import ProjModel.Gen.projections.gnom.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gnom.Gnom.toKernel {α : Type} [Num α] (self : (Gen.projections.gnom.Gnom α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.gnom.Gnom.forward (α := α) self, inverse := Gen.projections.gnom.Gnom.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.gnom.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "gnom" then
    return none
  let geodesic := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then none else (some ((Gen.geodesic.Geodesic.unit (α := α)) (Gen.ellipsoid.Ellipsoid.flattening (α := α) frame.earth)))
  let mode := if (Num.abs ((Num.abs frame.phi0) - (Rs.fracPi2 : α))) < (Gen.projections.gnom.EPS10 (α := α) : α) then (if frame.phi0 < (0.0 : α) then Gen.projections.gnom.Mode.South else Gen.projections.gnom.Mode.North) else (if (Num.abs frame.phi0) < (Gen.projections.gnom.EPS10 (α := α) : α) then Gen.projections.gnom.Mode.Equator else Gen.projections.gnom.Mode.Oblique)
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.gnom.Gnom.toKernel (α := α) ({ mode := mode, sinph0 := Num.sin frame.phi0, cosph0 := Num.cos frame.phi0, phi0 := frame.phi0, geodesic := geodesic } : (Gen.projections.gnom.Gnom α))))

end ProjModel

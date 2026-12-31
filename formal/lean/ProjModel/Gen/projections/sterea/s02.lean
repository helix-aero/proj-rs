-- Written by formal/extract from src/projections/sterea.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.sterea.s00
import ProjModel.Gen.projections.sterea.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.sterea.Sterea.toKernel {α : Type} [Num α] (self : (Gen.projections.sterea.Sterea α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sterea.Sterea.forward (α := α) self, inverse := Gen.projections.sterea.Sterea.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sterea.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "sterea" then
    return none
  let t'1 ← (Gen.projections.sterea.gauss_ini (α := α)) (Gen.ellipsoid.Ellipsoid.e' (α := α) frame.earth) (Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth) frame.phi0
  let (gauss, chi, radius) := t'1
  let kernel := ({ gauss := gauss, sinc0 := Num.sin chi, cosc0 := Num.cos chi, r2 := (2.0 : α) * radius, k0 := frame.k0 } : (Gen.projections.sterea.Sterea α))
  return some ((Gen.engine.classic_step_batch (α := α)) frame (Gen.projections.sterea.Sterea.toKernel (α := α) kernel) default)

end ProjModel

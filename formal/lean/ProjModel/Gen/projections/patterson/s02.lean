-- Written by formal/extract from src/projections/patterson.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.patterson.s00
import ProjModel.Gen.projections.patterson.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.patterson.Patterson.toKernel {α : Type} [Num α] (self : Gen.projections.patterson.Patterson) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.patterson.Patterson.forward (α := α) self, inverse := Gen.projections.patterson.Patterson.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.patterson.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) :=
  if name = "patterson" then (.ok (some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.patterson.Patterson.toKernel (α := α) Gen.projections.patterson.Patterson.mk)))) else (.ok none)

end ProjModel

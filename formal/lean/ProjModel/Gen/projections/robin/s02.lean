-- Written by formal/extract from src/projections/robin.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.robin.s00
import ProjModel.Gen.projections.robin.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.robin.Robin.toKernel {α : Type} [Num α] (self : Gen.projections.robin.Robin) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.robin.Robin.forward (α := α) self, inverse := Gen.projections.robin.Robin.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.robin.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) :=
  if name = "robin" then (.ok (some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.robin.Robin.toKernel (α := α) Gen.projections.robin.Robin.mk)))) else (.ok none)

end ProjModel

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

@[nospecialize] def Gen.projections.patterson.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) :=
  if name = "patterson" then (.ok (some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.patterson.Patterson.toKernel (α := α) Gen.projections.patterson.Patterson.mk)))) else (.ok none)

end ProjModel

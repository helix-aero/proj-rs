-- Written by formal/extract from src/projections/adams.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.adams.s00
import ProjModel.Gen.projections.adams.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.adams.Adams.toKernel {α : Type} [Num α] (self : Gen.projections.adams.Adams) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.adams.Adams.forward (α := α) self, inverse := Gen.projections.adams.Adams.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.adams.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : Gen.projections.adams.Mode := default
  match name with
  | "adams_hemi" =>
    t'1 := Gen.projections.adams.Mode.Hemi
  | "adams_ws1" =>
    t'1 := Gen.projections.adams.Mode.Ws1
  | "adams_ws2" =>
    t'1 := Gen.projections.adams.Mode.Ws2
  | _ =>
    return none
  let mode := t'1
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.adams.Adams.toKernel (α := α) ({ mode := mode } : Gen.projections.adams.Adams)))

end ProjModel

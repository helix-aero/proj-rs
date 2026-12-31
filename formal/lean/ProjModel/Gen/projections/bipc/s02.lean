-- Written by formal/extract from src/projections/bipc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.bipc.s00
import ProjModel.Gen.projections.bipc.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.bipc.Bipc.toKernel {α : Type} [Num α] (self : Gen.projections.bipc.Bipc) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.bipc.Bipc.forward (α := α) self, inverse := Gen.projections.bipc.Bipc.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.bipc.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name = "bipc" then
    let t'1 ← Gen.engine.Params.switch (α := α) params "ns"
    return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.bipc.Bipc.toKernel (α := α) ({ noskew := t'1 } : Gen.projections.bipc.Bipc)))
  else
    return none

end ProjModel

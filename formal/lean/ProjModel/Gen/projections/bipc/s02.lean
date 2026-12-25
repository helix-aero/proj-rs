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

@[nospecialize] def Gen.projections.bipc.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name = "bipc" then
    let t'1 ← Gen.engine.Params.switch (α := α) params "ns"
    return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.bipc.Bipc.toKernel (α := α) ({ noskew := t'1 } : Gen.projections.bipc.Bipc)))
  else
    return none

end ProjModel

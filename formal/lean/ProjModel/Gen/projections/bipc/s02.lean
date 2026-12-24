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

def Gen.projections.bipc.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) :=
  if name = "bipc" then (.ok (some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.bipc.Bipc.toKernel (α := α) ({ noskew := Gen.engine.Params.flag (α := α) params "ns" } : Gen.projections.bipc.Bipc))))) else (.ok none)

end ProjModel

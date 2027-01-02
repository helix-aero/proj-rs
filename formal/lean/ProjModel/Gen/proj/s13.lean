-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.info.s00
import ProjModel.Gen.info.s12
import ProjModel.Gen.network.s02
import ProjModel.Gen.proj.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.ProjBuilder.grid_info {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (name : String) : (Option (Gen.info.GridFileInfo α)) :=
  ((Gen.network.with_context (α := α)) self.net (fun (_ : Unit) => (Gen.info.grid_info (α := α)) name) : (Option (Gen.info.GridFileInfo α)))

end ProjModel

-- Written by formal/extract from src/proj_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.proj.proj_export.Exportable (α : Type) where
  | Crs (f0 : (Gen.iso19111.model.Crs α))
  | Operation (f0 : (Gen.iso19111.model.CoordinateOperation α))
deriving Inhabited

end ProjModel

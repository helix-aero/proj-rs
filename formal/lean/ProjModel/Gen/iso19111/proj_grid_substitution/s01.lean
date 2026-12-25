-- Written by formal/extract from src/iso19111/proj_grid_substitution.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.proj_grid_substitution.epsg_parameter {α : Type} [Num α] (code : Int) (name : String) (filename : String) : (Gen.iso19111.model.Parameter α) :=
  ({ name := name, code_space := "EPSG", code := toString code, value := (Gen.iso19111.model.ParameterValue.filename (α := α)) filename } : (Gen.iso19111.model.Parameter α))

end ProjModel

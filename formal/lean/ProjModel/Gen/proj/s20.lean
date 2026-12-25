-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.proj.proj_export.s19
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.Proj.to_projjson {α : Type} [Num α] (self : (Gen.proj.Proj α)) (multiline : (Option Bool)) (indentation_width : (Option Int)) (schema : (Option String)) : (Except Gen.proj.ProjError String) :=
  (Gen.proj.proj_export.to_projjson (α := α)) self multiline indentation_width schema

end ProjModel

-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.proj.proj_export.s22
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.Proj.as_wkt {α : Type} [Num α] (self : (Gen.proj.Proj α)) (version : (Option Gen.proj.WktVersion)) (options : (Option Gen.proj.WktOptions)) : (Except Gen.proj.ProjError String) :=
  (Gen.proj.proj_export.as_wkt (α := α)) self version options

end ProjModel

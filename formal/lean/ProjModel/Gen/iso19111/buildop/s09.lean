-- Written by formal/extract from src/iso19111/buildop.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s08

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.buildop.crs_option {α : Type} [Num α] (left : (Option (Gen.iso19111.model.Crs α))) (right : (Option (Gen.iso19111.model.Crs α))) : Bool :=
  match (left, right) with | (some left'1, some right'2) => Gen.iso19111.model.Crs.is_equivalent_to (α := α) left'1 right'2 | (none, none) => true | _ => false

end ProjModel

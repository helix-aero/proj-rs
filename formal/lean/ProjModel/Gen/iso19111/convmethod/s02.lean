-- Written by formal/extract from src/iso19111/convmethod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.convmethod.method_code {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) : (Option Int) :=
  (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) conversion.method.code).toOption

end ProjModel

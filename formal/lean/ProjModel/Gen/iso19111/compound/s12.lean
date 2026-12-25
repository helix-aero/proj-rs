-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.compound.s06
import ProjModel.Gen.iso19111.derived.s11
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.compound.kept_steps {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  if (Int.ofNat operations.size) = (1 : Int) then
    return operations
  return (Gen.iso19111.derived.remove_consecutive_inverse (α := α)) ((Gen.iso19111.compound.flatten_steps (α := α)) operations)

end ProjModel

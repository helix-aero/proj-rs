-- Written by formal/extract from src/iso19111/derived.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.derived.joint_extent {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Option (Option (Gen.iso19111.model.ObjectDomain α))) := do
  let mut extent : (Option (Gen.iso19111.model.ObjectDomain α)) := none
  for part in steps.filterMap (Gen.iso19111.factory.operation_extent (α := α)) do
    let mut t'1 : (Option (Gen.iso19111.model.ObjectDomain α)) := default
    match extent with
    | none =>
      t'1 := some part
    | some sofar =>
      let t'4 ← (Gen.iso19111.factory.intersect_extents (α := α)) sofar part
      t'1 := some t'4
    extent := t'1
  some extent

end ProjModel

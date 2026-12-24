-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound_ops.s18
import ProjModel.Gen.iso19111.compound.s12
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.compound.through_crs {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (interm : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (res : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let mut res := res
  let t'1 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory source interm context
  let ops1 := t'1
  let t'2 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory interm target context
  let ops2 := t'2
  for op1 in ops1 do
    for op2 in ops2 do
      res := res ++ ((Gen.iso19111.compound.compute_metadata (α := α)) #[op1, op2] context).toArray
  return res

end ProjModel

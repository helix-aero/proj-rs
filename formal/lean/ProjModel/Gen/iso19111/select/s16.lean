-- Written by formal/extract from src/iso19111/select.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.compound.s04
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.select.s02
import ProjModel.Gen.iso19111.select.s12

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.select.same_datum_noop {α : Type} [Num α] (source : String) (target : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.ExactChoice α)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.create (α := α)
  let db := t'1
  let t'2 ← (Gen.iso19111.json.create_from_user_input (α := α)) ((Gen.iso19111.factory.add_type_crs_if_needed (α := α)) source) db
  let source_crs := t'2
  let t'3 ← (Gen.iso19111.json.create_from_user_input (α := α)) ((Gen.iso19111.factory.add_type_crs_if_needed (α := α)) target) db
  let target_crs := t'3
  let t'4 ← Rs.okOr ((Gen.iso19111.compound.null_offset (α := α)) source_crs target_crs) (Gen.iso19111.model.FactoryError.Format ("no null offset from " ++ source ++ " to " ++ target))
  let operation := t'4
  let t'5 ← (Gen.iso19111.select.export_operation (α := α)) operation db
  let definition := t'5
  return ({ definition := definition, operation := operation, source := source_crs, target := target_crs } : (Gen.iso19111.select.ExactChoice α))

end ProjModel

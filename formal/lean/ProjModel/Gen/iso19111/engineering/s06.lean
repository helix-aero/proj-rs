-- Written by formal/extract from src/iso19111/engineering.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.derived.s03
import ProjModel.Gen.iso19111.engineering.s04
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.engineering.engineering_operations {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let vertical := (match source with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) || (match target with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false)
  if ((vertical = true) ∨ (context.intermediate_use = Gen.iso19111.factory.IntermediateCrsUse.Never)) ∨ ((Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_ENGINEERING_INTERMEDIATE (α := α) : Int)) = true) then
    return #[]
  if ((match source with | Gen.iso19111.model.Crs.Engineering _ => true | _ => false) = true) ∧ (¬ (((Gen.iso19111.derived.is_derived (α := α)) target) = true)) then
    let t'1 ← (Gen.iso19111.engineering.through_registered_crs (α := α)) factory source target epochs context extents
    let found := t'1
    if ¬ (found.isEmpty = true) then
      return found
  if (match target with | Gen.iso19111.model.Crs.Engineering _ => true | _ => false) = true then
    let reversed := ({ source := epochs.target, target := epochs.source } : (Gen.iso19111.factory.Epochs α))
    let t'2 ← (Gen.iso19111.engineering.through_registered_crs (α := α)) factory target source reversed context extents
    let found := t'2
    return found.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
  return #[]

end ProjModel

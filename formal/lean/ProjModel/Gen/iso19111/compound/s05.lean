-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.proj_grid_substitution.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.compound.is_gtiff_shift {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : Bool := Id.run do
  let method_is_gtiff := fun (name : String) => Rs.contains name (Rs.pStr (Gen.iso19111.bound.HORIZONTAL_SHIFT_GTIFF (α := α) : String))
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    if (method_is_gtiff (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation))) = true then
      return true
    return (Gen.iso19111.factory.CoordinateOperationContext.uses_proj_grid_names (α := α) context) && ((Option.map (fun (substituted : (Gen.iso19111.model.Transformation α)) => method_is_gtiff (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) substituted))) ((Gen.iso19111.proj_grid_substitution.substitute_proj_alternative_grid_names (α := α)) transformation (Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context)).toOption.join).getD false)
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    return method_is_gtiff (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion))
  | Gen.iso19111.model.CoordinateOperation.Concatenated _ =>
    return false

end ProjModel

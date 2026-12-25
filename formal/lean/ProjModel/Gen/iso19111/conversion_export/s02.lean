-- Written by formal/extract from src/iso19111/conversion_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.conversion_export.vertical_unit_factor {α : Type} [Num α] (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) : (Except Gen.iso19111.model.FactoryError α) := do
  let (some (Gen.iso19111.model.Crs.Vertical source'1), some (Gen.iso19111.model.Crs.Vertical target'2)) := (source, target)
    | throw (Gen.iso19111.model.FactoryError.Format "Export of EPSG_CODE_METHOD_CHANGE_VERTICAL_UNIT_NO_CONV_FACTOR conversion to a PROJ string requires an input and output vertical CRS")
  return (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) source'1)))) / (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) target'2))))

@[nospecialize] def Gen.iso19111.conversion_export.horizontal_component {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  match crs with | Gen.iso19111.model.Crs.Compound compound => (match Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) 0 with | some (Gen.iso19111.model.Crs.Bound bound) => Gen.iso19111.model.BoundCRS.source_crs (α := α) bound | some first => first | none => crs) | other => other

end ProjModel

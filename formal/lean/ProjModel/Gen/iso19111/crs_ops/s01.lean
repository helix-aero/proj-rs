-- Written by formal/extract from src/iso19111/crs_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.crs_ops.ParameterLinearUnit (α : Type) where
  | Relabel (f0 : (Gen.iso19111.model.UnitOfMeasure α))
  | Convert (f0 : (Gen.iso19111.model.UnitOfMeasure α))
deriving Inhabited

@[nospecialize] def Gen.iso19111.crs_ops.replace_linear_axis {α : Type} [Num α] (axis : (Gen.iso19111.model.Axis α)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.Axis α) := Id.run do
  let mut axis := axis
  if axis.unit.kind = Gen.iso19111.model.UnitKind.Linear then
    axis := ({ axis with unit := unit } : (Gen.iso19111.model.Axis α))
  return axis

@[nospecialize] def Gen.iso19111.crs_ops.same_measure_unit {α : Type} [Num α] (left : (Gen.iso19111.model.UnitOfMeasure α)) (right : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) left) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) right))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) left) - (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) right))) ≤ (1.0e-12 : α)))

@[nospecialize] def Gen.iso19111.crs_ops.relabel_linear {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) (change : (Gen.iso19111.crs_ops.ParameterLinearUnit α)) : (Option (Gen.iso19111.model.Parameter α)) := Id.run do
  let Gen.iso19111.model.ParameterValue.Measure measure := parameter.value
    | return none
  let unit := match change with | Gen.iso19111.crs_ops.ParameterLinearUnit.Relabel unit | Gen.iso19111.crs_ops.ParameterLinearUnit.Convert unit => unit
  if (measure.unit.kind ≠ Gen.iso19111.model.UnitKind.Linear) ∨ (((Gen.iso19111.crs_ops.same_measure_unit (α := α)) measure.unit unit) = true) then
    return none
  let value := match change with | Gen.iso19111.crs_ops.ParameterLinearUnit.Convert unit'2 => Gen.iso19111.model.Measure.convert_to (α := α) measure unit'2 | Gen.iso19111.crs_ops.ParameterLinearUnit.Relabel _ => measure.value
  let mut updated := parameter
  updated := ({ updated with value := (Gen.iso19111.model.ParameterValue.measure (α := α)) value unit } : (Gen.iso19111.model.Parameter α))
  return some updated

end ProjModel

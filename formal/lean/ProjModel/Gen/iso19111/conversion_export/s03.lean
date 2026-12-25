-- Written by formal/extract from src/iso19111/conversion_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.conversion_export.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.transform_export.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.conversion_export.export_proj_based {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError (Bool × Gen.iso19111.pipeline.PipelineFormatter)) := do
  let mut formatter := formatter
  let some text := Gen.iso19111.model.OperationMethod.proj_based_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)
    | return (false, formatter)
  let (some source'2, some target'3) := (source, target)
    | return (false, formatter)
  let (source'4, target'5) := ((Gen.iso19111.conversion_export.horizontal_component (α := α)) source'2, (Gen.iso19111.conversion_export.horizontal_component (α := α)) target'3)
  let projected := fun (crs : (Gen.iso19111.model.Crs α)) => match crs with | Gen.iso19111.model.Crs.Projected _ | Gen.iso19111.model.Crs.DerivedProjected _ => true | _ => false
  if ¬ (((projected source'4) = true) ∧ ((projected target'5) = true)) then
    let t'7 := Gen.iso19111.pipeline.PipelineFormatter.ingest_proj_string (α := α) formatter text
    formatter := t'7
    return (true, formatter)
  let Gen.iso19111.model.Crs.Projected source'8 := source'4
    | return (false, formatter)
  let mut t'10 : (Array (Gen.iso19111.model.Axis α)) := default
  match target'5 with
  | Gen.iso19111.model.Crs.Projected projected'11 =>
    t'10 := Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected'11)
  | Gen.iso19111.model.Crs.DerivedProjected derived =>
    t'10 := Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.DerivedProjectedCRS.coordinate_system' (α := α) derived)
  | _ =>
    return (false, formatter)
  let target_axes := t'10
  let t'16 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'16
  let t'18 := Gen.iso19111.transform_export.cartesian_unit_and_axis_swap (α := α) (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) source'8)) formatter
  formatter := t'18
  let t'20 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'20
  let t'22 := Gen.iso19111.pipeline.PipelineFormatter.ingest_proj_string (α := α) formatter text
  formatter := t'22
  let t'24 := Gen.iso19111.transform_export.cartesian_unit_and_axis_swap (α := α) target_axes formatter
  formatter := t'24
  return (true, formatter)

@[nospecialize] def Gen.iso19111.conversion_export.export_proj_method {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError (Bool × Gen.iso19111.pipeline.PipelineFormatter)) := do
  let mut formatter := formatter
  let some method := Rs.stripPrefix (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)) (Rs.pStr "PROJ ")
    | return (false, formatter)
  let is_vertical := fun (crs : (Gen.iso19111.model.Crs α)) => (match crs with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) || (match crs with | Gen.iso19111.model.Crs.Derived derived => (if ((Gen.iso19111.niche.DerivedCRS.kind (α := α) derived) = Gen.iso19111.niche.DerivedKind.Vertical) then true else (match crs with | _ => false)) | _ => (match crs with | _ => false))
  let mut t'1 : (Option (Array (Gen.iso19111.model.Axis α))) := default
  let t'2 := source
  match t'2 with
  | Gen.iso19111.model.Crs.Projected projected =>
    t'1 := some (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected))
  | _ =>
    let other := t'2
    if ((is_vertical other) = true) then
      t'1 := none
    else
      match t'2 with
      | _ =>
        return (false, formatter)
  let source_axes := t'1
  let mut t'5 : (Option (Array (Gen.iso19111.model.Axis α))) := default
  let t'6 := target
  match t'6 with
  | Gen.iso19111.model.Crs.DerivedProjected derived =>
    t'5 := some (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.DerivedProjectedCRS.coordinate_system' (α := α) derived))
  | _ =>
    let other := t'6
    if ((is_vertical other) = true) then
      t'5 := none
    else
      match t'6 with
      | _ =>
        return (false, formatter)
  let target_axes := t'5
  let mut values : (Array (String × α)) := #[]
  for parameter in Gen.iso19111.model.Conversion.parameters' (α := α) conversion do
    let Gen.iso19111.model.ParameterValue.Measure measure := Gen.iso19111.model.Parameter.value' (α := α) parameter
      | throw (Gen.iso19111.model.FactoryError.Format "a PROJ method with a parameter that is not a measure has no PROJ string in this crate")
    if (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) measure)) ≠ Gen.iso19111.model.UnitKind.Linear then
      throw (Gen.iso19111.model.FactoryError.Format "a PROJ method with an angular parameter has no PROJ string in this crate")
    values := values.push (Gen.iso19111.model.Parameter.name' (α := α) parameter, Gen.iso19111.model.Measure.si_value (α := α) measure)
  match source_axes with
  | some axes =>
    let t'12 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'12
    let t'14 := Gen.iso19111.transform_export.cartesian_unit_and_axis_swap (α := α) axes formatter
    formatter := t'14
    let t'16 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'16
  | _ =>
    pure ()
  let mut tokens := Rs.split method (Rs.pChar ' ')
  let t'18 := Rs.getO tokens 0
  tokens := Rs.slice tokens 1 (Int.ofNat tokens.size)
  let t'20 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter (t'18.getD default)
  formatter := t'20
  for token in tokens do
    match Rs.splitOnce token (Rs.pChar '=') with
    | some (key, value) =>
      let t'22 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter key value
      formatter := t'22
    | none =>
      let t'24 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter token
      formatter := t'24
  for (name, value) in values do
    let t'26 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter name ((Gen.iso19111.pipeline.proj_number (α := α)) value)
    formatter := t'26
  match target_axes with
  | some axes =>
    let t'29 := Gen.iso19111.transform_export.cartesian_unit_and_axis_swap (α := α) axes formatter
    formatter := t'29
  | _ =>
    pure ()
  return (true, formatter)

end ProjModel

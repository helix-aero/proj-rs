-- Written by formal/extract from src/iso19111/transform_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.parammap.s01
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.projstring.s01
import ProjModel.Gen.iso19111.transform_export.s00
import ProjModel.Gen.iso19111.transform_export.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.transform_export.epsg_method_code {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) : Int := Id.run do
  let method := Gen.iso19111.model.Transformation.method' (α := α) operation
  let identified := if (Gen.iso19111.model.OperationMethod.code_space' (α := α) method) = "EPSG" then ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.OperationMethod.code' (α := α) method)).toOption.getD (0 : Int)) else (0 : Int)
  if identified ≠ (0 : Int) then
    return identified
  return (Option.map (fun (known : Gen.iso19111.parammap.MethodMap) => known.epsg_code) ((Gen.iso19111.parammap.method_by_name (α := α)) (Gen.iso19111.model.OperationMethod.name' (α := α) method))).getD (0 : Int)

@[nospecialize] def Gen.iso19111.transform_export.helmert_kind {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) : (Option Gen.iso19111.transform_export.HelmertKind) :=
  (let code := (Gen.iso19111.transform_export.epsg_method_code (α := α)) operation; let name := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation); let count := Int.ofNat (Gen.iso19111.model.Transformation.parameters' (α := α) operation).size; let time_dependent := (Gen.iso19111.transform_export.is_time_dependent (α := α)) name; let is_position_vector := ((Gen.iso19111.transform_export.ci_contains (α := α)) name "Position Vector") || ((Gen.iso19111.transform_export.ci_contains (α := α)) name "PV"); let is_coordinate_frame := ((Gen.iso19111.transform_export.ci_contains (α := α)) name "Coordinate Frame") || ((Gen.iso19111.transform_export.ci_contains (α := α)) name "CF"); let form := fun position_vector params full_matrix => ({ position_vector := position_vector, params := params, full_matrix := full_matrix } : Gen.iso19111.transform_export.HelmertKind); if (decide ((code = (1132 : Int)) ∨ (code = (1133 : Int)) ∨ (code = (1140 : Int)))) = true then (some (form false Gen.iso19111.transform_export.HelmertParams.Seven true)) else (if (((count = (7 : Int)) ∧ (is_coordinate_frame = true)) ∧ (¬ (time_dependent = true))) ∨ ((decide ((code = (1032 : Int)) ∨ (code = (9607 : Int)) ∨ (code = (1038 : Int)) ∨ (code = (1149 : Int)))) = true) then (some (form false Gen.iso19111.transform_export.HelmertParams.Seven false)) else (if (((count = (15 : Int)) ∧ (is_coordinate_frame = true)) ∧ (time_dependent = true)) ∨ ((decide ((1056 : Int) ≤ code ∧ code ≤ (1058 : Int))) = true) then (some (form false Gen.iso19111.transform_export.HelmertParams.Fifteen false)) else (if (((count = (7 : Int)) ∧ (is_position_vector = true)) ∧ (¬ (time_dependent = true))) ∨ ((decide ((code = (1033 : Int)) ∨ (code = (9606 : Int)) ∨ (code = (1037 : Int)))) = true) then (some (form true Gen.iso19111.transform_export.HelmertParams.Seven false)) else (if (((count = (15 : Int)) ∧ (is_position_vector = true)) ∧ (time_dependent = true)) ∨ ((decide ((1053 : Int) ≤ code ∧ code ≤ (1055 : Int))) = true) then (some (form true Gen.iso19111.transform_export.HelmertParams.Fifteen false)) else (if ((count = (3 : Int)) ∧ (((Gen.iso19111.transform_export.ci_contains (α := α)) name "Geocentric translations") = true)) ∨ ((decide ((code = (1031 : Int)) ∨ (code = (9603 : Int)) ∨ (code = (1035 : Int)))) = true) then (some (form true Gen.iso19111.transform_export.HelmertParams.Three false)) else none))))))

@[nospecialize] def Gen.iso19111.transform_export.measure_in {α : Type} [Num α] (parameters : (Array (Gen.iso19111.model.Parameter α))) (code : Int) : (Option (Gen.iso19111.model.Measure α)) :=
  parameters.findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => if (Gen.iso19111.model.Parameter.epsg_code (α := α) parameter) = code then (match Gen.iso19111.model.Parameter.value' (α := α) parameter with | Gen.iso19111.model.ParameterValue.Measure measure => some measure | _ => none) else none)

@[nospecialize] def Gen.iso19111.transform_export.measure_of_method {α : Type} [Num α] (method_name : String) (parameters : (Array (Gen.iso19111.model.Parameter α))) (code : Int) : (Option (Gen.iso19111.model.Measure α)) := do
  match (Gen.iso19111.transform_export.measure_in (α := α)) parameters code with
  | some measure =>
    return (← some measure)
  | _ =>
    pure ()
  let t'1 ← (Gen.iso19111.parammap.method_by_name (α := α)) method_name
  let method := t'1
  let t'2 ← method.params.find? (fun (known : Gen.iso19111.parammap.ParamMap) => decide (known.epsg_code = code))
  let known := t'2
  (parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Gen.iso19111.model.Parameter.code' (α := α) parameter).isEmpty && ((Gen.iso19111.buildop.names_match (α := α)) (Gen.iso19111.model.Parameter.name' (α := α) parameter) known.wkt2_name))).bind (fun (parameter : (Gen.iso19111.model.Parameter α)) => match Gen.iso19111.model.Parameter.value' (α := α) parameter with | Gen.iso19111.model.ParameterValue.Measure measure => some measure | _ => none)

@[nospecialize] def Gen.iso19111.transform_export.measure_by_code {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (code : Int) : (Option (Gen.iso19111.model.Measure α)) :=
  (Gen.iso19111.transform_export.measure_of_method (α := α)) (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)) (Gen.iso19111.model.Transformation.parameters' (α := α) operation) code

@[nospecialize] def Gen.iso19111.transform_export.si_value {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (code : Int) : α :=
  (Option.map (Gen.iso19111.model.Measure.si_value (α := α)) ((Gen.iso19111.transform_export.measure_by_code (α := α)) operation code)).getD (0.0 : α)

@[nospecialize] def Gen.iso19111.transform_export.numeric {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (code : Int) (to_si : α) : α :=
  ((Gen.iso19111.transform_export.si_value (α := α)) operation code) / to_si

@[nospecialize] def Gen.iso19111.transform_export.affine_steps {α : Type} [Num α] (method_name : String) (parameters : (Array (Gen.iso19111.model.Parameter α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut formatter := formatter
  let raw := fun code => (Option.map (Gen.iso19111.model.Measure.value' (α := α)) ((Gen.iso19111.transform_export.measure_of_method (α := α)) method_name parameters code)).getD (0.0 : α)
  let t'2 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "affine"
  formatter := t'2
  let t'4 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "xoff" (raw (8623 : Int))
  formatter := t'4
  let t'6 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s11" (raw (8624 : Int))
  formatter := t'6
  let t'8 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s12" (raw (8625 : Int))
  formatter := t'8
  let t'10 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "yoff" (raw (8639 : Int))
  formatter := t'10
  let t'12 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s21" (raw (8640 : Int))
  formatter := t'12
  let t'14 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s22" (raw (8641 : Int))
  formatter := t'14
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.unit_text {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : String :=
  (Option.map (fun (x__ : String) => x__) ((Gen.iso19111.projstring.proj_unit_name (α := α)) unit)).getD ((fun (_ : Unit) => (Gen.iso19111.pipeline.proj_number (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit)) ())

@[nospecialize] def Gen.iso19111.transform_export.proj_linear_name {α : Type} [Num α] (to_si : α) : (Option String) :=
  (Gen.iso19111.projstring.proj_unit_name (α := α)) ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" to_si Gen.iso19111.model.UnitKind.Linear)

@[nospecialize] def Gen.iso19111.transform_export.export_vertical_unit_factor {α : Type} [Num α] (factor : α) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut formatter := formatter
  let forward := (Gen.iso19111.transform_export.proj_linear_name (α := α)) factor
  let reverse := (if (decide (¬ Num.eq factor (0.0 : α))) then some ((Gen.iso19111.transform_export.proj_linear_name (α := α)) ((1.0 : α) / factor)) else none).join
  if forward = (some "m") then
    return formatter
  match forward with
  | some from' =>
    let t'3 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "unitconvert"
    formatter := t'3
    let t'5 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_in" from'
    formatter := t'5
    let t'7 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_out" "m"
    formatter := t'7
  | _ =>
    match reverse with
    | some to =>
      let t'11 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "unitconvert"
      formatter := t'11
      let t'13 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_in" "m"
      formatter := t'13
      let t'15 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_out" to
      formatter := t'15
    | _ =>
      if (Num.abs (factor - ((Gen.iso19111.transform_export.FOOT (α := α) : α) / (Gen.iso19111.transform_export.US_FOOT (α := α) : α)))) < (1.0e-10 : α) then
        let t'18 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "unitconvert"
        formatter := t'18
        let t'20 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_in" "ft"
        formatter := t'20
        let t'22 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_out" "us-ft"
        formatter := t'22
      else
        if (Num.abs (factor - ((Gen.iso19111.transform_export.US_FOOT (α := α) : α) / (Gen.iso19111.transform_export.FOOT (α := α) : α)))) < (1.0e-10 : α) then
          let t'24 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "unitconvert"
          formatter := t'24
          let t'26 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_in" "us-ft"
          formatter := t'26
          let t'28 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_out" "ft"
          formatter := t'28
        else
          let t'30 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "affine"
          formatter := t'30
          let t'32 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s33" factor
          formatter := t'32
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.change_vertical_unit_by_factor {α : Type} [Num α] (factor : α) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.transform_export.export_vertical_unit_factor (α := α) factor formatter
  formatter := t'2
  return formatter

inductive Gen.iso19111.transform_export.Geodetic (α : Type) where
  | Geographic (f0 : (Gen.iso19111.model.GeographicCRS α))
  | Geocentric (f0 : (Gen.iso19111.model.GeocentricCRS α))
  | Spherical (f0 : (Gen.iso19111.model.SphericalGeodeticCRS α))
deriving Inhabited

@[nospecialize] def Gen.iso19111.transform_export.bound_base.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.Crs α))) (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match crs with | Gen.iso19111.model.Crs.Bound bound => (rec') (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) | other => some other

@[nospecialize] def Gen.iso19111.transform_export.bound_base.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.Crs α)) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.transform_export.bound_base.once (α := α) (Gen.iso19111.transform_export.bound_base.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.transform_export.bound_base {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.transform_export.bound_base.once (α := α) (Gen.iso19111.transform_export.bound_base.deep (α := α) Rs.loopFuel) crs

@[nospecialize] def Gen.iso19111.transform_export.geodetic_direct {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.transform_export.Geodetic α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => some (Gen.iso19111.transform_export.Geodetic.Geographic geographic) | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric geocentric) => some (Gen.iso19111.transform_export.Geodetic.Geocentric geocentric) | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical spherical) => some (Gen.iso19111.transform_export.Geodetic.Spherical spherical) | _ => none

@[nospecialize] def Gen.iso19111.transform_export.geodetic_front {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.transform_export.Geodetic α)) :=
  match crs with | Gen.iso19111.model.Crs.Compound compound => (Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) 0).bind (Gen.iso19111.transform_export.geodetic_direct (α := α)) | other => (Gen.iso19111.transform_export.geodetic_direct (α := α)) other

@[nospecialize] def Gen.iso19111.transform_export.angular_unit_and_axis_swap {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let some first := Rs.getO axes 0
    | throw (Gen.iso19111.model.FactoryError.Format "a geographic CRS has no axis")
  let t'3 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "unitconvert"
  formatter := t'3
  let t'5 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "xy_in" "rad"
  formatter := t'5
  let with_z := (decide ((Int.ofNat axes.size) = (3 : Int))) && (!(Gen.iso19111.pipeline.PipelineFormatter.omits_z_unit_conversion (α := α) formatter))
  if with_z = true then
    let t'7 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_in" "m"
    formatter := t'7
  let t'9 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "xy_out" ((Gen.iso19111.transform_export.unit_text (α := α)) (Gen.iso19111.model.Axis.unit' (α := α) first))
  formatter := t'9
  match (with_z, Rs.getO axes (2 : Int)) with
  | (true, some height) =>
    let t'11 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_out" ((Gen.iso19111.transform_export.unit_text (α := α)) (Gen.iso19111.model.Axis.unit' (α := α) height))
    formatter := t'11
  | _ =>
    pure ()
  let t'13 := Gen.iso19111.transform_export.axis_swap (α := α) axes formatter
  formatter := t'13
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.geocentric_unit_steps {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let some axis := Rs.getO axes 0
    | throw (Gen.iso19111.model.FactoryError.Format "a geocentric CRS has no axis")
  let unit := Gen.iso19111.model.Axis.unit' (α := α) axis
  if ((Gen.iso19111.transform_export.units_equivalent (α := α)) unit (Gen.iso19111.model.UnitOfMeasure.metre (α := α))) = true then
    return formatter
  let t'3 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "unitconvert"
  formatter := t'3
  let t'5 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "xy_in" "m"
  formatter := t'5
  let t'7 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_in" "m"
  formatter := t'7
  let text := (Gen.iso19111.transform_export.unit_text (α := α)) unit
  let t'9 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "xy_out" text
  formatter := t'9
  let t'11 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_out" text
  formatter := t'11
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.similarity_steps {α : Type} [Num α] (method_name : String) (parameters : (Array (Gen.iso19111.model.Parameter α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut formatter := formatter
  let raw := fun code => (Option.map (Gen.iso19111.model.Measure.value' (α := α)) ((Gen.iso19111.transform_export.measure_of_method (α := α)) method_name parameters code)).getD (0.0 : α)
  let si := fun code => (Option.map (Gen.iso19111.model.Measure.si_value (α := α)) ((Gen.iso19111.transform_export.measure_of_method (α := α)) method_name parameters code)).getD (0.0 : α)
  let xt0 := raw (8621 : Int)
  let yt0 := raw (8622 : Int)
  let scale := raw (1061 : Int)
  let angle := si (8614 : Int)
  let t'2 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "affine"
  formatter := t'2
  let t'4 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "xoff" xt0
  formatter := t'4
  let t'6 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s11" (scale * (Num.cos angle))
  formatter := t'6
  let t'8 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s12" (scale * (Num.sin angle))
  formatter := t'8
  let t'10 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "yoff" yt0
  formatter := t'10
  let t'12 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s21" ((-scale) * (Num.sin angle))
  formatter := t'12
  let t'14 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s22" (scale * (Num.cos angle))
  formatter := t'14
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.linear_unit_convert {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut formatter := formatter
  if Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit) (1.0 : α) then
    return formatter
  let t'2 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "unitconvert"
  formatter := t'2
  let t'4 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_in" "m"
  formatter := t'4
  match (Gen.iso19111.projstring.proj_unit_name (α := α)) unit with
  | some name =>
    let t'6 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_out" name
    formatter := t'6
  | none =>
    let t'8 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "z_out" (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit)
    formatter := t'8
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.cartesian_unit_and_axis_swap {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut formatter := formatter
  let some first := Rs.getO axes 0
    | return formatter
  let unit := Gen.iso19111.model.Axis.unit' (α := α) first
  let height := if (Int.ofNat axes.size) = (3 : Int) then (Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO axes (2 : Int))) else none
  let metre := Gen.iso19111.model.UnitOfMeasure.metre (α := α)
  let metric := ((Gen.iso19111.transform_export.units_equivalent (α := α)) unit metre) && ((Option.map (fun (height'2 : (Gen.iso19111.model.UnitOfMeasure α)) => (Gen.iso19111.transform_export.units_equivalent (α := α)) height'2 metre) height).getD true)
  if ¬ (metric = true) then
    let t'4 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "unitconvert"
    formatter := t'4
    let t'6 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "xy_in" "m"
    formatter := t'6
    if height.isSome = true then
      let t'8 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_in" "m"
      formatter := t'8
    let t'10 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "xy_out" ((Gen.iso19111.transform_export.unit_text (α := α)) unit)
    formatter := t'10
    match height with
    | some height'11 =>
      let t'14 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_out" ((Gen.iso19111.transform_export.unit_text (α := α)) height'11)
      formatter := t'14
    | _ =>
      pure ()
  match (Gen.iso19111.projstring.axes_order (α := α)) axes with
  | some order =>
    let t'17 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "axisswap"
    formatter := t'17
    let t'19 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "order" order
    formatter := t'19
  | _ =>
    pure ()
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.conversion_method_code {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) : Int :=
  (let method := Gen.iso19111.model.Conversion.method' (α := α) conversion; if (Gen.iso19111.model.OperationMethod.code_space' (α := α) method) = "EPSG" then ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.OperationMethod.code' (α := α) method)).toOption.getD (0 : Int)) else (0 : Int))

@[nospecialize] def Gen.iso19111.transform_export.parameter_si {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (code : Int) : α :=
  (((Gen.iso19111.model.Conversion.parameters' (α := α) conversion).findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Id.run do
          if (Gen.iso19111.model.Parameter.epsg_code (α := α) parameter) ≠ code then
            return none
          match Gen.iso19111.model.Parameter.value' (α := α) parameter with
          | Gen.iso19111.model.ParameterValue.Measure measure =>
            return some (Gen.iso19111.model.Measure.si_value (α := α) measure)
          | _ =>
            return none))).getD (0.0 : α))

@[nospecialize] def Gen.iso19111.transform_export.parameter_numeric {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (code : Int) (to_si : α) : α :=
  ((Gen.iso19111.transform_export.parameter_si (α := α)) conversion code) / to_si

@[nospecialize] def Gen.iso19111.transform_export.is_geographic_offset {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) : Bool :=
  (let code := (Gen.iso19111.transform_export.conversion_method_code (α := α)) conversion; (decide (code = (Gen.iso19111.transform_export.METHOD_GEOGRAPHIC2D_OFFSETS (α := α) : Int))) || (decide (code = (Gen.iso19111.transform_export.METHOD_GEOGRAPHIC3D_OFFSETS (α := α) : Int))))

@[nospecialize] def Gen.iso19111.transform_export.add_epoch_step {α : Type} [Num α] (year : α) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "set"
  formatter := t'2
  let t'4 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "v_4" year
  formatter := t'4
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.affine {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.transform_export.affine_steps (α := α) (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)) (Gen.iso19111.model.Transformation.parameters' (α := α) operation) formatter
  formatter := t'2
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.measure_by_name {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (name : String) : (Option (Gen.iso19111.model.Measure α)) :=
  (Gen.iso19111.model.Transformation.parameters' (α := α) operation).findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => if ((Gen.iso19111.buildop.names_match (α := α)) (Gen.iso19111.model.Parameter.name' (α := α) parameter) name) = true then (match Gen.iso19111.model.Parameter.value' (α := α) parameter with | Gen.iso19111.model.ParameterValue.Measure measure => some measure | _ => none) else none)

@[nospecialize] def Gen.iso19111.transform_export.raw_value {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (code : Int) : α :=
  (Option.map (Gen.iso19111.model.Measure.value' (α := α)) ((Gen.iso19111.transform_export.measure_by_code (α := α)) operation code)).getD (0.0 : α)

@[nospecialize] def Gen.iso19111.transform_export.affine_3d {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let named := fun (name : String) => (Option.map (Gen.iso19111.model.Measure.value' (α := α)) ((Gen.iso19111.transform_export.measure_by_name (α := α)) operation name)).getD (0.0 : α)
  let t'2 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "affine"
  formatter := t'2
  let t'4 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "xoff" ((Gen.iso19111.transform_export.raw_value (α := α)) operation (8623 : Int))
  formatter := t'4
  let t'6 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s11" ((Gen.iso19111.transform_export.raw_value (α := α)) operation (8624 : Int))
  formatter := t'6
  let t'8 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s12" ((Gen.iso19111.transform_export.raw_value (α := α)) operation (8625 : Int))
  formatter := t'8
  let t'10 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s13" (named "A3")
  formatter := t'10
  let t'12 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "yoff" ((Gen.iso19111.transform_export.raw_value (α := α)) operation (8639 : Int))
  formatter := t'12
  let t'14 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s21" ((Gen.iso19111.transform_export.raw_value (α := α)) operation (8640 : Int))
  formatter := t'14
  let t'16 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s22" ((Gen.iso19111.transform_export.raw_value (α := α)) operation (8641 : Int))
  formatter := t'16
  let t'18 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s23" (named "B3")
  formatter := t'18
  let t'20 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "zoff" (named "C0")
  formatter := t'20
  let t'22 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s31" (named "C1")
  formatter := t'22
  let t'24 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s32" (named "C2")
  formatter := t'24
  let t'26 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s33" (named "C3")
  formatter := t'26
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.grid_offset_axes {α : Type} [Num α] (crs : (Option (Gen.iso19111.model.Crs α))) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Axis α))) := do
  match crs with
  | some (Gen.iso19111.model.Crs.Projected projected) =>
    return Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected)
  | some (Gen.iso19111.model.Crs.Engineering engineering) =>
    let Gen.iso19111.model.CoordinateSystem.Cartesian cartesian := Gen.iso19111.model.EngineeringCRS.coordinate_system' (α := α) engineering
      | throw (Gen.iso19111.model.FactoryError.Format "Can apply Cartesian grid offsets only to EngineeringCRS with CartesianCS")
    let metric := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => (Gen.iso19111.transform_export.units_equivalent (α := α)) (Gen.iso19111.model.Axis.unit' (α := α) axis) (Gen.iso19111.model.UnitOfMeasure.metre (α := α))) (Rs.getO (Gen.iso19111.model.CartesianCS.axes' (α := α) cartesian) 0)).getD false
    if ¬ (metric = true) then
      throw (Gen.iso19111.model.FactoryError.Format "Can apply Cartesian grid offsets only to EngineeringCRS with CartesianCS with metre unit")
    return Gen.iso19111.model.CartesianCS.axes' (α := α) cartesian
  | _ =>
    throw (Gen.iso19111.model.FactoryError.Format "Can apply Cartesian grid offsets only to ProjectedCRS or EngineeringCRS")

@[nospecialize] def Gen.iso19111.transform_export.cartesian_grid_offsets {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let easting := (Gen.iso19111.transform_export.numeric (α := α)) operation (8728 : Int) (1.0 : α)
  let northing := (Gen.iso19111.transform_export.numeric (α := α)) operation (8729 : Int) (1.0 : α)
  let t'1 ← (Gen.iso19111.transform_export.grid_offset_axes (α := α)) source
  let source_axes := t'1
  let t'2 ← (Gen.iso19111.transform_export.grid_offset_axes (α := α)) target
  let target_axes := t'2
  let t'4 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'4
  let t'6 := Gen.iso19111.transform_export.cartesian_unit_and_axis_swap (α := α) source_axes formatter
  formatter := t'6
  let t'8 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'8
  if (¬ Num.eq easting (0.0 : α)) ∨ (¬ Num.eq northing (0.0 : α)) then
    let t'10 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "affine"
    formatter := t'10
    let t'12 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "xoff" easting
    formatter := t'12
    let t'14 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "yoff" northing
    formatter := t'14
  let t'16 := Gen.iso19111.transform_export.cartesian_unit_and_axis_swap (α := α) target_axes formatter
  formatter := t'16
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.change_vertical_unit {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.transform_export.export_vertical_unit_factor (α := α) ((Gen.iso19111.transform_export.si_value (α := α)) operation (1051 : Int)) formatter
  formatter := t'2
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.write_geoid_shift {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (crs : (Option (Gen.iso19111.model.Crs α))) (shift : Gen.iso19111.transform_export.GeoidShift) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let vertical := match crs with | some (Gen.iso19111.model.Crs.Compound compound) => Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) (1 : Int) | other => other
  let some (Gen.iso19111.model.Crs.Vertical vertical'1) := vertical
    | let message := match shift with | Gen.iso19111.transform_export.GeoidShift.Forward => "Can apply Geographic3D to GravityRelatedHeight only to VerticalCRS" | Gen.iso19111.transform_export.GeoidShift.InverseMethod => "Inverse of Geographic3D to GravityRelatedHeight only to VerticalCRS"
      throw (Gen.iso19111.model.FactoryError.Format message)
  let geoid_height := (Gen.iso19111.transform_export.si_value (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_GEOID_HEIGHT (α := α) : Int)
  let zoff := match shift with | Gen.iso19111.transform_export.GeoidShift.Forward => -geoid_height | Gen.iso19111.transform_export.GeoidShift.InverseMethod => geoid_height
  if ¬ Num.eq zoff (0.0 : α) then
    let t'3 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "affine"
    formatter := t'3
    let t'5 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "zoff" zoff
    formatter := t'5
  let unit := Gen.iso19111.model.Axis.unit' (α := α) (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) vertical'1))
  if ¬ Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit) (1.0 : α) then
    let t'7 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "unitconvert"
    formatter := t'7
    let t'9 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_in" "m"
    formatter := t'9
    match (Gen.iso19111.projstring.proj_unit_name (α := α)) unit with
    | some name =>
      let t'11 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "z_out" name
      formatter := t'11
    | none =>
      let t'13 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "z_out" (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit)
      formatter := t'13
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.constant_geoid_height {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let t'3 := Gen.iso19111.transform_export.write_geoid_shift (α := α) operation target Gen.iso19111.transform_export.GeoidShift.Forward formatter
  match t'3 with
  | .ok t'2 =>
    formatter := t'2
  | .error _ => pure ()
  Except.map (fun _ => ()) t'3
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.primary_grid {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) : (Except Gen.iso19111.model.FactoryError String) :=
  Rs.okOr ((Gen.iso19111.model.Transformation.parameters' (α := α) operation).findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => match Gen.iso19111.model.Parameter.value' (α := α) parameter with | Gen.iso19111.model.ParameterValue.Filename name => some name | _ => none)) (Gen.iso19111.model.FactoryError.Format ((Gen.iso19111.model.Transformation.name (α := α) operation) ++ " has no grid file"))

@[nospecialize] def Gen.iso19111.transform_export.epoch_years {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (code : Int) : (Option α) :=
  Option.map (fun (measure : (Gen.iso19111.model.Measure α)) => if Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Measure.unit' (α := α) measure)) (Gen.iso19111.transform_export.YEAR (α := α) : α) then (Gen.iso19111.model.Measure.value' (α := α) measure) else ((Gen.iso19111.model.Measure.si_value (α := α) measure) / (Gen.iso19111.transform_export.YEAR (α := α) : α))) ((Gen.iso19111.transform_export.measure_by_code (α := α)) operation code)

@[nospecialize] def Gen.iso19111.transform_export.file_by_name {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (name : String) : (Option String) :=
  ((Gen.iso19111.model.Transformation.parameters' (α := α) operation).findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Id.run do
          if (Gen.iso19111.model.Parameter.name' (α := α) parameter) ≠ name then
            return none
          match Gen.iso19111.model.Parameter.value' (α := α) parameter with
          | Gen.iso19111.model.ParameterValue.Filename file =>
            return some file
          | _ =>
            return none)))

@[nospecialize] def Gen.iso19111.transform_export.geocentric_endpoints {α : Type} [Num α] (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (method : String) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Crs α) × (Gen.iso19111.model.Crs α))) :=
  (let refused := fun (_ : Unit) => Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to a geocentric CRS"); let geocentric := fun (crs : (Gen.iso19111.model.Crs α)) => match (Gen.iso19111.transform_export.geodetic_direct (α := α)) crs with | some (Gen.iso19111.transform_export.Geodetic.Geocentric _) => true | _ => false; (let t'1 := (source, target); match t'1 with | (some source'2, some target'3) => (if (((geocentric source'2) = true) ∧ ((geocentric target'3) = true)) then (.ok (source'2, target'3)) else (match t'1 with | _ => .error (refused ()))) | _ => (match t'1 with | _ => .error (refused ()))))

@[nospecialize] def Gen.iso19111.transform_export.geocentric_unit {α : Type} [Num α] (geodetic : (Gen.iso19111.transform_export.Geodetic α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  match geodetic with
  | Gen.iso19111.transform_export.Geodetic.Geocentric geocentric =>
    let t'4 := Gen.iso19111.transform_export.geocentric_unit_steps (α := α) (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.GeocentricCRS.coordinate_system' (α := α) geocentric)) formatter
    match t'4 with
    | .ok t'3 =>
      formatter := t'3
    | .error _ => pure ()
    Except.map (fun _ => ()) t'4
    return formatter
  | Gen.iso19111.transform_export.Geodetic.Geographic _ | Gen.iso19111.transform_export.Geodetic.Spherical _ =>
    throw ((Gen.iso19111.transform_export.not_geodetic_or_geographic (α := α)) "Helmert")

@[nospecialize] def Gen.iso19111.transform_export.target_epoch_years {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) : (Except Gen.iso19111.model.FactoryError α) :=
  Rs.okOr ((Gen.iso19111.transform_export.epoch_years (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_TARGET_EPOCH (α := α) : Int)) (Gen.iso19111.model.FactoryError.Format "Missing parameter target epoch")

@[nospecialize] def Gen.iso19111.transform_export.file_by_code {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (code : Int) : (Option String) :=
  ((Gen.iso19111.model.Transformation.parameters' (α := α) operation).findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Id.run do
          if (Gen.iso19111.model.Parameter.epsg_code (α := α) parameter) ≠ code then
            return none
          match Gen.iso19111.model.Parameter.value' (α := α) parameter with
          | Gen.iso19111.model.ParameterValue.Filename name =>
            return some name
          | _ =>
            return none)))

@[nospecialize] def Gen.iso19111.transform_export.velocity_grid_file {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) : (Except Gen.iso19111.model.FactoryError String) :=
  Rs.okOr (((Gen.iso19111.transform_export.file_by_code (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_POINT_MOTION_VELOCITY_GRID_FILE (α := α) : Int)).or ((Gen.iso19111.transform_export.file_by_code (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_POINT_MOTION_VELOCITY_NORTH_GRID_FILE (α := α) : Int))) (Gen.iso19111.model.FactoryError.Format "Missing parameter Point motion velocity grid file")

@[nospecialize] def Gen.iso19111.transform_export.horizontal_unit_and_axis_swap {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let some first := Rs.getO axes 0
    | throw (Gen.iso19111.model.FactoryError.Format "a geographic CRS has no axis")
  let t'3 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "unitconvert"
  formatter := t'3
  let t'5 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "xy_in" "rad"
  formatter := t'5
  let t'7 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "xy_out" ((Gen.iso19111.transform_export.unit_text (α := α)) (Gen.iso19111.model.Axis.unit' (α := α) first))
  formatter := t'7
  let t'9 := Gen.iso19111.transform_export.axis_swap (α := α) axes formatter
  formatter := t'9
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.vertical_of {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.VerticalCRS α)) :=
  match crs with | Gen.iso19111.model.Crs.Vertical vertical => some vertical | Gen.iso19111.model.Crs.Compound compound => (Gen.iso19111.model.CompoundCRS.components' (α := α) compound).findSome? (fun (component : (Gen.iso19111.model.Crs α)) => match component with | Gen.iso19111.model.Crs.Vertical vertical => some vertical | _ => none) | _ => none

@[nospecialize] def Gen.iso19111.transform_export.ShiftedSide.export' {α : Type} [Num α] (self : (Gen.iso19111.transform_export.ShiftedSide α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  match self.pole with
  | some pole =>
    let t'3 := Gen.iso19111.pipeline.PipelineFormatter.ingest_proj_string (α := α) formatter pole
    formatter := t'3
  | _ =>
    pure ()
  let t'7 := Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) self.axes formatter
  match t'7 with
  | .ok t'6 =>
    formatter := t'6
  | .error _ => pure ()
  Except.map (fun _ => ()) t'7
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.projected_unit_and_axis_swap {α : Type} [Num α] (projected : (Gen.iso19111.model.ProjectedCRS α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.transform_export.cartesian_unit_and_axis_swap (α := α) (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected)) formatter
  formatter := t'2
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.vertical_grid_shift {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError (Bool × Gen.iso19111.pipeline.PipelineFormatter)) := do
  let mut formatter := formatter
  let code := (Gen.iso19111.transform_export.epsg_method_code (α := α)) operation
  if code = (Gen.iso19111.transform_export.METHOD_VERTCON (α := α) : Int) then
    let some file := (Gen.iso19111.transform_export.file_by_code (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_VERTICAL_OFFSET_FILE (α := α) : Int)
      | return (false, formatter)
    let grid := Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter file
    let multiplier := if (Rs.contains grid (Rs.pStr ".tif")) = true then (1.0 : α) else (0.001 : α)
    let t'2 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "vgridshift"
    formatter := t'2
    let t'4 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "grids" grid
    formatter := t'4
    let t'6 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "multiplier" multiplier
    formatter := t'6
    return (true, formatter)
  let reverse := (decide (code = (Gen.iso19111.transform_export.METHOD_NRCAN_BYN (α := α) : Int))) || (decide (code = (Gen.iso19111.transform_export.METHOD_NRCAN_GEOID_DIFFERENCE (α := α) : Int)))
  if (¬ (reverse = true)) ∧ (¬ (((Gen.iso19111.transform_export.REGULAR_VERTICAL_GRID_METHODS (α := α) : (Array Int)).contains code) = true)) then
    return (false, formatter)
  let file := ((Gen.iso19111.transform_export.file_by_code (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_VERTICAL_OFFSET_FILE (α := α) : Int)).or ((Gen.iso19111.transform_export.file_by_code (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_GEOID_MODEL_DIFFERENCE_FILE (α := α) : Int))
  let some file'7 := file
    | return (false, formatter)
  let grid := Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter file'7
  let t'9 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "vgridshift"
  formatter := t'9
  let t'11 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "grids" grid
  formatter := t'11
  let t'13 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "multiplier" (if reverse = true then (-1.0 : α) else (1.0 : α))
  formatter := t'13
  return (true, formatter)

@[nospecialize] def Gen.iso19111.transform_export.inverse_constant_geoid_height {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let t'3 := Gen.iso19111.transform_export.write_geoid_shift (α := α) operation source Gen.iso19111.transform_export.GeoidShift.InverseMethod formatter
  match t'3 with
  | .ok t'2 =>
    formatter := t'2
  | .error _ => pure ()
  Except.map (fun _ => ()) t'3
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.ellipsoids_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Ellipsoid α)) (right : (Gen.iso19111.model.Ellipsoid α)) : Bool :=
  (let (a, b) := (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) left), Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) right)); let (f, g) := (Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) left, Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) right); (decide ((Num.abs (a - b)) ≤ ((1.0e-10 : α) * (Num.abs a)))) && (decide ((Num.abs (f - g)) ≤ ((1.0e-10 : α) * (Num.abs f)))))

@[nospecialize] def Gen.iso19111.transform_export.seismic_bin_grid {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (code : Int) (source : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let origin_i := (Gen.iso19111.transform_export.si_value (α := α)) operation (8733 : Int)
  let origin_j := (Gen.iso19111.transform_export.si_value (α := α)) operation (8734 : Int)
  let origin_easting := (Gen.iso19111.transform_export.numeric (α := α)) operation (8735 : Int) (1.0 : α)
  let origin_northing := (Gen.iso19111.transform_export.numeric (α := α)) operation (8736 : Int) (1.0 : α)
  let scale_factor := (Gen.iso19111.transform_export.si_value (α := α)) operation (8737 : Int)
  let width_i := (Gen.iso19111.transform_export.numeric (α := α)) operation (8738 : Int) (1.0 : α)
  let width_j := (Gen.iso19111.transform_export.numeric (α := α)) operation (8739 : Int) (1.0 : α)
  let theta := (Gen.iso19111.transform_export.numeric (α := α)) operation (8740 : Int) (1.0 : α)
  let increment_i := (Gen.iso19111.transform_export.si_value (α := α)) operation (8741 : Int)
  let increment_j := (Gen.iso19111.transform_export.si_value (α := α)) operation (8742 : Int)
  if ((Num.eq scale_factor (0.0 : α)) ∨ (Num.eq width_i (0.0 : α))) ∨ (Num.eq width_j (0.0 : α)) then
    throw (Gen.iso19111.model.FactoryError.Format "Invalid seismic bin grid operation: the scale factor of the bin grid and the bin widths must be non-zero")
  let scale_i := increment_i / (scale_factor * width_i)
  let scale_j := increment_j / (scale_factor * width_j)
  let sign_i := if code = (Gen.iso19111.transform_export.METHOD_SEISMIC_BIN_GRID_I_EQ_J_PLUS_90 (α := α) : Int) then (1.0 : α) else (-1.0 : α)
  let s11 := (sign_i * scale_i) * (Num.cos theta)
  let s12 := ((-sign_i) * scale_i) * (Num.sin theta)
  let s21 := scale_j * (Num.sin theta)
  let s22 := scale_j * (Num.cos theta)
  let xoff := origin_i - ((s11 * origin_easting) + (s12 * origin_northing))
  let yoff := origin_j - ((s21 * origin_easting) + (s22 * origin_northing))
  match source with
  | some (Gen.iso19111.model.Crs.Projected projected) =>
    let t'3 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'3
    let t'5 := Gen.iso19111.transform_export.projected_unit_and_axis_swap (α := α) projected formatter
    formatter := t'5
    let t'7 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'7
  | _ =>
    pure ()
  let t'10 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "affine"
  formatter := t'10
  let t'12 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "xoff" xoff
  formatter := t'12
  let t'14 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s11" s11
  formatter := t'14
  let t'16 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s12" s12
  formatter := t'16
  let t'18 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "yoff" yoff
  formatter := t'18
  let t'20 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s21" s21
  formatter := t'20
  let t'22 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s22" s22
  formatter := t'22
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.similarity {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.transform_export.similarity_steps (α := α) (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)) (Gen.iso19111.model.Transformation.parameters' (α := α) operation) formatter
  formatter := t'2
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.unimplemented {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Format ("Unimplemented " ++ (Gen.iso19111.model.Transformation.name (α := α) operation))

@[nospecialize] def Gen.iso19111.transform_export.between_epochs {α : Type} [Num α] (years : ((Option α) × (Option α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) (body : (Gen.iso19111.pipeline.PipelineFormatter → (Except Gen.iso19111.model.FactoryError Unit))) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  match years.1 with
  | some year =>
    let t'3 := Gen.iso19111.transform_export.add_epoch_step (α := α) year formatter
    formatter := t'3
  | _ =>
    pure ()
  let t'5 ← body formatter
  match years.2 with
  | some year =>
    let t'8 := Gen.iso19111.transform_export.add_epoch_step (α := α) year formatter
    formatter := t'8
  | _ =>
    pure ()
  return formatter

end ProjModel

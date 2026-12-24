-- Written by formal/extract from src/iso19111/transform_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.bound_ops.s02
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.transform_export.s02
import ProjModel.Gen.iso19111.transform_export.s03
import ProjModel.Gen.iso19111.transform_export.s12

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.transform_export.saves_horizontal_coordinates {α : Type} [Num α] (proj_based : (Gen.iso19111.model.ProjBased α)) : Bool := Id.run do
  let Gen.iso19111.model.CoordinateOperation.Transformation transformation := proj_based.horizontal
    | return false
  let some last := proj_based.last
    | return false
  let (some source, some target) := (Gen.iso19111.model.Transformation.source_crs (α := α) transformation, (Gen.iso19111.bound_ops.operation_target (α := α)) last)
    | return false
  let (some source'3, some target'4) := ((Gen.iso19111.transform_export.extract_geographic (α := α)) source, (Gen.iso19111.transform_export.extract_geographic (α := α)) target)
    | return false
  if ¬ ((Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) source'3 (Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) target'4 none) Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
    return false
  let code := (let method := Gen.iso19111.model.Transformation.method' (α := α) transformation; let code := if (Gen.iso19111.model.OperationMethod.code_space' (α := α) method) = "EPSG" then ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.OperationMethod.code' (α := α) method)).toOption.getD (0 : Int)) else (0 : Int); if code = (0 : Int) then ((Gen.iso19111.transform_export.epsg_method_code (α := α)) (Gen.iso19111.model.Transformation.inverse (α := α) transformation)) else code)
  let translation_is_null := #[(8605 : Int), (8606 : Int), (8607 : Int)].all (fun (id' : Int) => decide (Num.eq ((Gen.iso19111.transform_export.si_value (α := α)) transformation id') (0.0 : α)))
  let geocentric_translation := decide ((code = (1031 : Int)) ∨ (code = (9603 : Int)) ∨ (code = (1035 : Int)))
  return (geocentric_translation && (!translation_is_null)) || (decide ((code = (1032 : Int)) ∨ (code = (1132 : Int)) ∨ (code = (9607 : Int)) ∨ (code = (1133 : Int)) ∨ (code = (1140 : Int)) ∨ (code = (1038 : Int)) ∨ (code = (1149 : Int)) ∨ (code = (1033 : Int)) ∨ (code = (9606 : Int)) ∨ (code = (1037 : Int)) ∨ (code = (1034 : Int)) ∨ (code = (1056 : Int)) ∨ (code = (1057 : Int)) ∨ (code = (1053 : Int)) ∨ (code = (1054 : Int)) ∨ (code = (1055 : Int)) ∨ (code = (1065 : Int)) ∨ (code = (1066 : Int)) ∨ (code = (1067 : Int))))

def Gen.iso19111.transform_export.export_proj_based {α : Type} [Num α] (proj_based : (Gen.iso19111.model.ProjBased α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  match proj_based.kind with
  | Gen.iso19111.model.ProjBasedKind.HorizVertical =>
    let t'3 ← Gen.iso19111.transform_export.export_operation_steps (α := α) proj_based.horizontal formatter
    formatter := t'3
    let t'5 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'5
    let t'7 ← Gen.iso19111.transform_export.interpolation_axes (α := α) proj_based.interpolation formatter
    formatter := t'7
    let t'9 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'9
    let t'11 := Gen.iso19111.pipeline.PipelineFormatter.push_omit_horizontal_in_vertical (α := α) formatter
    formatter := t'11
    let t'13 ← Gen.iso19111.transform_export.export_operation_steps (α := α) proj_based.vertical formatter
    formatter := t'13
    let t'15 := Gen.iso19111.pipeline.PipelineFormatter.pop_omit_horizontal_in_vertical (α := α) formatter
    formatter := t'15
    let t'17 := Gen.iso19111.pipeline.PipelineFormatter.push_omit_z_unit_conversion (α := α) formatter
    formatter := t'17
    let t'19 ← Gen.iso19111.transform_export.interpolation_axes (α := α) proj_based.interpolation formatter
    formatter := t'19
    let t'21 := Gen.iso19111.pipeline.PipelineFormatter.pop_omit_z_unit_conversion (α := α) formatter
    formatter := t'21
    return formatter
  | Gen.iso19111.model.ProjBasedKind.HorizNullVertical =>
    let t'25 := Gen.iso19111.transform_export.export_operation_steps (α := α) proj_based.horizontal formatter
    match t'25 with
    | .ok t'24 =>
      formatter := t'24
    | .error _ => pure ()
    Except.map (fun _ => ()) t'25
    return formatter
  | Gen.iso19111.model.ProjBasedKind.HorizVerticalHoriz =>
    let save_horizontal := (Gen.iso19111.transform_export.saves_horizontal_coordinates (α := α)) proj_based
    if save_horizontal = true then
      let t'28 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "push"
      formatter := t'28
      let t'30 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_1"
      formatter := t'30
      let t'32 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_2"
      formatter := t'32
    let t'34 := Gen.iso19111.pipeline.PipelineFormatter.push_omit_z_unit_conversion (α := α) formatter
    formatter := t'34
    let t'36 ← Gen.iso19111.transform_export.export_operation_steps (α := α) proj_based.horizontal formatter
    formatter := t'36
    let t'38 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'38
    let t'40 ← Gen.iso19111.transform_export.interpolation_axes (α := α) proj_based.interpolation formatter
    formatter := t'40
    let t'42 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'42
    let t'44 := Gen.iso19111.pipeline.PipelineFormatter.pop_omit_z_unit_conversion (α := α) formatter
    formatter := t'44
    let t'46 := Gen.iso19111.pipeline.PipelineFormatter.push_omit_horizontal_in_vertical (α := α) formatter
    formatter := t'46
    let t'48 ← Gen.iso19111.transform_export.export_operation_steps (α := α) proj_based.vertical formatter
    formatter := t'48
    let t'50 := Gen.iso19111.pipeline.PipelineFormatter.pop_omit_horizontal_in_vertical (α := α) formatter
    formatter := t'50
    let t'52 := Gen.iso19111.pipeline.PipelineFormatter.push_omit_z_unit_conversion (α := α) formatter
    formatter := t'52
    let t'54 ← Gen.iso19111.transform_export.interpolation_axes (α := α) proj_based.interpolation formatter
    formatter := t'54
    match proj_based.last with
    | some last =>
      let t'57 ← Gen.iso19111.transform_export.export_operation_steps (α := α) last formatter
      formatter := t'57
    | _ =>
      pure ()
    let t'60 := Gen.iso19111.pipeline.PipelineFormatter.pop_omit_z_unit_conversion (α := α) formatter
    formatter := t'60
    if save_horizontal = true then
      let t'62 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "pop"
      formatter := t'62
      let t'64 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_1"
      formatter := t'64
      let t'66 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_2"
      formatter := t'66
    return formatter

def Gen.iso19111.transform_export.geographic3d_velocity_grid {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let method := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)
  let not_geographic := fun (_ : Unit) => Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to GeographicCRS")
  let t'1 ← (Gen.iso19111.transform_export.anchor_years (α := α)) source method "source"
  let source_year := t'1
  let t'2 ← (Gen.iso19111.transform_export.anchor_years (α := α)) target method "target"
  let target_year := t'2
  let t'3 ← Rs.okOr (source.bind (Gen.iso19111.projstring.geographic_of (α := α))) (not_geographic ())
  let source'4 := t'3
  let t'5 ← Rs.okOr (target.bind (Gen.iso19111.projstring.geographic_of (α := α))) (not_geographic ())
  let target'6 := t'5
  let interpolation := (Gen.iso19111.model.Transformation.interpolation_crs (α := α) operation).bind (Gen.iso19111.projstring.geographic_of (α := α))
  let on_target := (Option.map (fun (crs : (Gen.iso19111.model.GeographicCRS α)) => Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) crs (Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) target'6 none) Gen.iso19111.equiv.Equivalence.Equivalent) interpolation).getD false
  let on_source := (Option.map (fun (crs : (Gen.iso19111.model.GeographicCRS α)) => Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) crs (Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) source'4 none) Gen.iso19111.equiv.Equivalence.Equivalent) interpolation).getD false
  if (¬ (on_source = true)) ∧ (¬ (on_target = true)) then
    throw (Gen.iso19111.model.FactoryError.Format ("For " ++ method ++ ", interpolation CRS should be the source or target CRS"))
  let t'7 ← (Gen.iso19111.transform_export.velocity_grid_file (α := α)) operation
  let grid := Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter t'7
  let source_axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) source'4)
  let target_axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) target'6)
  let push_pop := (decide ((Int.ofNat source_axes.size) = (2 : Int))) || (decide ((Int.ofNat target_axes.size) = (2 : Int)))
  let t'9 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'9
  let t'11 ← Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) source_axes formatter
  formatter := t'11
  let t'13 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'13
  if push_pop = true then
    let t'15 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "push"
    formatter := t'15
    let t'17 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_3"
    formatter := t'17
  let t'19 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "cart"
  formatter := t'19
  let t'21 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) source'4) formatter
  formatter := t'21
  let t'23 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "deformation"
  formatter := t'23
  let t'25 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dt" (target_year - source_year)
  formatter := t'25
  let t'27 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "grids" grid
  formatter := t'27
  let t'29 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) (if on_target = true then target'6 else source'4)) formatter
  formatter := t'29
  let t'31 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'31
  let t'33 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "cart"
  formatter := t'33
  let t'35 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) target'6) formatter
  formatter := t'35
  let t'37 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'37
  if push_pop = true then
    let t'39 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "pop"
    formatter := t'39
    let t'41 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_3"
    formatter := t'41
  let t'44 := Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) target_axes formatter
  match t'44 with
  | .ok t'43 =>
    formatter := t'43
  | .error _ => pure ()
  Except.map (fun _ => ()) t'44
  return formatter

end ProjModel

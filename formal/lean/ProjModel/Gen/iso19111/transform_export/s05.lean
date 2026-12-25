-- Written by formal/extract from src/iso19111/transform_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s04
import ProjModel.Gen.iso19111.transform_export.s00
import ProjModel.Gen.iso19111.transform_export.s01
import ProjModel.Gen.iso19111.transform_export.s02
import ProjModel.Gen.iso19111.transform_export.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.transform_export.setup_source {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (push_v3 : Gen.iso19111.transform_export.PushV3) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  match (Gen.iso19111.transform_export.extract_geographic (α := α)) crs with
  | some geographic =>
    let t'2 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'2
    let t'4 ← Gen.iso19111.transform_export.geographic_export (α := α) geographic formatter
    formatter := t'4
    let t'6 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'6
    if push_v3 = Gen.iso19111.transform_export.PushV3.Yes then
      let t'8 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "push"
      formatter := t'8
      let t'10 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_3"
      formatter := t'10
    let t'12 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "cart"
    formatter := t'12
    let t'14 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) geographic) formatter
    formatter := t'14
    return formatter
  | _ =>
    pure ()
  match (Gen.iso19111.transform_export.derived_geographic (α := α)) crs with
  | some (derived, base) =>
    match (Gen.iso19111.projstring.derived_pole_step (α := α)) derived with
    | some pole =>
      let t'16 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
      formatter := t'16
      let t'18 := Gen.iso19111.pipeline.PipelineFormatter.ingest_proj_string (α := α) formatter pole
      formatter := t'18
      let t'20 ← Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) ((Gen.iso19111.transform_export.derived_axes (α := α)) derived) formatter
      formatter := t'20
      let t'22 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
      formatter := t'22
      if push_v3 = Gen.iso19111.transform_export.PushV3.Yes then
        let t'24 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "push"
        formatter := t'24
        let t'26 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_3"
        formatter := t'26
      let t'28 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "cart"
      formatter := t'28
      let t'30 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) base) formatter
      formatter := t'30
      return formatter
    | _ =>
      pure ()
  | _ =>
    pure ()
  let some geodetic := (Gen.iso19111.transform_export.geodetic_direct (α := α)) crs
    | throw ((Gen.iso19111.transform_export.not_geodetic_or_geographic (α := α)) "Helmert")
  let t'32 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'32
  let t'34 ← Gen.iso19111.transform_export.geocentric_unit (α := α) geodetic formatter
  formatter := t'34
  let t'36 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'36
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.setup_target {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (push_v3 : Gen.iso19111.transform_export.PushV3) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  match (Gen.iso19111.transform_export.extract_geographic (α := α)) crs with
  | some geographic =>
    let t'2 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "cart"
    formatter := t'2
    let t'4 := Gen.iso19111.pipeline.PipelineFormatter.invert_last_step (α := α) formatter
    formatter := t'4
    let t'6 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) geographic) formatter
    formatter := t'6
    if push_v3 = Gen.iso19111.transform_export.PushV3.Yes then
      let t'8 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "pop"
      formatter := t'8
      let t'10 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_3"
      formatter := t'10
    let t'13 := Gen.iso19111.transform_export.geographic_export (α := α) geographic formatter
    match t'13 with
    | .ok t'12 =>
      formatter := t'12
    | .error _ => pure ()
    Except.map (fun _ => ()) t'13
    return formatter
  | _ =>
    pure ()
  match (Gen.iso19111.transform_export.derived_geographic (α := α)) crs with
  | some (derived, base) =>
    match (Gen.iso19111.projstring.derived_pole_step (α := α)) derived with
    | some pole =>
      let t'15 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "cart"
      formatter := t'15
      let t'17 := Gen.iso19111.pipeline.PipelineFormatter.invert_last_step (α := α) formatter
      formatter := t'17
      let t'19 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) base) formatter
      formatter := t'19
      if push_v3 = Gen.iso19111.transform_export.PushV3.Yes then
        let t'21 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "pop"
        formatter := t'21
        let t'23 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_3"
        formatter := t'23
      let t'25 := Gen.iso19111.pipeline.PipelineFormatter.ingest_proj_string (α := α) formatter pole
      formatter := t'25
      let t'28 := Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) ((Gen.iso19111.transform_export.derived_axes (α := α)) derived) formatter
      match t'28 with
      | .ok t'27 =>
        formatter := t'27
      | .error _ => pure ()
      Except.map (fun _ => ()) t'28
      return formatter
    | _ =>
      pure ()
  | _ =>
    pure ()
  let some geodetic := (Gen.iso19111.transform_export.geodetic_direct (α := α)) crs
    | throw ((Gen.iso19111.transform_export.not_geodetic_or_geographic (α := α)) "Helmert")
  let t'31 := Gen.iso19111.transform_export.geocentric_unit (α := α) geodetic formatter
  match t'31 with
  | .ok t'30 =>
    formatter := t'30
  | .error _ => pure ()
  Except.map (fun _ => ()) t'31
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.geocentric_translation_grid_and_velocity {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let method := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)
  let t'1 ← (Gen.iso19111.transform_export.geocentric_endpoints (α := α)) source target method
  let (source'2, target'3) := t'1
  let t'4 ← Rs.okOr ((Gen.iso19111.transform_export.file_by_name (α := α)) operation "Geocentric translation file") (Gen.iso19111.model.FactoryError.Format "Missing parameter Geocentric translation file")
  let translation := t'4
  let translation'5 := Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter translation
  let t'6 ← (Gen.iso19111.transform_export.velocity_grid_file (α := α)) operation
  let velocity := Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter t'6
  let t'7 ← Rs.okOr ((Gen.iso19111.transform_export.epoch_years (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_SOURCE_EPOCH (α := α) : Int)) (Gen.iso19111.model.FactoryError.Format "Missing parameter source epoch")
  let source_year := t'7
  let t'8 ← (Gen.iso19111.transform_export.target_epoch_years (α := α)) operation
  let target_year := t'8
  let t'10 ← Gen.iso19111.transform_export.setup_source (α := α) source'2 Gen.iso19111.transform_export.PushV3.No formatter
  formatter := t'10
  let t'12 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "xyzgridshift"
  formatter := t'12
  let t'14 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "grids" translation'5
  formatter := t'14
  let t'16 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "deformation"
  formatter := t'16
  let t'18 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dt" ((Gen.iso19111.json.rounded_epoch_in_decimal_year (α := α)) (target_year - source_year))
  formatter := t'18
  let t'20 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "grids" velocity
  formatter := t'20
  let t'22 := Gen.iso19111.transform_export.geocentric_ellipsoid_steps (α := α) source'2 formatter
  formatter := t'22
  let t'25 := Gen.iso19111.transform_export.setup_target (α := α) target'3 Gen.iso19111.transform_export.PushV3.No formatter
  match t'25 with
  | .ok t'24 =>
    formatter := t'24
  | .error _ => pure ()
  Except.map (fun _ => ()) t'25
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.geocentric_velocity_grid {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let method := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)
  let t'1 ← (Gen.iso19111.transform_export.geocentric_endpoints (α := α)) source target method
  let (source'2, target'3) := t'1
  let t'4 ← (Gen.iso19111.transform_export.velocity_grid_file (α := α)) operation
  let grid := Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter t'4
  if ((Gen.iso19111.transform_export.measure_by_code (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_SOURCE_EPOCH (α := α) : Int)).isSome = true then
    throw (Gen.iso19111.model.FactoryError.Format "Unsupported parameter source epoch")
  let t'5 ← (Gen.iso19111.transform_export.target_epoch_years (α := α)) operation
  let target_year := t'5
  let t'7 ← Gen.iso19111.transform_export.setup_source (α := α) source'2 Gen.iso19111.transform_export.PushV3.No formatter
  formatter := t'7
  let t'9 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'9
  let t'11 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "deformation"
  formatter := t'11
  let t'13 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "t_epoch" target_year
  formatter := t'13
  let t'15 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "grids" grid
  formatter := t'15
  let t'17 := Gen.iso19111.transform_export.geocentric_ellipsoid_steps (α := α) source'2 formatter
  formatter := t'17
  let t'19 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'19
  let t'22 := Gen.iso19111.transform_export.setup_target (α := α) target'3 Gen.iso19111.transform_export.PushV3.No formatter
  match t'22 with
  | .ok t'21 =>
    formatter := t'21
  | .error _ => pure ()
  Except.map (fun _ => ()) t'22
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.helmert {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (kind : Gen.iso19111.transform_export.HelmertKind) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let source_geographic := source.bind (Gen.iso19111.projstring.geographic_of (α := α))
  let target_geographic := target.bind (Gen.iso19111.projstring.geographic_of (α := α))
  let source_compound := source_geographic.isNone && (match source with | some (Gen.iso19111.model.Crs.Compound _) => true | _ => false)
  let target_compound := target_geographic.isNone && (match target with | some (Gen.iso19111.model.Crs.Compound _) => true | _ => false)
  let source_axes := Option.map (fun (crs : (Gen.iso19111.model.GeographicCRS α)) => Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs)).size) source_geographic
  let target_axes := Option.map (fun (crs : (Gen.iso19111.model.GeographicCRS α)) => Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs)).size) target_geographic
  let push_pop := (((((decide (source_axes = (some (2 : Int)))) || (decide (target_axes = (some (2 : Int))))) || source_compound) || target_compound) && (!((decide (source_axes = (some (3 : Int)))) && target_compound))) && (!((decide (target_axes = (some (3 : Int)))) && source_compound))
  let push_v3 := if push_pop = true then Gen.iso19111.transform_export.PushV3.Yes else Gen.iso19111.transform_export.PushV3.No
  match source with
  | some source'1 =>
    let t'4 ← Gen.iso19111.transform_export.setup_source (α := α) source'1 push_v3 formatter
    formatter := t'4
  | _ =>
    pure ()
  let (source_year, target_year) := (Gen.iso19111.transform_export.set_step_years (α := α)) operation.source_epoch operation.target_epoch
  match source_year with
  | some year =>
    let t'8 := Gen.iso19111.transform_export.add_epoch_step (α := α) year formatter
    formatter := t'8
  | _ =>
    pure ()
  let t'11 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "helmert"
  formatter := t'11
  if kind.full_matrix = true then
    let t'13 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "exact"
    formatter := t'13
  let t'15 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "x" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8605 : Int))
  formatter := t'15
  let t'17 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "y" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8606 : Int))
  formatter := t'17
  let t'19 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "z" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8607 : Int))
  formatter := t'19
  if kind.params ≠ Gen.iso19111.transform_export.HelmertParams.Three then
    let t'21 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "rx" ((Gen.iso19111.transform_export.numeric (α := α)) operation (8608 : Int) (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α))
    formatter := t'21
    let t'23 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "ry" ((Gen.iso19111.transform_export.numeric (α := α)) operation (8609 : Int) (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α))
    formatter := t'23
    let t'25 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "rz" ((Gen.iso19111.transform_export.numeric (α := α)) operation (8610 : Int) (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α))
    formatter := t'25
    let t'27 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s" ((Gen.iso19111.transform_export.numeric (α := α)) operation (8611 : Int) (Gen.iso19111.transform_export.PARTS_PER_MILLION (α := α) : α))
    formatter := t'27
    if kind.params = Gen.iso19111.transform_export.HelmertParams.Fifteen then
      let t'29 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dx" ((Gen.iso19111.transform_export.numeric (α := α)) operation (1040 : Int) (Gen.iso19111.transform_export.METRE_PER_YEAR (α := α) : α))
      formatter := t'29
      let t'31 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dy" ((Gen.iso19111.transform_export.numeric (α := α)) operation (1041 : Int) (Gen.iso19111.transform_export.METRE_PER_YEAR (α := α) : α))
      formatter := t'31
      let t'33 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dz" ((Gen.iso19111.transform_export.numeric (α := α)) operation (1042 : Int) (Gen.iso19111.transform_export.METRE_PER_YEAR (α := α) : α))
      formatter := t'33
      let t'35 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "drx" ((Gen.iso19111.transform_export.numeric (α := α)) operation (1043 : Int) (Gen.iso19111.transform_export.ARC_SECOND_PER_YEAR (α := α) : α))
      formatter := t'35
      let t'37 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dry" ((Gen.iso19111.transform_export.numeric (α := α)) operation (1044 : Int) (Gen.iso19111.transform_export.ARC_SECOND_PER_YEAR (α := α) : α))
      formatter := t'37
      let t'39 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "drz" ((Gen.iso19111.transform_export.numeric (α := α)) operation (1045 : Int) (Gen.iso19111.transform_export.ARC_SECOND_PER_YEAR (α := α) : α))
      formatter := t'39
      let t'41 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "ds" ((Gen.iso19111.transform_export.numeric (α := α)) operation (1046 : Int) (Gen.iso19111.transform_export.PARTS_PER_MILLION_PER_YEAR (α := α) : α))
      formatter := t'41
      let t'43 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "t_epoch" ((Gen.iso19111.transform_export.numeric (α := α)) operation (1047 : Int) (Gen.iso19111.transform_export.YEAR (α := α) : α))
      formatter := t'43
    let convention := if kind.position_vector = true then "position_vector" else "coordinate_frame"
    let t'45 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "convention" convention
    formatter := t'45
  match target_year with
  | some year =>
    let t'48 := Gen.iso19111.transform_export.add_epoch_step (α := α) year formatter
    formatter := t'48
  | _ =>
    pure ()
  match target with
  | some target'50 =>
    let t'53 ← Gen.iso19111.transform_export.setup_target (α := α) target'50 push_v3 formatter
    formatter := t'53
  | _ =>
    pure ()
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.molodensky_badekas {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (kind : Gen.iso19111.transform_export.MolodenskyBadekasKind) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  match source with
  | some source'1 =>
    let t'4 ← Gen.iso19111.transform_export.setup_source (α := α) source'1 kind.push_pop_v3 formatter
    formatter := t'4
  | _ =>
    pure ()
  let t'7 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "molobadekas"
  formatter := t'7
  let t'9 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "x" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8605 : Int))
  formatter := t'9
  let t'11 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "y" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8606 : Int))
  formatter := t'11
  let t'13 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "z" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8607 : Int))
  formatter := t'13
  let t'15 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "rx" ((Gen.iso19111.transform_export.numeric (α := α)) operation (8608 : Int) (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α))
  formatter := t'15
  let t'17 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "ry" ((Gen.iso19111.transform_export.numeric (α := α)) operation (8609 : Int) (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α))
  formatter := t'17
  let t'19 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "rz" ((Gen.iso19111.transform_export.numeric (α := α)) operation (8610 : Int) (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α))
  formatter := t'19
  let t'21 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s" ((Gen.iso19111.transform_export.numeric (α := α)) operation (8611 : Int) (Gen.iso19111.transform_export.PARTS_PER_MILLION (α := α) : α))
  formatter := t'21
  let t'23 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "px" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8617 : Int))
  formatter := t'23
  let t'25 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "py" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8618 : Int))
  formatter := t'25
  let t'27 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "pz" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8667 : Int))
  formatter := t'27
  let t'29 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "convention" (if kind.position_vector = true then "position_vector" else "coordinate_frame")
  formatter := t'29
  match target with
  | some target'30 =>
    let t'33 ← Gen.iso19111.transform_export.setup_target (α := α) target'30 kind.push_pop_v3 formatter
    formatter := t'33
  | _ =>
    pure ()
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.position_vector_velocity_grid {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let method := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)
  let t'1 ← (Gen.iso19111.transform_export.geocentric_endpoints (α := α)) source target method
  let (source'2, target'3) := t'1
  let t'4 ← (Gen.iso19111.transform_export.velocity_grid_file (α := α)) operation
  let grid := Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter t'4
  let t'6 ← Gen.iso19111.transform_export.setup_source (α := α) source'2 Gen.iso19111.transform_export.PushV3.No formatter
  formatter := t'6
  let t'8 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "helmert"
  formatter := t'8
  let t'10 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "x" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8605 : Int))
  formatter := t'10
  let t'12 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "y" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8606 : Int))
  formatter := t'12
  let t'14 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "z" ((Gen.iso19111.transform_export.si_value (α := α)) operation (8607 : Int))
  formatter := t'14
  let t'16 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "rx" ((Gen.iso19111.transform_export.numeric (α := α)) operation (8608 : Int) (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α))
  formatter := t'16
  let t'18 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "ry" ((Gen.iso19111.transform_export.numeric (α := α)) operation (8609 : Int) (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α))
  formatter := t'18
  let t'20 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "rz" ((Gen.iso19111.transform_export.numeric (α := α)) operation (8610 : Int) (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α))
  formatter := t'20
  let t'22 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "s" ((Gen.iso19111.transform_export.numeric (α := α)) operation (8611 : Int) (Gen.iso19111.transform_export.PARTS_PER_MILLION (α := α) : α))
  formatter := t'22
  let t'24 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "convention" "position_vector"
  formatter := t'24
  let t'25 ← (Gen.iso19111.transform_export.target_epoch_years (α := α)) operation
  let target_year := t'25
  let t'27 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "deformation"
  formatter := t'27
  match (Gen.iso19111.transform_export.epoch_years (α := α)) operation (Gen.iso19111.transform_export.PARAMETER_SOURCE_EPOCH (α := α) : Int) with
  | some source_year =>
    let t'29 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dt" ((Gen.iso19111.json.rounded_epoch_in_decimal_year (α := α)) (target_year - source_year))
    formatter := t'29
  | none =>
    let t'31 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "t_epoch" target_year
    formatter := t'31
  let t'33 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "grids" grid
  formatter := t'33
  let t'35 := Gen.iso19111.transform_export.geocentric_ellipsoid_steps (α := α) source'2 formatter
  formatter := t'35
  let t'38 := Gen.iso19111.transform_export.setup_target (α := α) target'3 Gen.iso19111.transform_export.PushV3.No formatter
  match t'38 with
  | .ok t'37 =>
    formatter := t'37
  | .error _ => pure ()
  Except.map (fun _ => ()) t'38
  return formatter

end ProjModel

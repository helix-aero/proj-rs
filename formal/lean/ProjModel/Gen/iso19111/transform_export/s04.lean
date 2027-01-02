-- Written by formal/extract from src/iso19111/transform_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.transform_export.s01
import ProjModel.Gen.iso19111.transform_export.s02
import ProjModel.Gen.iso19111.transform_export.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.transform_export.geocentric_grid {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let t'1 ← (Gen.iso19111.transform_export.primary_grid (α := α)) operation
  let grid := Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter t'1
  let t'2 ← Rs.okOr (source.bind (Gen.iso19111.projstring.geographic_of (α := α))) ((Gen.iso19111.transform_export.geographic_required (α := α)) "xyzgridshift")
  let source'3 := t'2
  let t'4 ← Rs.okOr (target.bind (Gen.iso19111.projstring.geographic_of (α := α))) ((Gen.iso19111.transform_export.geographic_required (α := α)) "xyzgridshift")
  let target'5 := t'4
  let interpolation := (Gen.iso19111.model.Transformation.interpolation_crs (α := α) operation).bind (Gen.iso19111.projstring.geographic_of (α := α))
  let on_target := (Option.map (fun (crs : (Gen.iso19111.model.GeographicCRS α)) => Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) crs target'5 Gen.iso19111.equiv.Equivalence.ExceptAxisOrder) interpolation).getD false
  let on_source := (Option.map (fun (crs : (Gen.iso19111.model.GeographicCRS α)) => Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) crs source'3 Gen.iso19111.equiv.Equivalence.ExceptAxisOrder) interpolation).getD false
  if (¬ (on_source = true)) ∧ (¬ (on_target = true)) then
    throw (Gen.iso19111.model.FactoryError.Format "interpolation CRS should be the source or target CRS")
  let t'7 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'7
  let t'9 ← Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) source'3)) formatter
  formatter := t'9
  let t'11 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'11
  let t'13 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "push"
  formatter := t'13
  let t'15 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_3"
  formatter := t'15
  let t'17 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "cart"
  formatter := t'17
  let t'19 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) source'3) formatter
  formatter := t'19
  let t'21 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "xyzgridshift"
  formatter := t'21
  let t'23 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "grids" grid
  formatter := t'23
  let t'25 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "grid_ref" (if on_target = true then "output_crs" else "input_crs")
  formatter := t'25
  let t'27 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) (if on_target = true then target'5 else source'3)) formatter
  formatter := t'27
  let t'29 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'29
  let t'31 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "cart"
  formatter := t'31
  let t'33 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) target'5) formatter
  formatter := t'33
  let t'35 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'35
  let t'37 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "pop"
  formatter := t'37
  let t'39 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_3"
  formatter := t'39
  let t'42 := Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) target'5)) formatter
  match t'42 with
  | .ok t'41 =>
    formatter := t'41
  | .error _ => pure ()
  Except.map (fun _ => ()) t'42
  return formatter

end ProjModel

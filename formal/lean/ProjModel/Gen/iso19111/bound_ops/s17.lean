-- Written by formal/extract from src/iso19111/bound_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound_ops.s13
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.compound.s16
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.bound_ops.skip_horizontal_transformation {α : Type} [Num α] (firsts : (Array (Gen.iso19111.model.CoordinateOperation α))) (hub : (Gen.iso19111.model.Crs α)) (hub_geog : (Gen.iso19111.model.GeographicCRS α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  if firsts.isEmpty = true then
    return firsts
  let (hub_axes, target_axes) := (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) hub_geog), Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog_dst))
  let (some src_axis, some dst_axis) := (Rs.getO hub_axes (2 : Int), Rs.getO target_axes (2 : Int))
    | return firsts
  if (((Int.ofNat hub_axes.size) ≠ (3 : Int)) ∨ ((Int.ofNat target_axes.size) ≠ (3 : Int))) ∨ (((Gen.iso19111.model.Axis.direction' (α := α) src_axis) = (Gen.iso19111.model.Axis.direction' (α := α) dst_axis)) ∧ (Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) src_axis)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) dst_axis)))) then
    return firsts
  let conv_src := Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) src_axis)
  let conv_dst := Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) dst_axis)
  if Num.eq conv_dst (0.0 : α) then
    throw (Gen.iso19111.model.FactoryError.Invalid "Conversion factor of target unit is 0")
  let up := fun (axis : (Gen.iso19111.model.Axis α)) => Rs.eqIgnoreCase (Gen.iso19111.model.Axis.direction' (α := α) axis) "up"
  let down := fun (axis : (Gen.iso19111.model.Axis α)) => Rs.eqIgnoreCase (Gen.iso19111.model.Axis.direction' (α := α) axis) "down"
  let reversal := ((up src_axis) && (down dst_axis)) || ((down src_axis) && (up dst_axis))
  let factor := conv_src / conv_dst
  let hub_3d := Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.compound.promote_with_axis (α := α)) hub_geog (some dst_axis))
  let t'1 ← (Gen.iso19111.model.Conversion.create_change_vertical_unit (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) "Change of vertical unit") (if reversal = true then (-factor) else factor)
  let conversion := Gen.iso19111.model.Conversion.with_endpoints (α := α) t'1 hub hub_3d
  return firsts.filterMap (fun (first : (Gen.iso19111.model.CoordinateOperation α)) => (Gen.iso19111.bound_ops.concatenate (α := α)) #[first, Gen.iso19111.model.CoordinateOperation.Conversion conversion] context)

end ProjModel

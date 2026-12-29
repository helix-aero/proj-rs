-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound.s00
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.compound.s01
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04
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

@[nospecialize] def Gen.iso19111.compound.vertical_to_vertical {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let (Gen.iso19111.model.Crs.Vertical src, Gen.iso19111.model.Crs.Vertical dst) := (source, target)
    | return (← none)
  let t'1 ← (Gen.iso19111.compound.ballpark_scale (α := α)) (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) src)) (some (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) dst)))
  let scale := t'1
  let domain := (let t'2 := ((Gen.iso19111.factory.crs_extent (α := α)) source, (Gen.iso19111.factory.crs_extent (α := α)) target); match t'2 with | (some left, some right) => (if ((Gen.iso19111.model.ObjectDomain.is_equivalent_to (α := α) left right) = true) then left else (match t'2 with | _ => Gen.iso19111.factory.world_extent (α := α))) | _ => (match t'2 with | _ => Gen.iso19111.factory.world_extent (α := α)))
  if ¬ ((Gen.iso19111.model.VerticalCRS.same_datum (α := α) src dst db) = true) then
    return (← Option.map Gen.iso19111.model.CoordinateOperation.Transformation ((Gen.iso19111.model.Transformation.create_from_code (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) ("Transformation from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target) ++ " (ballpark vertical transformation)")) source target (1069 : Int) #[(Gen.iso19111.model.ParameterValue.scale (α := α)) scale] domain).toOption)
  let (src_axis, dst_axis) := (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) src), Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) dst))
  let reversal := ((decide ((Gen.iso19111.model.Axis.direction' (α := α) src_axis) = "up")) && (decide ((Gen.iso19111.model.Axis.direction' (α := α) dst_axis) = "down"))) || ((decide ((Gen.iso19111.model.Axis.direction' (α := α) src_axis) = "down")) && (decide ((Gen.iso19111.model.Axis.direction' (α := α) dst_axis) = "up")))
  let unit_changes := decide (¬ Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) src_axis)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) dst_axis)))
  let props := Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) ("Conversion from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target))
  let conversion := if (unit_changes = true) ∨ (¬ (reversal = true)) then ((Gen.iso19111.model.Conversion.create_change_vertical_unit (α := α)) props scale) else ((Gen.iso19111.model.Conversion.create_height_depth_reversal (α := α)) props)
  let t'3 ← conversion.toOption
  let mut conversion'4 := Gen.iso19111.model.Conversion.with_endpoints (α := α) t'3 source target
  conversion'4 := ({ conversion'4 with identified := ({ conversion'4.identified with domains := #[domain] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α))
  some (Gen.iso19111.model.CoordinateOperation.Conversion conversion'4)

end ProjModel

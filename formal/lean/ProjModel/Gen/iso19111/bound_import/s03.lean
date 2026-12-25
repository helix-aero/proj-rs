-- Written by formal/extract from src/iso19111/bound_import.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound_import.s00
import ProjModel.Gen.iso19111.bound_import.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.projstring.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.bound_import.greenwich_based {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let meridian := (Gen.iso19111.projstring.meridian_of (α := α)) geographic
  if ((Option.map (fun (meridian'1 : (Gen.iso19111.model.PrimeMeridian α)) => decide (Num.eq (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) meridian'1)) (0.0 : α))) meridian).getD true) = true then
    return geographic
  return (Gen.iso19111.bound_import.greenwich_copy (α := α)) geographic ((Gen.iso19111.model.GeographicCRS.name (α := α) geographic) ++ " (with Greenwich prime meridian)") Gen.iso19111.bound_import.EllipsoidalCsKind.LatitudeLongitude

@[nospecialize] def Gen.iso19111.bound_import.transformation_source_of {α : Type} [Num α] (base : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) := Id.run do
  match (Gen.iso19111.bound_import.geographic_of (α := α)) base with
  | some geographic =>
    let mut copy := (Gen.iso19111.bound_import.greenwich_based (α := α)) geographic
    if (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (3 : Int) then
      copy := ({ copy with coordinate_system := Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic } : (Gen.iso19111.model.GeographicCRS α))
    return Gen.iso19111.model.Crs.Geographic copy
  | none =>
    return base

@[nospecialize] def Gen.iso19111.bound_import.geoid_hub {α : Type} [Num α] (horizontal : (Gen.iso19111.model.Crs α)) (geoid_crs : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeographicCRS α)) := do
  match geoid_crs with
  | "" | "WGS84" =>
    return Gen.iso19111.model.GeographicCRS.epsg_4979 (α := α)
  | "horizontal_crs" =>
    let some geographic := (Gen.iso19111.bound_import.geographic_of (α := α)) horizontal
      | return Gen.iso19111.model.GeographicCRS.epsg_4979 (α := α)
    let greenwich := (Option.map (fun (meridian : (Gen.iso19111.model.PrimeMeridian α)) => decide (Num.eq (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) meridian)) (0.0 : α))) ((Gen.iso19111.projstring.meridian_of (α := α)) geographic)).getD true
    let degrees := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.UnitOfMeasure.same_name (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)) 0)).getD false
    if (greenwich = true) ∧ (degrees = true) then
      return Gen.iso19111.model.GeographicCRS.promote_to_3d (α := α) geographic
    else
      return (Gen.iso19111.bound_import.greenwich_copy (α := α)) geographic "unknown" Gen.iso19111.bound_import.EllipsoidalCsKind.LongitudeLatitudeHeight
  | _ =>
    throw (Gen.iso19111.model.FactoryError.Invalid "Unsupported value for geoid_crs: should be 'WGS84' or 'horizontal_crs'")

end ProjModel

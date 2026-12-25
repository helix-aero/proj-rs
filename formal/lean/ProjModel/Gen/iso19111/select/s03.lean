-- Written by formal/extract from src/iso19111/select.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.select.reproject_box {α : Type} [Num α] (operation : (Option (Gen.engine.Operation α))) (west : α) (south : α) (east : α) (north : α) : (Option (Gen.iso19111.alternatives.Bounds α)) := Id.run do
  if (((Num.eq west (-180.0 : α)) ∧ (Num.eq east (180.0 : α))) ∧ (Num.eq south (-90.0 : α))) ∧ (Num.eq north (90.0 : α)) then
    return some ({ min_x := -(1.7976931348623157e308 : α), min_y := -(1.7976931348623157e308 : α), max_x := (1.7976931348623157e308 : α), max_y := (1.7976931348623157e308 : α) } : (Gen.iso19111.alternatives.Bounds α))
  let some operation'1 := operation
    | return some ({ min_x := west, min_y := south, max_x := east, max_y := north } : (Gen.iso19111.alternatives.Bounds α))
  let STEPS : Int := (20 : Int)
  let step_lon := (east - west) / (Num.ofInt STEPS : α)
  let step_lat := (north - south) / (Num.ofInt STEPS : α)
  let mut samples : (Array (α × α)) := #[]
  for j in Rs.rangeI (0 : Int) (STEPS + 1) do
    let lon := west + ((Num.ofInt j : α) * step_lon)
    let lat := south + ((Num.ofInt j : α) * step_lat)
    samples := samples.push (lon, south)
    samples := samples.push (lon, north)
    samples := samples.push (west, lat)
    samples := samples.push (east, lat)
  let mut bounds : (Option (Gen.iso19111.alternatives.Bounds α)) := none
  for (lon, lat) in samples do
    let .ok point := Gen.engine.Operation.forward (α := α) operation'1 ((Gen.engine.Coord.xy (α := α)) lon lat)
      | continue
    let current := bounds.getD ({ min_x := point.x, min_y := point.y, max_x := point.x, max_y := point.y } : (Gen.iso19111.alternatives.Bounds α))
    bounds := some ({ min_x := Num.min current.min_x point.x, min_y := Num.min current.min_y point.y, max_x := Num.max current.max_x point.x, max_y := Num.max current.max_y point.y } : (Gen.iso19111.alternatives.Bounds α))
  return bounds

@[nospecialize] def Gen.iso19111.select.degree_order {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Bool × Bool) := Id.run do
  let some geographic := (Gen.iso19111.factory.geographic_of (α := α)) crs
    | return (false, false)
  let axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)
  let is_degree_east := fun (axis : (Option (Gen.iso19111.model.Axis α))) => (Option.map (fun (axis'1 : (Gen.iso19111.model.Axis α)) => (decide ((Gen.iso19111.model.Axis.direction' (α := α) axis'1) = "east")) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis'1)) - ((Num.pi : α) / (180.0 : α)))) < (1.0e-14 : α)))) axis).getD false
  return (is_degree_east (Rs.getO axes 0), is_degree_east (Rs.getO axes (1 : Int)))

@[nospecialize] def Gen.iso19111.select.is_engineering {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  match crs with | Gen.iso19111.model.Crs.Engineering _ => true | Gen.iso19111.model.Crs.Derived derived => decide ((Gen.iso19111.niche.DerivedCRS.kind (α := α) derived) = Gen.iso19111.niche.DerivedKind.Engineering) | _ => false

end ProjModel

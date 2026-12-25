-- Written by formal/extract from src/iso19111/suggest.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.suggest.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.suggest.area_of_use {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (String × (α × α × α × α)) := Id.run do
  for domain in Gen.iso19111.model.CoordinateOperation.domains (α := α) operation do
    let (some west, some south, some east, some north) := (Gen.iso19111.model.ObjectDomain.west_bound_longitude (α := α) domain, Gen.iso19111.model.ObjectDomain.south_bound_latitude (α := α) domain, Gen.iso19111.model.ObjectDomain.east_bound_longitude (α := α) domain, Gen.iso19111.model.ObjectDomain.north_bound_latitude (α := α) domain)
      | continue
    return ((Gen.iso19111.model.ObjectDomain.area' (α := α) domain).getD "", (west, south, east, north))
  return ("", ((-180.0 : α), (-90.0 : α), (180.0 : α), (90.0 : α)))

@[nospecialize] def Gen.iso19111.suggest.axis_order {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.suggest.AxisOrder) :=
  (let axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic); match Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.Axis.direction' (α := α) axis) (Rs.getO axes 0) with | some "north" | some "south" => .ok Gen.iso19111.suggest.AxisOrder.LatitudeFirst | some "east" | some "west" => .ok Gen.iso19111.suggest.AxisOrder.LongitudeFirst | _ => .error (Gen.iso19111.model.FactoryError.Unsupported "source CRS has no geographic axis order"))

end ProjModel

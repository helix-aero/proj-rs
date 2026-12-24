-- Written by formal/extract from src/iso19111/suggest.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.suggest.AxisOrder where
  | LatitudeFirst
  | LongitudeFirst
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.suggest.AxisOrder.toIdx : Gen.iso19111.suggest.AxisOrder → Int
  | .LatitudeFirst => 0
  | .LongitudeFirst => 1

structure Gen.iso19111.suggest.Prepared (α : Type) where
  index : Int
  bounds : (Gen.iso19111.alternatives.Bounds α)
  pseudo_area : α
  accuracy : α
  offshore : Bool
  unknown_area : Bool
  priority : Bool
deriving Inhabited

inductive Gen.iso19111.suggest.SourceKind (α : Type) where
  | Geographic (f0 : Gen.iso19111.suggest.AxisOrder)
  | Projected (f0 : (Gen.engine.Operation α))
  | Geocentric (f0 : (Gen.engine.Operation α))
deriving Inhabited

def Gen.iso19111.suggest.area_of_use {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (String × (α × α × α × α)) := Id.run do
  for domain in Gen.iso19111.model.CoordinateOperation.domains (α := α) operation do
    let (.some west, .some south, .some east, .some north) := (Gen.iso19111.model.ObjectDomain.west_bound_longitude (α := α) domain, Gen.iso19111.model.ObjectDomain.south_bound_latitude (α := α) domain, Gen.iso19111.model.ObjectDomain.east_bound_longitude (α := α) domain, Gen.iso19111.model.ObjectDomain.north_bound_latitude (α := α) domain)
      | continue
    return ((Gen.iso19111.model.ObjectDomain.area' (α := α) domain).getD "", (west, south, east, north))
  return ("", ((-180.0 : α), (-90.0 : α), (180.0 : α), (90.0 : α)))

def Gen.iso19111.suggest.axis_order {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.suggest.AxisOrder) :=
  (let axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic); match Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.Axis.direction' (α := α) axis) (Rs.getO axes 0) with | .some "north" | .some "south" => .ok Gen.iso19111.suggest.AxisOrder.LatitudeFirst | .some "east" | .some "west" => .ok Gen.iso19111.suggest.AxisOrder.LongitudeFirst | _ => .error (Gen.iso19111.model.FactoryError.Unsupported "source CRS has no geographic axis order"))

def Gen.iso19111.suggest.inside {α : Type} [Num α] (bounds : (Gen.iso19111.alternatives.Bounds α)) (x : α) (y : α) : Bool :=
  (((decide (x ≥ bounds.min_x)) && (decide (x ≤ bounds.max_x))) && (decide (y ≥ bounds.min_y))) && (decide (y ≤ bounds.max_y))

def Gen.iso19111.suggest.normalize_longitude {α : Type} [Num α] (x : α) : α := Id.run do
  let mut x := x
  if x > (180.0 : α) then
    x := x - (360.0 : α)
    if x > (180.0 : α) then
      x := (Num.rem (x + (180.0 : α)) (360.0 : α)) - (180.0 : α)
  else
    if x < (-180.0 : α) then
      x := x + (360.0 : α)
      if x < (-180.0 : α) then
        x := (Rs.remEuclid (x + (180.0 : α)) (360.0 : α)) - (180.0 : α)
  return x

def Gen.iso19111.suggest.covers {α : Type} [Num α] (candidate : (Gen.iso19111.suggest.Prepared α)) (point : (Option (α × α))) (kind : (Gen.iso19111.suggest.SourceKind α)) : Bool := Id.run do
  let bounds := candidate.bounds
  match kind with
  | Gen.iso19111.suggest.SourceKind.Projected _ =>
    return (Option.map (fun ((x, y) : (α × α)) => (Gen.iso19111.suggest.inside (α := α)) bounds x y) point).getD false
  | Gen.iso19111.suggest.SourceKind.Geocentric _ =>
    let world := (((decide (Num.eq bounds.min_x (-180.0 : α))) && (decide (Num.eq bounds.min_y (-90.0 : α)))) && (decide (Num.eq bounds.max_x (180.0 : α)))) && (decide (Num.eq bounds.max_y (90.0 : α)))
    return world || ((Option.map (fun ((x, y) : (α × α)) => (Gen.iso19111.suggest.inside (α := α)) bounds x y) point).getD false)
  | Gen.iso19111.suggest.SourceKind.Geographic order =>
    let .some (x, y) := point
      | return false
    let (lat, lon) := match order with | Gen.iso19111.suggest.AxisOrder.LatitudeFirst => (x, y) | Gen.iso19111.suggest.AxisOrder.LongitudeFirst => (y, x)
    if ¬ ((lat ≥ bounds.min_y) ∧ (lat ≤ bounds.max_y)) then
      return false
    let inside_lon := fun (value : α) => (decide (value ≥ bounds.min_x)) && (decide (value ≤ bounds.max_x))
    return (inside_lon lon) || (inside_lon ((Gen.iso19111.suggest.normalize_longitude (α := α)) lon))

def Gen.iso19111.suggest.priority_operation {α : Type} [Num α] (name : String) : Bool :=
  (((((Rs.contains name (Rs.pStr "NAD83 to NAD83(HARN) (47)")) || (Rs.contains name (Rs.pStr "NAD83 to NAD83(HARN) (48)"))) || (Rs.contains name (Rs.pStr "NAD83 to NAD83(HARN) (49)"))) || (Rs.contains name (Rs.pStr "NAD83 to NAD83(HARN) (50)"))) || (Rs.contains name (Rs.pStr "GDA94 to WGS 84 (1)"))) || (Rs.contains name (Rs.pStr "GDA2020 to WGS 84 (2)"))

end ProjModel

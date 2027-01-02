-- Written by formal/extract from src/iso19111/bound_import.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound_import.s00
import ProjModel.Gen.iso19111.bound_import.s01
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.projstring.s00
import ProjModel.Gen.iso19111.projstring.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.bound_import.extract_geodetic.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.GeodeticCRS α))) (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeodeticCRS α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic geographic => some (Gen.iso19111.model.GeodeticCRS.Geographic geographic) | Gen.iso19111.model.Crs.Geodetic geodetic => some geodetic | Gen.iso19111.model.Crs.Projected projected => some (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected) | Gen.iso19111.model.Crs.Bound bound => (rec') (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) | Gen.iso19111.model.Crs.Compound compound => (Gen.iso19111.model.CompoundCRS.components' (α := α) compound).findSome? (rec') | _ => none

@[nospecialize] def Gen.iso19111.bound_import.extract_geodetic.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.GeodeticCRS α)) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.bound_import.extract_geodetic.once (α := α) (Gen.iso19111.bound_import.extract_geodetic.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.bound_import.extract_geodetic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeodeticCRS α)) :=
  Gen.iso19111.bound_import.extract_geodetic.once (α := α) (Gen.iso19111.bound_import.extract_geodetic.deep (α := α) Rs.loopFuel) crs

@[nospecialize] def Gen.iso19111.bound_import.geographic_of {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeographicCRS α)) := do
  let t'1 ← (Gen.iso19111.bound_import.extract_geodetic (α := α)) crs
  match t'1 with
  | Gen.iso19111.model.GeodeticCRS.Geographic geographic =>
    some geographic
  | _ =>
    none

@[nospecialize] def Gen.iso19111.bound_import.greenwich_copy {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) (name : String) (kind : Gen.iso19111.bound_import.EllipsoidalCsKind) : (Gen.iso19111.model.GeographicCRS α) :=
  (let datum := Gen.iso19111.model.GeographicCRS.datum' (α := α) geographic; let datum_name := (Option.map (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α)) datum).getD "unknown"; let ellipsoid := (Gen.iso19111.model.GeographicCRS.ellipsoid (α := α) geographic).getD (Gen.iso19111.model.Ellipsoid.wgs84 (α := α)); let frame := (Gen.iso19111.model.GeodeticReferenceFrame.create (α := α)) (datum_name ++ " (with Greenwich prime meridian)") ellipsoid (Gen.iso19111.model.PrimeMeridian.greenwich (α := α)); let axes := match kind with | Gen.iso19111.bound_import.EllipsoidalCsKind.LatitudeLongitude => Gen.iso19111.model.EllipsoidalCS.axes' (α := α) ((Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))) | Gen.iso19111.bound_import.EllipsoidalCsKind.LongitudeLatitudeHeight => #[(Gen.iso19111.bound_import.axis_or_default (α := α)) ((Gen.iso19111.projstring.geographic_axis (α := α)) 'e' (Gen.iso19111.model.UnitOfMeasure.degree (α := α))), (Gen.iso19111.bound_import.axis_or_default (α := α)) ((Gen.iso19111.projstring.geographic_axis (α := α)) 'n' (Gen.iso19111.model.UnitOfMeasure.degree (α := α))), (Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" "up" (Gen.iso19111.model.UnitOfMeasure.metre (α := α))]; ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, datum := some frame, ensemble := none, coordinate_system := ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.EllipsoidalCS α)), implicit_cs := false } : (Gen.iso19111.model.GeographicCRS α)))

@[nospecialize] def Gen.iso19111.bound_import.epsg_method {α : Type} [Num α] (name : String) (code : String) : (Gen.iso19111.model.OperationMethod α) :=
  ({ name := name, code_space := "EPSG", code := code, parameters := #[] } : (Gen.iso19111.model.OperationMethod α))

@[nospecialize] def Gen.iso19111.bound_import.plain_transformation {α : Type} [Num α] : (Gen.iso19111.model.Transformation α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), method := (Gen.iso19111.model.OperationMethod.create (α := α)) "" #[], parameters := #[], source := none, target := none, interpolation := none, accuracy := none, accuracy_text := none, version := none, point_motion := false, forward := none, ballpark := false, source_epoch := none, target_epoch := none, inverted := false } : (Gen.iso19111.model.Transformation α))

@[nospecialize] def Gen.iso19111.bound_import.gravity_related_height {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.VerticalCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := (Gen.iso19111.model.Axis.new (α := α)) "Gravity-related height" "H" "up" unit } : (Gen.iso19111.model.VerticalCS α))

@[nospecialize] def Gen.iso19111.bound_import.unknown_vertical {α : Type} [Num α] (datum_name : String) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.VerticalCRS α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) "unknown", datum := some ((Gen.iso19111.model.VerticalReferenceFrame.named (α := α)) datum_name), ensemble := none, coordinate_system := (Gen.iso19111.bound_import.gravity_related_height (α := α)) unit, geoid_models := #[] } : (Gen.iso19111.model.VerticalCRS α))

@[nospecialize] def Gen.iso19111.bound_import.geodetic_as_crs {α : Type} [Num α] (geodetic : (Gen.iso19111.model.GeodeticCRS α)) : (Gen.iso19111.model.Crs α) :=
  match geodetic with | Gen.iso19111.model.GeodeticCRS.Geographic geographic => Gen.iso19111.model.Crs.Geographic geographic | other => Gen.iso19111.model.Crs.Geodetic other

@[nospecialize] def Gen.iso19111.bound_import.vertical_from_units {α : Type} [Num α] (tokens : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  if (¬ (((Gen.iso19111.projstring.token (α := α)) tokens "proj").isEmpty = true)) ∨ (¬ (((Gen.iso19111.bound_import.has_vertical_unit (α := α)) tokens) = true)) then
    return none
  let t'1 ← (Gen.iso19111.bound_import.build_unit (α := α)) tokens "vunits" "vto_meter"
  let unit := t'1
  return some (Gen.iso19111.model.Crs.Vertical ((Gen.iso19111.bound_import.unknown_vertical (α := α)) "unknown" unit))

end ProjModel

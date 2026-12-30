-- Written by formal/extract from src/iso19111/wkt_import.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.coordinate_metadata.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.wkt_import.WktObject (α : Type) where
  | Ellipsoid (f0 : (Gen.iso19111.model.Ellipsoid α))
  | GeodeticDatum (f0 : (Gen.iso19111.model.GeodeticReferenceFrame α))
  | VerticalDatum (f0 : (Gen.iso19111.model.VerticalReferenceFrame α))
  | EngineeringDatum (f0 : (Gen.iso19111.model.EngineeringDatum α))
  | Ensemble (f0 : (Gen.iso19111.model.DatumEnsemble α))
  | Identifier (f0 : Gen.iso19111.model.Identifier)
  | Crs (f0 : (Gen.iso19111.model.Crs α))
  | CoordinateMetadata (f0 : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α))
  | Conversion (f0 : (Gen.iso19111.model.Conversion α))
  | Transformation (f0 : (Gen.iso19111.model.Transformation α))
  | Concatenated (f0 : (Gen.iso19111.model.ConcatenatedOperation α))
  | TemporalDatum (f0 : (Gen.iso19111.niche.TemporalDatum α))
  | ParametricDatum (f0 : (Gen.iso19111.niche.ParametricDatum α))
  | Unknown
deriving Inhabited

@[nospecialize] def Gen.iso19111.wkt_import.WktObject.crs {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktObject α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match self with | Gen.iso19111.wkt_import.WktObject.Crs crs => some crs | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.is_bare_axis_order_reversal {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Conversion conversion => ((Gen.iso19111.model.Conversion.source_crs (α := α) conversion).isNone && (Gen.iso19111.model.Conversion.target_crs (α := α) conversion).isNone) && (match Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion) with | "9843" | "9844" => true | _ => false) | _ => false

@[nospecialize] def Gen.iso19111.wkt_import.polar_pole_cs {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (cs : (Gen.iso19111.model.CartesianCS α)) : (Option (Gen.iso19111.model.CartesianCS α)) := do
  let mut t'1 : (String × Bool) := default
  match Gen.iso19111.model.OperationMethod.epsg_text (α := α) conversion.method with
  | "9810" | "9820" =>
    t'1 := ("8801", true)
  | "9829" =>
    t'1 := ("8832", false)
  | _ =>
    return (← none)
  let (lat_code, pole_only) := t'1
  let t'5 ← conversion.parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => decide (parameter.code = lat_code))
  let parameter := t'5
  let Gen.iso19111.model.ParameterValue.Measure measure := parameter.value
    | return (← none)
  let degrees := (measure.value * measure.unit.factor) / (Gen.iso19111.model.UnitOfMeasure.degree (α := α)).factor
  if (pole_only = true) ∧ ((Num.abs ((Num.abs degrees) - (90.0 : α))) ≥ (1.0e-10 : α)) then
    return (← none)
  let mut t'6 : String := default
  if degrees > (0.0 : α) then
    t'6 := "south"
  else
    if degrees < (0.0 : α) then
      t'6 := "north"
    else
      return (← none)
  let direction := t'6
  let t'7 ← Rs.getO cs.axes 0
  let unit := t'7.unit
  some ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Easting" "E" direction unit, (Gen.iso19111.model.Axis.new (α := α)) "Northing" "N" direction unit] } : (Gen.iso19111.model.CartesianCS α))

@[nospecialize] def Gen.iso19111.wkt_import.WktObject.bound {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktObject α)) : (Option (Gen.iso19111.model.BoundCRS α)) :=
  match self with | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Bound crs) => some crs | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.WktObject.compound {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktObject α)) : (Option (Gen.iso19111.model.CompoundCRS α)) :=
  match self with | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Compound crs) => some crs | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.WktObject.conversion {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktObject α)) : (Option (Gen.iso19111.model.Conversion α)) :=
  match self with | Gen.iso19111.wkt_import.WktObject.Conversion conversion => some conversion | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.WktObject.ellipsoid {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktObject α)) : (Option (Gen.iso19111.model.Ellipsoid α)) :=
  match self with | Gen.iso19111.wkt_import.WktObject.Ellipsoid ellipsoid => some ellipsoid | Gen.iso19111.wkt_import.WktObject.GeodeticDatum datum => some (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) datum) | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geographic crs) => Gen.iso19111.model.GeographicCRS.ellipsoid (α := α) crs | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geodetic crs) => Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) crs | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.WktObject.engineering {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktObject α)) : (Option (Gen.iso19111.model.EngineeringCRS α)) :=
  match self with | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Engineering crs) => some crs | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.WktObject.ensemble {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktObject α)) : (Option (Gen.iso19111.model.DatumEnsemble α)) :=
  match self with | Gen.iso19111.wkt_import.WktObject.Ensemble ensemble => some ensemble | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geographic crs) => Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) crs | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geodetic crs) => Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) crs | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Vertical crs) => Gen.iso19111.model.VerticalCRS.datum_ensemble (α := α) crs | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.WktObject.geodetic_crs {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktObject α)) : (Option (Gen.iso19111.model.GeodeticCRS α)) :=
  match self with | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geodetic crs) => some crs | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.WktObject.geodetic_datum {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktObject α)) : (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) :=
  match self with | Gen.iso19111.wkt_import.WktObject.GeodeticDatum datum => some datum | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geographic crs) => Gen.iso19111.model.GeographicCRS.datum' (α := α) crs | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geodetic crs) => Gen.iso19111.model.GeodeticCRS.datum (α := α) crs | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Projected crs) => Gen.iso19111.model.GeodeticCRS.datum (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) crs) | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.WktObject.geographic {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktObject α)) : (Option (Gen.iso19111.model.GeographicCRS α)) :=
  match self with | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geographic crs) => some crs | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs)) => some crs | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.WktObject.projected {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktObject α)) : (Option (Gen.iso19111.model.ProjectedCRS α)) :=
  match self with | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Projected crs) => some crs | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.WktObject.transformation {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktObject α)) : (Option (Gen.iso19111.model.Transformation α)) :=
  match self with | Gen.iso19111.wkt_import.WktObject.Transformation operation => some operation | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.WktObject.vertical {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktObject α)) : (Option (Gen.iso19111.model.VerticalCRS α)) :=
  match self with | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Vertical crs) => some crs | _ => none

@[nospecialize] def Gen.iso19111.wkt_import.WktObject.vertical_datum {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktObject α)) : (Option (Gen.iso19111.model.VerticalReferenceFrame α)) :=
  match self with | Gen.iso19111.wkt_import.WktObject.VerticalDatum datum => some datum | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Vertical crs) => Gen.iso19111.model.VerticalCRS.datum' (α := α) crs | _ => none

end ProjModel

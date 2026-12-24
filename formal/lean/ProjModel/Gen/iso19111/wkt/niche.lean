-- Written by formal/extract from src/iso19111/wkt/niche.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.wkt.niche.derived_wkt_refusal {α : Type} [Num α] (kind : Gen.iso19111.niche.DerivedKind) : String :=
  (match kind with | Gen.iso19111.niche.DerivedKind.Geographic => "DerivedGeographicCRS can only be exported to WKT2" | Gen.iso19111.niche.DerivedKind.Geodetic => "DerivedGeodeticCRS can only be exported to WKT2" | Gen.iso19111.niche.DerivedKind.Vertical => "DerivedVerticalCRS can only be exported to WKT2" | Gen.iso19111.niche.DerivedKind.Engineering => "DerivedEngineeringCRS can only be exported to WKT2:2019" | Gen.iso19111.niche.DerivedKind.Parametric => "DerivedParametricCRS can only be exported to WKT2" | Gen.iso19111.niche.DerivedKind.Temporal => "DerivedTemporalCRS can only be exported to WKT2")

def Gen.iso19111.wkt.niche.geodetic_parts {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option ((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α)) × Bool)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic base => some (base.datum, base.ensemble, true) | Gen.iso19111.model.Crs.Geodetic base => some (Gen.iso19111.model.GeodeticCRS.datum (α := α) base, Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) base, match base with | Gen.iso19111.model.GeodeticCRS.Geographic _ => true | _ => false) | _ => none

def Gen.iso19111.wkt.niche.is_iso_8601 {α : Type} [Num α] (text : String) : Bool :=
  (Option.map (fun (ch : Char) => Rs.isDigit (Rs.cp ch)) (Rs.getO (Rs.chars text) 0)).getD false

def Gen.iso19111.wkt.niche.simple_vertical_derivation {α : Type} [Num α] (crs : (Gen.iso19111.niche.DerivedCRS α)) : Bool := Id.run do
  let mut current := crs
  for _ in [0:Rs.loopFuel] do
    let code := current.conversion.method.code
    if ¬ ((match code with | "1069" | "1104" | "1068" => true | _ => false) = true) then
      return false
    let t'1 := Gen.iso19111.niche.DerivedCRS.base_crs (α := α) current
    match t'1 with
    | Gen.iso19111.model.Crs.Derived next =>
      if ((Gen.iso19111.niche.DerivedCRS.kind (α := α) next) = Gen.iso19111.niche.DerivedKind.Vertical) then
        current := next
      else
        match t'1 with
        | _ =>
          return true
    | _ =>
      match t'1 with
      | _ =>
        return true
  return default

def Gen.iso19111.wkt.niche.vertical_view {α : Type} [Num α] (crs : (Gen.iso19111.niche.DerivedCRS α)) : (Gen.iso19111.model.VerticalCRS α) := Id.run do
  let mut innermost := Gen.iso19111.niche.DerivedCRS.base_crs (α := α) crs
  for _ in [0:Rs.loopFuel] do
    let Gen.iso19111.model.Crs.Derived next := innermost
      | break
    innermost := Gen.iso19111.niche.DerivedCRS.base_crs (α := α) next
  let (datum, ensemble) := match innermost with | Gen.iso19111.model.Crs.Vertical base => (base.datum, base.ensemble) | _ => (none, none)
  let axis := match crs.coordinate_system with | Gen.iso19111.model.CoordinateSystem.Vertical cs => cs.axis | other => (Option.map (fun (x__ : (Gen.iso19111.model.Axis α)) => x__) (Rs.getO (Gen.iso19111.model.CoordinateSystem.axes (α := α) other) 0)).getD ((Gen.iso19111.model.Axis.create (α := α)) "Gravity-related height" "H" "up" (Gen.iso19111.model.UnitOfMeasure.metre (α := α)))
  return ({ identified := crs.identified, datum := datum, ensemble := ensemble, coordinate_system := ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := axis } : (Gen.iso19111.model.VerticalCS α)), geoid_models := #[] } : (Gen.iso19111.model.VerticalCRS α))

end ProjModel

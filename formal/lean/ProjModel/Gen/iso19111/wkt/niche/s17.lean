-- Written by formal/extract from src/iso19111/wkt/niche.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.wkt.niche.s01
import ProjModel.Gen.iso19111.wkt.niche.s02
import ProjModel.Gen.iso19111.wkt.niche.s03
import ProjModel.Gen.iso19111.wkt.niche.s05
import ProjModel.Gen.iso19111.wkt.niche.s06
import ProjModel.Gen.iso19111.wkt.niche.s16
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt.s01
import ProjModel.Gen.iso19111.wkt.s02
import ProjModel.Gen.iso19111.wkt.s04
import ProjModel.Gen.iso19111.wkt.s16

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt.niche.export_base_node {α : Type} [Num α] (base : (Gen.iso19111.model.Crs α)) (keyword : String) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let geodetic_base := match base with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic _ => true | _ => false
  let base_has_id := (!(Gen.iso19111.model.Crs.identifiers (α := α) base).isEmpty) && (geodetic_base || formatter.keywords_2019)
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword (if base_has_id = true then Gen.iso19111.wkt.NodeId.Present else Gen.iso19111.wkt.NodeId.Absent)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter (Gen.iso19111.model.Crs.name (α := α) base)
  formatter := t'4
  match base with
  | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic _ =>
    let some (datum, ensemble, _) := (Gen.iso19111.wkt.niche.geodetic_parts (α := α)) base
      | throw (Gen.iso19111.model.FactoryError.Format "unsupported geodetic base")
    let t'7 := Gen.iso19111.wkt.export_geodetic_anchor (α := α) datum ensemble formatter
    formatter := t'7
    match (Gen.iso19111.wkt.geodetic_meridian (α := α)) datum ensemble with
    | some meridian =>
      let t'9 := Gen.iso19111.wkt.export_prime_meridian (α := α) meridian formatter
      formatter := t'9
    | _ =>
      pure ()
  | Gen.iso19111.model.Crs.Vertical vertical =>
    match vertical.datum with
    | some datum =>
      let t'13 := Gen.iso19111.wkt.export_vertical_datum (α := α) datum formatter
      formatter := t'13
    | _ =>
      match vertical.ensemble with
      | some ensemble =>
        let t'17 := Gen.iso19111.wkt.export_vertical_ensemble (α := α) ensemble formatter
        formatter := t'17
      | _ =>
        pure ()
  | Gen.iso19111.model.Crs.Engineering engineering =>
    let t'21 := Gen.iso19111.wkt.export_engineering_datum (α := α) engineering.datum formatter
    formatter := t'21
  | Gen.iso19111.model.Crs.Parametric parametric =>
    let t'24 := Gen.iso19111.wkt.niche.export_parametric_datum (α := α) parametric.datum formatter
    formatter := t'24
  | Gen.iso19111.model.Crs.Temporal temporal =>
    let t'27 := Gen.iso19111.wkt.niche.export_temporal_datum (α := α) temporal.datum formatter
    formatter := t'27
  | _ =>
    throw (Gen.iso19111.model.FactoryError.Format ((Gen.iso19111.model.Crs.name (α := α) base) ++ " cannot be the base of a derived CRS"))
  if (formatter.keywords_2019 = true) ∧ (¬ ((formatter.id_on_top_only = true) ∧ (((Gen.iso19111.wkt.top_has_id (α := α)) formatter) = true))) then
    formatter := ({ formatter with output_id := formatter.output_id.push true } : (Gen.iso19111.wkt.WktFormatter α))
    let t'30 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) formatter (Gen.iso19111.model.Crs.identifiers (α := α) base)
    formatter := t'30
    let t'31 := formatter.output_id.back?
    formatter := ({ formatter with output_id := formatter.output_id.pop } : (Gen.iso19111.wkt.WktFormatter α))
  let t'33 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'33
  return formatter

@[nospecialize] def Gen.iso19111.wkt.niche.export_derived {α : Type} [Num α] (crs : (Gen.iso19111.niche.DerivedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let kind := Gen.iso19111.niche.DerivedCRS.kind (α := α) crs
  if ¬ (formatter.wkt2 = true) then
    if (kind = Gen.iso19111.niche.DerivedKind.Vertical) ∧ (((Gen.iso19111.wkt.niche.simple_vertical_derivation (α := α)) crs) = true) then
      let t'3 := Gen.iso19111.wkt.export_vertical (α := α) ((Gen.iso19111.wkt.niche.vertical_view (α := α)) crs) formatter
      match t'3 with
      | .ok t'2 =>
        formatter := t'2
      | .error _ => pure ()
      Except.map (fun _ => ()) t'3
      return formatter
    throw (Gen.iso19111.model.FactoryError.Format ((Gen.iso19111.wkt.niche.derived_wkt_refusal (α := α)) kind))
  if (kind = Gen.iso19111.niche.DerivedKind.Engineering) ∧ (¬ (formatter.keywords_2019 = true)) then
    throw (Gen.iso19111.model.FactoryError.Format "DerivedEngineeringCRS can only be exported to WKT2:2019")
  let mut t'4 : (String × String) := default
  match (crs.base, crs.coordinate_system) with
  | (Gen.iso19111.model.Crs.Geographic _, cs) | (Gen.iso19111.model.Crs.Geodetic _, cs) =>
    let geographic_base := (Option.map (fun (parts : ((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α)) × Bool)) => parts.2.2) ((Gen.iso19111.wkt.niche.geodetic_parts (α := α)) crs.base)).getD false
    let base_keyword := if (formatter.keywords_2019 = true) ∧ (geographic_base = true) then "BASEGEOGCRS" else "BASEGEODCRS"
    let keyword := if (formatter.keywords_2019 = true) ∧ ((match cs with | Gen.iso19111.model.CoordinateSystem.Ellipsoidal _ => true | _ => false) = true) then "GEOGCRS" else "GEODCRS"
    t'4 := (keyword, base_keyword)
  | (Gen.iso19111.model.Crs.Vertical _, _) =>
    t'4 := ("VERTCRS", "BASEVERTCRS")
  | (Gen.iso19111.model.Crs.Engineering _, _) =>
    t'4 := ("ENGCRS", "BASEENGCRS")
  | (Gen.iso19111.model.Crs.Parametric _, _) =>
    t'4 := ("PARAMETRICCRS", "BASEPARAMCRS")
  | (Gen.iso19111.model.Crs.Temporal _, _) =>
    t'4 := ("TIMECRS", "BASETIMECRS")
  | _ =>
    throw (Gen.iso19111.model.FactoryError.Format "unsupported base of a derived CRS")
  let (keyword, base_keyword) := t'4
  let t'6 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_ids (α := α)) crs.identified.identifiers)
  formatter := t'6
  let t'8 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter crs.identified.name
  formatter := t'8
  let t'10 ← Gen.iso19111.wkt.niche.export_base_node (α := α) crs.base base_keyword formatter
  formatter := t'10
  let t'12 ← Gen.iso19111.wkt.niche.export_deriving_conversion (α := α) crs.conversion formatter
  formatter := t'12
  let t'14 := Gen.iso19111.wkt.niche.export_axes (α := α) crs.coordinate_system formatter
  formatter := t'14
  let t'16 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter crs.identified
  formatter := t'16
  let t'18 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'18
  return formatter

@[nospecialize] def Gen.iso19111.wkt.niche.export_derived_projected {α : Type} [Num α] (crs : (Gen.iso19111.model.DerivedProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  if (¬ (formatter.wkt2 = true)) ∨ (¬ (formatter.keywords_2019 = true)) then
    throw (Gen.iso19111.model.FactoryError.Format "DerivedProjectedCRS can only be exported to WKT2:2019")
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "DERIVEDPROJCRS" ((Gen.iso19111.wkt.node_from_ids (α := α)) crs.identified.identifiers)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter crs.identified.name
  formatter := t'4
  let base := Gen.iso19111.model.DerivedProjectedCRS.base_crs (α := α) crs
  let t'6 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "BASEPROJCRS" ((Gen.iso19111.wkt.node_from_ids (α := α)) (Gen.iso19111.model.ProjectedCRS.identifiers (α := α) base))
  formatter := t'6
  let t'8 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter (Gen.iso19111.model.ProjectedCRS.name (α := α) base)
  formatter := t'8
  let geodetic := Gen.iso19111.model.ProjectedCRS.base_crs (α := α) base
  let geographic := match geodetic with | Gen.iso19111.model.GeodeticCRS.Geographic _ => true | _ => false
  let t'10 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter (if geographic = true then "BASEGEOGCRS" else "BASEGEODCRS") ((Gen.iso19111.wkt.node_from_ids (α := α)) (Gen.iso19111.model.GeodeticCRS.identifiers (α := α) geodetic))
  formatter := t'10
  let t'12 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter (Gen.iso19111.model.GeodeticCRS.name (α := α) geodetic)
  formatter := t'12
  let t'14 := Gen.iso19111.wkt.export_geodetic_anchor (α := α) (Gen.iso19111.model.GeodeticCRS.datum (α := α) geodetic) (Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) geodetic) formatter
  formatter := t'14
  if formatter.omit_parameter_unit_if_axis = true then
    let t'16 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter ((Gen.iso19111.wkt.base_angular_unit (α := α)) geodetic) none
    formatter := t'16
  match (Gen.iso19111.wkt.geodetic_meridian (α := α)) (Gen.iso19111.model.GeodeticCRS.datum (α := α) geodetic) (Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) geodetic) with
  | some meridian =>
    let t'18 := Gen.iso19111.wkt.export_prime_meridian (α := α) meridian formatter
    formatter := t'18
  | _ =>
    pure ()
  let t'20 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'20
  let t'22 ← Gen.iso19111.wkt.niche.export_projected_conversion (α := α) base formatter
  formatter := t'22
  let non_metre := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => !(Gen.iso19111.model.UnitOfMeasure.same_name (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis) (Gen.iso19111.model.UnitOfMeasure.metre (α := α)))) (Rs.getO base.coordinate_system.axes 0)).getD false
  if ((non_metre = true) ∧ ((Gen.iso19111.model.ProjectedCRS.identifiers (α := α) base).isEmpty = true)) ∧ (¬ (((Gen.iso19111.wkt.niche.known_projected_name (α := α)) base formatter) = true)) then
    let t'24 := Gen.iso19111.wkt.niche.export_axes (α := α) (Gen.iso19111.model.CoordinateSystem.Cartesian base.coordinate_system) formatter
    formatter := t'24
  if (crs.identified.identifiers.isEmpty = true) ∧ (¬ ((Gen.iso19111.model.ProjectedCRS.identifiers (α := α) base).isEmpty = true)) then
    let t'26 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) formatter (Gen.iso19111.model.ProjectedCRS.identifiers (α := α) base)
    formatter := t'26
  let t'28 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'28
  let t'30 ← Gen.iso19111.wkt.niche.export_deriving_conversion (α := α) crs.conversion formatter
  formatter := t'30
  let t'32 := Gen.iso19111.wkt.niche.export_axes (α := α) crs.coordinate_system formatter
  formatter := t'32
  let t'34 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter crs.identified
  formatter := t'34
  let t'36 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'36
  return formatter

end ProjModel

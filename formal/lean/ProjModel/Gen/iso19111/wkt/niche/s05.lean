-- Written by formal/extract from src/iso19111/wkt/niche.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.wkt.niche.s00
import ProjModel.Gen.iso19111.wkt.niche.s02
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt.s01
import ProjModel.Gen.iso19111.wkt.s02
import ProjModel.Gen.iso19111.wkt.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.wkt.niche.export_axes {α : Type} [Num α] (cs : (Gen.iso19111.model.CoordinateSystem α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  let previous := formatter.output_axis
  formatter := ({ formatter with output_axis := Gen.iso19111.wkt.OutputAxisRule.Yes } : (Gen.iso19111.wkt.WktFormatter α))
  let t'2 := Gen.iso19111.wkt.export_cs (α := α) cs formatter
  formatter := t'2
  formatter := ({ formatter with output_axis := previous } : (Gen.iso19111.wkt.WktFormatter α))
  return formatter

def Gen.iso19111.wkt.niche.export_anchor {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  match identified.anchor with
  | some anchor =>
    let t'3 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ANCHOR" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'3
    let t'5 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter anchor
    formatter := t'5
    let t'7 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'7
  | _ =>
    pure ()
  return formatter

def Gen.iso19111.wkt.niche.export_parametric_datum {α : Type} [Num α] (datum : (Gen.iso19111.niche.ParametricDatum α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PDATUM" ((Gen.iso19111.wkt.node_from_ids (α := α)) datum.identified.identifiers)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter datum.identified.name
  formatter := t'4
  let t'6 := Gen.iso19111.wkt.niche.export_anchor (α := α) datum.identified formatter
  formatter := t'6
  let t'8 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'8
  return formatter

def Gen.iso19111.wkt.niche.export_temporal_datum {α : Type} [Num α] (datum : (Gen.iso19111.niche.TemporalDatum α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "TDATUM" ((Gen.iso19111.wkt.node_from_ids (α := α)) datum.identified.identifiers)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter datum.identified.name
  formatter := t'4
  if formatter.keywords_2019 = true then
    let t'6 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "CALENDAR" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'6
    let t'8 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter datum.calendar
    formatter := t'8
    let t'10 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'10
  if ¬ (datum.origin.isEmpty = true) then
    let t'12 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "TIMEORIGIN" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'12
    if ((Gen.iso19111.wkt.niche.is_iso_8601 (α := α)) datum.origin) = true then
      let t'14 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter datum.origin
      formatter := t'14
    else
      let t'16 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter datum.origin
      formatter := t'16
    let t'18 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'18
  let t'20 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'20
  return formatter

def Gen.iso19111.wkt.niche.export_base_node {α : Type} [Num α] (base : (Gen.iso19111.model.Crs α)) (keyword : String) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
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

def Gen.iso19111.wkt.niche.known_projected_name {α : Type} [Num α] (base : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : Bool := Id.run do
  let some db := formatter.db
    | return false
  return (Option.map (fun (found : (Array (Gen.iso19111.factory.AuthorityObject α))) => decide ((Int.ofNat found.size) = (1 : Int))) (Gen.iso19111.factory.AuthorityFactory.create_objects_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "") (Gen.iso19111.model.ProjectedCRS.name (α := α) base) #[Gen.iso19111.factory.ObjectType.ProjectedCrs] Gen.iso19111.factory.NameMatch.Exact (2 : Int)).toOption).getD false

def Gen.iso19111.wkt.niche.require_wkt2 {α : Type} [Num α] (formatter : (Gen.iso19111.wkt.WktFormatter α)) (what : String) : (Except Gen.iso19111.model.FactoryError Unit) :=
  if formatter.wkt2 = true then (.ok ()) else (.error (Gen.iso19111.model.FactoryError.Format (what ++ " can only be exported to WKT2")))

def Gen.iso19111.wkt.niche.export_parametric {α : Type} [Num α] (crs : (Gen.iso19111.niche.ParametricCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let t'1 ← (Gen.iso19111.wkt.niche.require_wkt2 (α := α)) formatter "ParametricCRS"
  let t'3 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PARAMETRICCRS" ((Gen.iso19111.wkt.node_from_ids (α := α)) crs.identified.identifiers)
  formatter := t'3
  let t'5 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter crs.identified.name
  formatter := t'5
  let t'7 := Gen.iso19111.wkt.niche.export_parametric_datum (α := α) crs.datum formatter
  formatter := t'7
  let t'9 := Gen.iso19111.wkt.niche.export_axes (α := α) (Gen.iso19111.model.CoordinateSystem.Parametric crs.coordinate_system) formatter
  formatter := t'9
  let t'11 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter crs.identified
  formatter := t'11
  let t'13 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'13
  return formatter

def Gen.iso19111.wkt.niche.export_temporal {α : Type} [Num α] (crs : (Gen.iso19111.niche.TemporalCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let t'1 ← (Gen.iso19111.wkt.niche.require_wkt2 (α := α)) formatter "TemporalCRS"
  let t'3 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "TIMECRS" ((Gen.iso19111.wkt.node_from_ids (α := α)) crs.identified.identifiers)
  formatter := t'3
  let t'5 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter crs.identified.name
  formatter := t'5
  let t'7 := Gen.iso19111.wkt.niche.export_temporal_datum (α := α) crs.datum formatter
  formatter := t'7
  let t'9 := Gen.iso19111.wkt.niche.export_axes (α := α) (Gen.iso19111.model.CoordinateSystem.Temporal crs.coordinate_system) formatter
  formatter := t'9
  let t'11 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter crs.identified
  formatter := t'11
  let t'13 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'13
  return formatter

end ProjModel

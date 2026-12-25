-- Written by formal/extract from src/iso19111/wkt/niche.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.wkt.niche.s00
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt.s01
import ProjModel.Gen.iso19111.wkt.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt.niche.export_axes {α : Type} [Num α] (cs : (Gen.iso19111.model.CoordinateSystem α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  let previous := formatter.output_axis
  formatter := ({ formatter with output_axis := Gen.iso19111.wkt.OutputAxisRule.Yes } : (Gen.iso19111.wkt.WktFormatter α))
  let t'2 := Gen.iso19111.wkt.export_cs (α := α) cs formatter
  formatter := t'2
  formatter := ({ formatter with output_axis := previous } : (Gen.iso19111.wkt.WktFormatter α))
  return formatter

@[nospecialize] def Gen.iso19111.wkt.niche.export_anchor {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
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

@[nospecialize] def Gen.iso19111.wkt.niche.export_parametric_datum {α : Type} [Num α] (datum : (Gen.iso19111.niche.ParametricDatum α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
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

@[nospecialize] def Gen.iso19111.wkt.niche.export_temporal_datum {α : Type} [Num α] (datum : (Gen.iso19111.niche.TemporalDatum α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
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

@[nospecialize] def Gen.iso19111.wkt.niche.require_wkt2 {α : Type} [Num α] (formatter : (Gen.iso19111.wkt.WktFormatter α)) (what : String) : (Except Gen.iso19111.model.FactoryError Unit) :=
  if formatter.wkt2 = true then (.ok ()) else (.error (Gen.iso19111.model.FactoryError.Format (what ++ " can only be exported to WKT2")))

@[nospecialize] def Gen.iso19111.wkt.niche.export_parametric {α : Type} [Num α] (crs : (Gen.iso19111.niche.ParametricCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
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

@[nospecialize] def Gen.iso19111.wkt.niche.export_temporal {α : Type} [Num α] (crs : (Gen.iso19111.niche.TemporalCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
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

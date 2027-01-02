-- Written by formal/extract from src/iso19111/niche.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt.s01
import ProjModel.Gen.iso19111.wkt.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.niche.ParametricDatum.export_to_wkt {α : Type} [Num α] (self : (Gen.iso19111.niche.ParametricDatum α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (String × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut formatter := formatter
  if ¬ (formatter.wkt2 = true) then
    throw (Gen.iso19111.model.FactoryError.Format "a parametric datum can only be exported to WKT2")
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PDATUM" ((Gen.iso19111.wkt.node_from_ids (α := α)) self.identified.identifiers)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter (Gen.iso19111.niche.ParametricDatum.name (α := α) self)
  formatter := t'4
  match Gen.iso19111.niche.ParametricDatum.anchor_definition (α := α) self with
  | some anchor =>
    let t'7 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ANCHOR" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'7
    let t'9 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter anchor
    formatter := t'9
    let t'11 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'11
  | _ =>
    pure ()
  let t'14 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) formatter self.identified.identifiers
  formatter := t'14
  let t'16 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'16
  let t'17 := formatter.result
  formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
  return (t'17, formatter)

@[nospecialize] def Gen.iso19111.niche.TemporalDatum.export_to_wkt {α : Type} [Num α] (self : (Gen.iso19111.niche.TemporalDatum α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (String × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut formatter := formatter
  if ¬ (formatter.wkt2 = true) then
    throw (Gen.iso19111.model.FactoryError.Format "a temporal datum can only be exported to WKT2")
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "TDATUM" ((Gen.iso19111.wkt.node_from_ids (α := α)) self.identified.identifiers)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter (Gen.iso19111.niche.TemporalDatum.name (α := α) self)
  formatter := t'4
  if formatter.keywords_2019 = true then
    let t'6 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "CALENDAR" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'6
    let t'8 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter self.calendar
    formatter := t'8
    let t'10 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'10
  if ¬ (self.origin.isEmpty = true) then
    let t'12 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "TIMEORIGIN" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'12
    if ((Gen.iso19111.wkt.is_iso_8601 (α := α)) self.origin) = true then
      let t'14 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter self.origin
      formatter := t'14
    else
      let t'16 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter self.origin
      formatter := t'16
    let t'18 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'18
  let t'20 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) formatter self.identified.identifiers
  formatter := t'20
  let t'22 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'22
  let t'23 := formatter.result
  formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
  return (t'23, formatter)

end ProjModel

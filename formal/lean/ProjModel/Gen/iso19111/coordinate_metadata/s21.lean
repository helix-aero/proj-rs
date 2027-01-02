-- Written by formal/extract from src/iso19111/coordinate_metadata.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.coordinate_metadata.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt.s04
import ProjModel.Gen.iso19111.wkt.s20

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.coordinate_metadata.CoordinateMetadata.export_to_wkt {α : Type} [Num α] (self : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (String × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut formatter := formatter
  if (¬ (formatter.wkt2 = true)) ∨ (¬ (formatter.keywords_2019 = true)) then
    throw (Gen.iso19111.model.FactoryError.Format "CoordinateMetadata can only be exported since WKT2:2019")
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "COORDINATEMETADATA" Gen.iso19111.wkt.NodeId.Absent
  formatter := t'2
  let t'4 ← Gen.iso19111.wkt.export_crs (α := α) (Gen.iso19111.coordinate_metadata.CoordinateMetadata.crs' (α := α) self) formatter
  formatter := t'4
  match Gen.iso19111.coordinate_metadata.CoordinateMetadata.coordinate_epoch (α := α) self with
  | some epoch =>
    let t'7 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "EPOCH" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'7
    let t'9 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter epoch
    formatter := t'9
    let t'11 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'11
  | _ =>
    pure ()
  let t'14 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'14
  let t'15 := formatter.result
  formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
  return (t'15, formatter)

end ProjModel

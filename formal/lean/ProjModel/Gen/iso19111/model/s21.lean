-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.wkt.s04
import ProjModel.Gen.iso19111.wkt.s20

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.model.Crs.export_to_wkt {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (String × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut formatter := formatter
  let t'2 ← Gen.iso19111.wkt.export_crs (α := α) self formatter
  formatter := t'2
  let t'3 := formatter.result
  formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
  return (t'3, formatter)

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.export_to_wkt {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (String × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut formatter := formatter
  let t'2 ← Gen.iso19111.wkt.export_concatenated (α := α) self formatter
  formatter := t'2
  let t'3 := formatter.result
  formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
  return (t'3, formatter)

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.export_to_wkt {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (String × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut formatter := formatter
  let t'2 ← Gen.iso19111.wkt.export_operation (α := α) self formatter
  formatter := t'2
  let t'3 := formatter.result
  formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
  return (t'3, formatter)

@[nospecialize] def Gen.iso19111.model.Transformation.export_to_wkt {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (String × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut formatter := formatter
  let t'2 ← Gen.iso19111.wkt.export_transformation (α := α) self formatter
  formatter := t'2
  let t'3 := formatter.result
  formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
  return (t'3, formatter)

end ProjModel

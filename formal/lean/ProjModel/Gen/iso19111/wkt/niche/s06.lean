-- Written by formal/extract from src/iso19111/wkt/niche.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt.s04
import ProjModel.Gen.iso19111.wkt.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt.niche.export_deriving_conversion {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  formatter := ({ formatter with use_deriving_conversion := true } : (Gen.iso19111.wkt.WktFormatter α))
  let t'3 := Gen.iso19111.wkt.export_conversion (α := α) conversion formatter Gen.iso19111.wkt.BaseShape.NotSphere none
  match t'3 with
  | .ok t'2 =>
    formatter := t'2
  | .error _ => pure ()
  let result := Except.map (fun _ => ()) t'3
  formatter := ({ formatter with use_deriving_conversion := false } : (Gen.iso19111.wkt.WktFormatter α))
  result
  return formatter

@[nospecialize] def Gen.iso19111.wkt.niche.export_projected_conversion {α : Type} [Num α] (base : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let t'3 := Gen.iso19111.wkt.export_conversion (α := α) base.conversion formatter Gen.iso19111.wkt.BaseShape.NotSphere none
  match t'3 with
  | .ok t'2 =>
    formatter := t'2
  | .error _ => pure ()
  Except.map (fun _ => ()) t'3
  return formatter

end ProjModel

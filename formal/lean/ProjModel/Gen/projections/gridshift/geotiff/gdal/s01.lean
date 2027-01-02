-- Written by formal/extract from src/projections/gridshift/geotiff/gdal.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.gridshift.geotiff.samples.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.geotiff.gdal.parse_nodata {α : Type} [Num α] (text : String) : (Option α) := do
  let text'1 := Rs.trimMatches text (Rs.pFn (fun (ch : Char) => (decide (ch = '\x00')) || (Rs.isWs ch)))
  let t'2 ← (Rs.parseF text'1 : Except Unit α).toOption
  let value := t'2
  some ((Gen.projections.gridshift.geotiff.samples.f32_from_f64 (α := α)) value)

end ProjModel

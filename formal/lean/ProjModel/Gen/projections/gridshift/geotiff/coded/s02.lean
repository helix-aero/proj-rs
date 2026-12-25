-- Written by formal/extract from src/projections/gridshift/geotiff/coded.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projections.gridshift.geotiff.tags.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.geotiff.coded.codec_tags {α : Type} [Num α] (decoder : Gen.outside.Decoder) : (Except Unit ((Int × Int) × Gen.outside.Decoder)) := do
  let mut decoder := decoder
  let (t'1, t'2) ← Gen.projections.gridshift.geotiff.tags.optional_u32 (α := α) decoder Gen.outside.Tag.Compression
  decoder := t'2
  let compression := t'1.getD (1 : Int)
  let (t'3, t'4) ← Gen.projections.gridshift.geotiff.tags.optional_u32 (α := α) decoder Gen.outside.Tag.Predictor
  decoder := t'4
  let predictor := t'3.getD (1 : Int)
  return ((compression, predictor), decoder)

end ProjModel

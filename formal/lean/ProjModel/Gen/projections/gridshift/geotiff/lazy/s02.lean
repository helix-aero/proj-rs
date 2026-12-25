-- Written by formal/extract from src/projections/gridshift/geotiff/lazy.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projections.gridshift.geotiff.coded.s01
import ProjModel.Gen.projections.gridshift.geotiff.tags.s01
import ProjModel.Gen.projections.gridshift.tiles.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.geotiff.lazy.lazy_layout {α : Type} [Num α] (decoder : Gen.outside.Decoder) (bits : Int) (format : Int) : (Except Unit ((Option (Gen.projections.gridshift.tiles.Layout × Gen.projections.gridshift.tiles.Reading)) × Gen.outside.Decoder)) := do
  let mut decoder := decoder
  let (t'1, t'2) ← Gen.projections.gridshift.geotiff.tags.optional_u32 (α := α) decoder Gen.outside.Tag.Compression
  decoder := t'2
  let compression := t'1.getD (1 : Int)
  let (t'3, t'4) ← Gen.projections.gridshift.geotiff.tags.optional_u32 (α := α) decoder Gen.outside.Tag.Predictor
  decoder := t'4
  let predictor := t'3.getD (1 : Int)
  let mut t'5 : Gen.projections.gridshift.tiles.Reading := default
  let t'6 := (compression, predictor)
  match t'6 with
  | (1, 1) =>
    t'5 := Gen.projections.gridshift.tiles.Reading.Raw
  | (1, part__7) | (8, part__7) | (32946, part__7) =>
    if ((1 : Int) ≤ part__7 ∧ part__7 ≤ (3 : Int)) then
      t'5 := Gen.projections.gridshift.tiles.Reading.Decoded
    else
      match t'6 with
      | _ =>
        match (Gen.projections.gridshift.geotiff.coded.coded_of (α := α)) compression predictor bits format with
        | some coded =>
          t'5 := Gen.projections.gridshift.tiles.Reading.Coded coded
        | none =>
          return (none, decoder)
  | _ =>
    match t'6 with
    | _ =>
      match (Gen.projections.gridshift.geotiff.coded.coded_of (α := α)) compression predictor bits format with
      | some coded =>
        t'5 := Gen.projections.gridshift.tiles.Reading.Coded coded
      | none =>
        return (none, decoder)
  let reading := t'5
  let layout := if (Gen.outside.Decoder.get_tag_u32 (α := α) decoder Gen.outside.Tag.TileWidth).toOption.isSome = true then Gen.projections.gridshift.tiles.Layout.Tiles else Gen.projections.gridshift.tiles.Layout.Strips
  return (some (layout, reading), decoder)

end ProjModel

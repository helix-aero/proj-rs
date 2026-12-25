-- Written by formal/extract from formal/extract/model/outside.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projections.gridshift.geotiff.samples.s01
import ProjModel.Gen.projections.models.inflate
import ProjModel.Gen.projections.tiff_codec
import ProjModel.Gen.projections.tiff_codec.predictor

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.outside.Decoder.read_chunk {α : Type} [Num α] (self : Gen.outside.Decoder) (index : Int) : (Except Unit (Gen.outside.DecodingResult α)) := do
  let tiled := (Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.TileWidth).toOption.isSome
  let t'1 ← Gen.outside.Decoder.get_tag_u64_vec (α := α) self (if tiled = true then Gen.outside.Tag.TileOffsets else Gen.outside.Tag.StripOffsets)
  let offsets := t'1
  let t'2 ← Gen.outside.Decoder.get_tag_u64_vec (α := α) self (if tiled = true then Gen.outside.Tag.TileByteCounts else Gen.outside.Tag.StripByteCounts)
  let counts := t'2
  let t'3 ← Rs.okOr (Rs.getO offsets index) ()
  let from' := t'3
  let t'4 ← Rs.okOr (Rs.getO counts index) ()
  let len := t'4
  if (from' + len) > (Int.ofNat self.bytes.size) then
    throw ()
  let stored := Rs.slice self.bytes from' (from' + len)
  let compression := (Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.Compression).toOption.getD (1 : Int)
  let mut raw : (Array Int) := #[]
  if compression = (1 : Int) then
    raw := stored
  else
    let t'5 ← Rs.okOr ((Gen.projections.models.inflate.zlib_decode (α := α)) stored) ()
    raw := t'5
  let t'6 ← Gen.outside.Decoder.find_tag (α := α) self Gen.outside.Tag.BitsPerSample
  let t'7 ← (Gen.outside.first_of (α := α)) t'6
  let bits := t'7
  let t'8 ← Gen.outside.Decoder.find_tag (α := α) self Gen.outside.Tag.SampleFormat
  let t'9 ← (Gen.outside.first_of (α := α)) t'8
  let format := t'9
  let spp := (Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.SamplesPerPixel).toOption.getD (1 : Int)
  let planar := (Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.PlanarConfiguration).toOption.getD (1 : Int)
  let stride := if planar = (2 : Int) then (1 : Int) else spp
  let order := if self.big = true then Gen.projections.tiff_codec.ByteOrder.Big else Gen.projections.tiff_codec.ByteOrder.Little
  let (tile_w, tile_h) := Gen.outside.Decoder.chunk_dimensions (α := α) self
  let row_samples := tile_w * stride
  let row_bytes := row_samples * (Int.tdiv bits (8 : Int))
  let predictor := match (Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.Predictor).toOption.getD (1 : Int) with | 2 => Gen.projections.tiff_codec.predictor.Predictor.Horizontal | 3 => Gen.projections.tiff_codec.predictor.Predictor.Float | _ => Gen.projections.tiff_codec.predictor.Predictor.Plain
  let t'11 ← Gen.projections.tiff_codec.predictor.undo_predictor (α := α) raw row_bytes stride bits predictor order
  raw := t'11
  let t'12 ← (Gen.projections.gridshift.geotiff.samples.raw_samples (α := α)) raw format bits order
  let values := t'12
  let (data_w, data_h) := Gen.outside.Decoder.chunk_data_dimensions (α := α) self index
  let mut out : (Array α) := #[]
  for row in Rs.rangeI (0 : Int) data_h do
    for k in Rs.rangeI (0 : Int) (data_w * stride) do
      let t'13 ← Rs.okOr (Rs.getO values ((row * row_samples) + k)) ()
      out := out.push t'13
  return Gen.outside.DecodingResult.F32 out

end ProjModel

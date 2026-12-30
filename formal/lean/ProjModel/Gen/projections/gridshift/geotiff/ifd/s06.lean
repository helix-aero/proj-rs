-- Written by formal/extract from src/projections/gridshift/geotiff/ifd.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projections.gridshift.geotiff.coded.s00
import ProjModel.Gen.projections.gridshift.geotiff.coded.s01
import ProjModel.Gen.projections.gridshift.geotiff.coded.s02
import ProjModel.Gen.projections.gridshift.geotiff.coded.s03
import ProjModel.Gen.projections.gridshift.geotiff.gdal.s00
import ProjModel.Gen.projections.gridshift.geotiff.gdal.s01
import ProjModel.Gen.projections.gridshift.geotiff.georef.s02
import ProjModel.Gen.projections.gridshift.geotiff.ifd.s00
import ProjModel.Gen.projections.gridshift.geotiff.ifd.s04
import ProjModel.Gen.projections.gridshift.geotiff.lazy.s02
import ProjModel.Gen.projections.gridshift.geotiff.s05
import ProjModel.Gen.projections.gridshift.geotiff.samples.s03
import ProjModel.Gen.projections.gridshift.geotiff.tags.s01
import ProjModel.Gen.projections.gridshift.tiles.s00
import ProjModel.Gen.projections.gridshift.tiles.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.geotiff.ifd.read_ifd {α : Type} [Num α] (decoder : Gen.outside.Decoder) (mode : (Gen.projections.gridshift.geotiff.ifd.Mode α)) : (Except Gen.projections.gridshift.geotiff.ifd.IfdFail ((Gen.projections.gridshift.geotiff.RawIfd α) × Gen.outside.Decoder)) := do
  let mut decoder := decoder
  let t'1 ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Except.mapError (fun (_ : Unit) => ()) (Gen.outside.Decoder.dimensions (α := α) decoder))
  let (width_u, height_u) := t'1
  if (width_u = (0 : Int)) ∨ (height_u = (0 : Int)) then
    throw Gen.projections.gridshift.geotiff.ifd.IfdFail.Invalid
  let t'2 ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Except.mapError (fun (_ : Unit) => ()) (if (-(2 ^ 31)) ≤ width_u ∧ width_u ≤ (2 ^ 31 - 1) then Except.ok width_u else Except.error ()))
  let width := t'2
  let t'3 ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Except.mapError (fun (_ : Unit) => ()) (if (-(2 ^ 31)) ≤ height_u ∧ height_u ≤ (2 ^ 31 - 1) then Except.ok height_u else Except.error ()))
  let height := t'3
  let (t'4, t'5) ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Gen.projections.gridshift.geotiff.tags.required_u32 (α := α) decoder Gen.outside.Tag.SamplesPerPixel)
  decoder := t'5
  let spp_u := t'4
  if spp_u = (0 : Int) then
    throw Gen.projections.gridshift.geotiff.ifd.IfdFail.Invalid
  let t'6 ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ spp_u ∧ spp_u ≤ (2 ^ 64 - 1) then Except.ok spp_u else Except.error ()))
  let spp := t'6
  let (t'7, t'8) ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Gen.projections.gridshift.geotiff.tags.first_unsigned (α := α) decoder Gen.outside.Tag.BitsPerSample)
  decoder := t'8
  let bits := t'7
  let (t'9, t'10) ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Gen.projections.gridshift.geotiff.tags.first_unsigned (α := α) decoder Gen.outside.Tag.SampleFormat)
  decoder := t'10
  let format := t'9
  if ¬ (((Gen.projections.gridshift.geotiff.ifd.supported_sample (α := α)) format bits) = true) then
    throw Gen.projections.gridshift.geotiff.ifd.IfdFail.Invalid
  let (t'11, t'12) ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Gen.projections.gridshift.geotiff.tags.required_u32 (α := α) decoder Gen.outside.Tag.PlanarConfiguration)
  decoder := t'12
  let planar := t'11
  if (planar ≠ (1 : Int)) ∧ (planar ≠ (2 : Int)) then
    throw Gen.projections.gridshift.geotiff.ifd.IfdFail.Invalid
  let (t'13, t'14) ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Gen.projections.gridshift.geotiff.tags.optional_u32 (α := α) decoder Gen.outside.Tag.PhotometricInterpretation)
  decoder := t'14
  match t'13 with
  | some photo =>
    if photo ≠ (1 : Int) then
      throw Gen.projections.gridshift.geotiff.ifd.IfdFail.Invalid
  | _ =>
    pure ()
  let (t'15, t'16) ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Gen.projections.gridshift.geotiff.tags.optional_u32 (α := α) decoder Gen.outside.Tag.NewSubfileType)
  decoder := t'16
  let subfile := t'15.getD (0 : Int)
  let (t'17, t'18) ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Gen.projections.gridshift.geotiff.georef.read_extent (α := α) decoder width_u height_u)
  decoder := t'18
  let (extent, bottom_up) := t'17
  let storage := if planar = (2 : Int) then Gen.projections.gridshift.tiles.Storage.Separate else Gen.projections.gridshift.tiles.Storage.Chunky
  let (t'19, t'20) ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Gen.projections.gridshift.geotiff.tags.optional_u32 (α := α) decoder Gen.outside.Tag.FillOrder)
  decoder := t'20
  if (t'19.getD (1 : Int)) ≠ (1 : Int) then
    throw Gen.projections.gridshift.geotiff.ifd.IfdFail.Invalid
  let (t'21, t'22) ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Gen.projections.gridshift.geotiff.coded.codec_tags (α := α) decoder)
  decoder := t'22
  let (compression, predictor) := t'21
  let mut t'23 : (Gen.projections.gridshift.tiles.Samples α) := default
  let t'24 := mode
  if (((Gen.projections.gridshift.geotiff.coded.is_undecoded (α := α)) compression) = true) then
    t'23 := Gen.projections.gridshift.tiles.Samples.Undecoded
  else
    match t'24 with
    | Gen.projections.gridshift.geotiff.ifd.Mode.Eager order =>
      match (Gen.projections.gridshift.geotiff.coded.coded_of (α := α)) compression predictor bits format with
      | some coded =>
        let whole := ({ size := (width_u, height_u), spp := spp, storage := storage, bits := bits, format := format, order := order } : Gen.projections.gridshift.geotiff.coded.Whole)
        let (t'26, t'27) ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Gen.projections.gridshift.geotiff.coded.decode_coded_samples (α := α) decoder coded whole)
        decoder := t'27
        t'23 := Gen.projections.gridshift.tiles.Samples.Flat t'26
      | none =>
        let (t'28, t'29) ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Gen.projections.gridshift.geotiff.samples.decode_samples (α := α) decoder width_u height_u spp storage)
        decoder := t'29
        t'23 := Gen.projections.gridshift.tiles.Samples.Flat t'28
    | Gen.projections.gridshift.geotiff.ifd.Mode.Lazy file order ifd =>
      let (t'31, t'32) ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Gen.projections.gridshift.geotiff.lazy.lazy_layout (α := α) decoder bits format)
      decoder := t'32
      let some (layout, reading) := t'31
        | throw Gen.projections.gridshift.geotiff.ifd.IfdFail.NotLazy
      let (offset_tag, count_tag) := match layout with | Gen.projections.gridshift.tiles.Layout.Tiles => (Gen.outside.Tag.TileOffsets, Gen.outside.Tag.TileByteCounts) | Gen.projections.gridshift.tiles.Layout.Strips => (Gen.outside.Tag.StripOffsets, Gen.outside.Tag.StripByteCounts)
      let tile := Gen.outside.Decoder.chunk_dimensions (α := α) decoder
      let t'33 ← Except.mapError (fun (_ : Unit) => Gen.projections.gridshift.geotiff.ifd.IfdFail.Invalid) (Gen.outside.Decoder.get_tag_u64_vec (α := α) decoder offset_tag)
      let offsets := t'33
      let t'34 ← Except.mapError (fun (_ : Unit) => Gen.projections.gridshift.geotiff.ifd.IfdFail.Invalid) (Gen.outside.Decoder.get_tag_u64_vec (α := α) decoder count_tag)
      let counts := t'34
      if (Int.ofNat offsets.size) ≠ (Int.ofNat counts.size) then
        throw Gen.projections.gridshift.geotiff.ifd.IfdFail.Invalid
      let image := ({ size := (width_u, height_u), tile := tile, spp := spp, bits := bits, format := format, order := order, layout := layout, storage := storage, reading := reading, ifd := ifd, places := offsets.zip counts } : Gen.projections.gridshift.tiles.ImageTiles)
      let t'35 ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) ((Gen.projections.gridshift.tiles.LazyIfd.new (α := α)) file image)
      t'23 := Gen.projections.gridshift.tiles.Samples.Lazy t'35
    | _ =>
      throw default
  let samples := t'23
  let (t'36, t'37) ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Gen.projections.gridshift.geotiff.tags.optional_string (α := α) decoder ((Gen.outside.Tag.from_u16_exhaustive (α := α)) (Gen.projections.gridshift.geotiff.gdal.GDAL_METADATA (α := α) : Int)))
  decoder := t'37
  let text := t'36
  let fields := (Option.map (fun (value : String) => (Gen.projections.gridshift.geotiff.gdal.parse_gdal (α := α)) value spp) text).getD ({ meta' := #[], scale := #[], offset := #[] } : (Gen.projections.gridshift.geotiff.gdal.GdalFields α))
  let meta' := fields.meta'
  let scale := fields.scale
  let offset := fields.offset
  let (t'38, t'39) ← Except.mapError (Gen.projections.gridshift.geotiff.ifd.IfdFail.from_Unit (α := α)) (Gen.projections.gridshift.geotiff.tags.optional_string (α := α) decoder ((Gen.outside.Tag.from_u16_exhaustive (α := α)) (Gen.projections.gridshift.geotiff.gdal.GDAL_NODATA (α := α) : Int)))
  decoder := t'39
  let nodata := t'38.bind (Gen.projections.gridshift.geotiff.gdal.parse_nodata (α := α))
  return (({ width := width, height := height, extent := extent, bottom_up := bottom_up, spp := spp, samples := samples, scale := scale, offset := offset, nodata := nodata, meta' := meta', subfile := subfile } : (Gen.projections.gridshift.geotiff.RawIfd α)), decoder)

end ProjModel

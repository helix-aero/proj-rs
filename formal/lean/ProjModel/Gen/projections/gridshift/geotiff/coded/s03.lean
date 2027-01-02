-- Written by formal/extract from src/projections/gridshift/geotiff/coded.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projections.gridshift.geotiff.coded.s00
import ProjModel.Gen.projections.gridshift.geotiff.coded.s01
import ProjModel.Gen.projections.gridshift.geotiff.samples.s01
import ProjModel.Gen.projections.gridshift.tiles.s00
import ProjModel.Gen.projections.gridshift.tiles.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.geotiff.coded.decode_coded_samples {α : Type} [Num α] (decoder : Gen.outside.Decoder) (coded : Gen.projections.gridshift.tiles.Coded) (image : Gen.projections.gridshift.geotiff.coded.Whole) : (Except Unit ((Array α) × Gen.outside.Decoder)) := do
  let mut decoder := decoder
  let layout := if (Gen.outside.Decoder.get_tag_u32 (α := α) decoder Gen.outside.Tag.TileWidth).toOption.isSome = true then Gen.projections.gridshift.tiles.Layout.Tiles else Gen.projections.gridshift.tiles.Layout.Strips
  let (offset_tag, count_tag) := match layout with | Gen.projections.gridshift.tiles.Layout.Tiles => (Gen.outside.Tag.TileOffsets, Gen.outside.Tag.TileByteCounts) | Gen.projections.gridshift.tiles.Layout.Strips => (Gen.outside.Tag.StripOffsets, Gen.outside.Tag.StripByteCounts)
  let tile := Gen.outside.Decoder.chunk_dimensions (α := α) decoder
  let t'1 ← (Gen.projections.gridshift.tiles.Geometry.new (α := α)) image.size tile layout image.spp image.storage
  let geo := t'1
  let t'2 ← Except.mapError (fun (_ : Unit) => ()) (Gen.outside.Decoder.get_tag_u64_vec (α := α) decoder offset_tag)
  let offsets := t'2
  let t'3 ← Except.mapError (fun (_ : Unit) => ()) (Gen.outside.Decoder.get_tag_u64_vec (α := α) decoder count_tag)
  let counts := t'3
  let mut t'4 : Bool := decide ((Int.ofNat offsets.size) ≠ (Int.ofNat counts.size))
  if ¬ t'4 then
    let t'5 ← Gen.projections.gridshift.tiles.Geometry.chunk_count (α := α) geo
    t'4 := decide ((Int.ofNat offsets.size) ≠ t'5)
  if t'4 = true then
    throw ()
  let width := geo.width
  let t'6 ← Rs.okOr ((Rs.checkedI 0 (2 ^ 64 - 1) (width * geo.height)).bind (fun (pixels : Int) => Rs.checkedI 0 (2 ^ 64 - 1) (pixels * geo.spp))) ()
  let len := t'6
  if len > (((64 : Int) * (1024 : Int)) * (1024 : Int)) then
    throw ()
  let mut dest := Array.replicate (Int.toNat len) (0.0 : α)
  for (index, (offset, count)) in (offsets.zip counts).mapIdx fun k x => ((k : Int), x) do
    let plane := Int.tdiv index geo.per_plane
    let tile_index := Int.tmod index geo.per_plane
    let (valid_w, valid_h) := Gen.projections.gridshift.tiles.Geometry.data_dims (α := α) geo tile_index
    let x0 := (Int.tmod tile_index geo.across) * geo.tile_w
    let y0 := (Int.tdiv tile_index geo.across) * geo.tile_h
    let t'7 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ count ∧ count ≤ (2 ^ 64 - 1) then Except.ok count else Except.error ())
    let size := t'7
    let t'8 ← (Gen.projections.gridshift.geotiff.coded.chunk_bytes (α := α)) (Gen.outside.Decoder.inner (α := α) decoder) offset size
    let bytes := t'8
    let chunk := ({ len := Gen.projections.gridshift.tiles.Geometry.expected_len (α := α) geo tile_index, row_samples := geo.tile_w * geo.chunk_spp, chunk_spp := geo.chunk_spp, bits := image.bits, format := image.format, order := image.order } : Gen.projections.gridshift.tiles.Chunk)
    let t'9 ← (Gen.projections.gridshift.tiles.decode_coded (α := α)) bytes coded chunk
    let values := t'9
    let t'11 ← Gen.projections.gridshift.geotiff.samples.place (α := α) dest width geo.spp image.storage plane x0 y0 geo.tile_w valid_w valid_h values
    dest := t'11
  return (dest, decoder)

end ProjModel

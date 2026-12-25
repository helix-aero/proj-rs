-- Written by formal/extract from src/projections/gridshift/tiles.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02
import ProjModel.Gen.outside.s04
import ProjModel.Gen.projections.gridshift.geotiff.s00
import ProjModel.Gen.projections.gridshift.geotiff.samples.s01
import ProjModel.Gen.projections.gridshift.tiles.s00
import ProjModel.Gen.projections.gridshift.tiles.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.tiles.LazyIfd.decode_chunk {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) (chunk : Int) : (Except Unit (Array α)) := do
  let t'1 ← (Gen.outside.whole_file (α := α)) self.file
  let bytes := t'1
  let t'2 ← (Gen.outside.Decoder.of (α := α)) bytes
  let mut decoder := t'2
  let t'4 ← Gen.outside.Decoder.seek_to_image (α := α) decoder self.ifd
  decoder := t'4
  let t'5 ← Gen.outside.Decoder.read_chunk (α := α) decoder (Rs.wrapU 32 chunk)
  let decoded := t'5
  let t'6 ← (Gen.projections.gridshift.geotiff.samples.to_f32 (α := α)) decoded
  let values := t'6
  let (data_w, data_h) := Gen.projections.gridshift.tiles.Geometry.data_dims (α := α) self.geo (Gen.projections.gridshift.tiles.Geometry.plane_tile (α := α) self.geo chunk)
  let row_len := data_w * self.geo.chunk_spp
  if (row_len = (0 : Int)) ∨ ((Int.ofNat values.size) < (row_len * data_h)) then
    throw ()
  let stride := self.geo.tile_w * self.geo.chunk_spp
  let mut out := Array.replicate (Int.toNat (stride * data_h)) (0.0 : α)
  for row in Rs.rangeI (0 : Int) data_h do
    for k in Rs.rangeI (0 : Int) row_len do
      out := Rs.setIdx out ((row * stride) + k) (Rs.idx values ((row * row_len) + k))
  return out

@[nospecialize] def Gen.projections.gridshift.tiles.LazyIfd.read_decoded {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) (chunk : Int) : (Except Unit (Array α)) :=
  ((Gen.projections.gridshift.geotiff.contained (α := α)) (fun (_ : Unit) => Gen.projections.gridshift.tiles.LazyIfd.decode_chunk (α := α) self chunk) : (Except Unit (Array α)))

@[nospecialize] def Gen.projections.gridshift.tiles.LazyIfd.load {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) (chunk : Int) : (Except Unit (Array α)) := do
  let mut t'1 : (Array α) := default
  match self.reading with
  | Gen.projections.gridshift.tiles.Reading.Raw =>
    let t'3 ← Gen.projections.gridshift.tiles.LazyIfd.read_raw (α := α) self chunk
    t'1 := t'3
  | Gen.projections.gridshift.tiles.Reading.Decoded =>
    let t'5 ← Gen.projections.gridshift.tiles.LazyIfd.read_decoded (α := α) self chunk
    t'1 := t'5
  | Gen.projections.gridshift.tiles.Reading.Coded coded =>
    let t'7 ← Gen.projections.gridshift.tiles.LazyIfd.read_coded (α := α) self chunk coded
    t'1 := t'7
  let values := t'1
  return values

@[nospecialize] def Gen.projections.gridshift.tiles.Samples.get {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.Samples α)) (x : Int) (y : Int) (sample : Int) (width : Int) (spp : Int) : (Option α) := do
  match self with
  | Gen.projections.gridshift.tiles.Samples.Flat values =>
    let index := (((y * width) + x) * spp) + sample
    Rs.getO values index
  | Gen.projections.gridshift.tiles.Samples.Lazy lazy =>
    let t'3 ← Gen.projections.gridshift.tiles.Geometry.locate (α := α) lazy.geo x y sample
    let (chunk, inside) := t'3
    let t'4 ← (Gen.projections.gridshift.tiles.LazyIfd.load (α := α) lazy chunk).toOption
    let values := t'4
    Rs.getO values inside
  | Gen.projections.gridshift.tiles.Samples.Undecoded =>
    some (Num.infinity : α)

@[nospecialize] def Gen.projections.gridshift.tiles.passes {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → (Except Gen.engine.TransformError T'))) : (Except Gen.engine.TransformError T') := do
  for _ in Rs.rangeI (0 : Int) (Gen.projections.gridshift.tiles.MAX_PASSES (α := α) : Int) do
    let answer := body ()
    let missing := Gen.projections.gridshift.tiles.take_missing (α := α)
    if missing.isEmpty = true then
      return (← answer)
    for (lazy, chunk) in missing do
      let t'1 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.NetworkUnavailable) (Gen.projections.gridshift.tiles.LazyIfd.load (α := α) lazy chunk)
      let values := t'1
      if (Gen.projections.gridshift.tiles.LazyIfd.has_changed (α := α) lazy) = true then
        throw Gen.engine.TransformError.NetworkUnavailable
  throw Gen.engine.TransformError.NetworkUnavailable

@[nospecialize] def Gen.projections.gridshift.tiles.passes_watch {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → (Except Gen.engine.TransformError T'))) : ((Except Gen.engine.TransformError T') × Bool) := Id.run do
  for _ in Rs.rangeI (0 : Int) (Gen.projections.gridshift.tiles.MAX_PASSES (α := α) : Int) do
    let answer := body ()
    let missing := Gen.projections.gridshift.tiles.take_missing (α := α)
    if missing.isEmpty = true then
      return (answer, false)
    let mut changed := false
    for (lazy, chunk) in missing do
      let .ok values := Gen.projections.gridshift.tiles.LazyIfd.load (α := α) lazy chunk
        | return (.error Gen.engine.TransformError.NetworkUnavailable, changed || (Gen.projections.gridshift.tiles.LazyIfd.has_changed (α := α) lazy))
      changed := changed || (Gen.projections.gridshift.tiles.LazyIfd.has_changed (α := α) lazy)
    if changed = true then
      return (.error Gen.engine.TransformError.NetworkUnavailable, true)
  return (.error Gen.engine.TransformError.NetworkUnavailable, false)

end ProjModel

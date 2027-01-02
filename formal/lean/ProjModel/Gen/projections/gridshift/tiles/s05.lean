-- Written by formal/extract from src/projections/gridshift/tiles.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.grid_file.s03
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

@[nospecialize] def Gen.projections.gridshift.tiles.LazyIfd.decode_chunk_written {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) (chunk : Int) : (Except Unit (Array α)) := do
  let t'1 ← Rs.okOr (Rs.getO self.places chunk) ()
  let (offset, count) := t'1
  let t'2 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ count ∧ count ≤ (2 ^ 64 - 1) then Except.ok count else Except.error ())
  let size := t'2
  let t'3 ← (Gen.outside.whole_file (α := α)) self.file
  let whole := t'3
  let t'4 ← (Gen.outside.Decoder.of (α := α)) whole
  let mut decoder := t'4
  let t'7 := Gen.outside.Decoder.seek_to_image (α := α) decoder self.ifd
  match t'7 with
  | .ok t'6 =>
    decoder := t'6
  | .error _ => pure ()
  let t'8 ← Except.mapError (fun (_ : Unit) => ()) (Except.map (fun _ => ()) t'7)
  let t'9 ← Gen.projections.gridshift.tiles.LazyIfd.read_file (α := α) self offset size
  let u_window := t'9
  let t'10 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ chunk ∧ chunk ≤ (2 ^ 32 - 1) then Except.ok chunk else Except.error ())
  let index := t'10
  let t'11 ← Except.mapError (fun (_ : Unit) => ()) (Gen.outside.Decoder.read_chunk (α := α) decoder index)
  let decoded := t'11
  let t'12 ← (Gen.projections.gridshift.geotiff.samples.to_f32 (α := α)) decoded
  let values := t'12
  let (data_w, data_h) := Gen.projections.gridshift.tiles.Geometry.data_dims (α := α) self.geo (Gen.projections.gridshift.tiles.Geometry.plane_tile (α := α) self.geo chunk)
  let t'13 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (data_w * self.geo.chunk_spp)) ()
  let row_len := t'13
  let t'14 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (row_len * data_h)) ()
  let rows_len := t'14
  if ((row_len = (0 : Int)) ∨ ((Int.ofNat values.size) < rows_len)) ∨ ((Int.tmod (Int.ofNat values.size) row_len) ≠ (0 : Int)) then
    throw ()
  let t'15 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (self.geo.tile_w * self.geo.chunk_spp)) ()
  let stride := t'15
  let t'16 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (stride * data_h)) ()
  let mut out := Array.replicate (Int.toNat t'16) (0.0 : α)
  for row in Rs.rangeI (0 : Int) data_h do
    let t'17 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (row * stride)) ()
    let start := t'17
    let t'18 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (start + row_len)) ()
    let end' := t'18
    if end' > (Int.ofNat out.size) then
      throw ()
    for column in Rs.rangeI (0 : Int) row_len do
      out := Rs.setIdx out (start + column) (Rs.idx values ((row * row_len) + column))
  return out

@[nospecialize] def Gen.projections.gridshift.tiles.LazyIfd.load_written {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) (chunk : Int) : (Except Unit ((Array α) × (Gen.projections.gridshift.tiles.LazyIfd α))) := do
  let t'1 ← Rs.okOr (Rs.getO self.tiles chunk) ()
  let cell := t'1
  match (.ok cell : Except Unit _).toOption.getD default with
  | some held =>
    return (held, self)
  | _ =>
    pure ()
  let mut t'2 : (Array α) := default
  match self.reading with
  | Gen.projections.gridshift.tiles.Reading.Raw =>
    let t'4 ← Gen.projections.gridshift.tiles.LazyIfd.read_raw (α := α) self chunk
    t'2 := t'4
  | Gen.projections.gridshift.tiles.Reading.Decoded =>
    let t'6 ← Gen.projections.gridshift.tiles.LazyIfd.read_decoded (α := α) self chunk
    t'2 := t'6
  | Gen.projections.gridshift.tiles.Reading.Coded coded =>
    let t'8 ← Gen.projections.gridshift.tiles.LazyIfd.read_coded (α := α) self chunk coded
    t'2 := t'8
  let values := t'2
  let bytes := (Int.ofNat values.size) * (4 : Int)
  let mut after := self
  let mut file := Gen.projections.gridshift.tiles.LazyIfd.lock (α := α) self
  let t'10 := Gen.grid_file.GridFile.chunk_read (α := α) file
  file := t'10
  after := ({ after with file := file } : (Gen.projections.gridshift.tiles.LazyIfd α))
  if (Gen.grid_file.GridFile.has_changed (α := α) file) = true then
    return (values, after)
  after := ({ after with tiles := Rs.setIdx after.tiles chunk (some values) } : (Gen.projections.gridshift.tiles.LazyIfd α))
  let mut resident : Gen.projections.gridshift.tiles.Resident := (.ok self.resident : Except Unit _).toOption.getD default
  let (t'11, t'12) := Gen.projections.gridshift.tiles.Resident.admit (α := α) resident chunk bytes (Gen.projections.gridshift.tiles.CHUNK_BUDGET (α := α) : Int)
  resident := t'12
  let dropped := t'11
  after := ({ after with resident := resident } : (Gen.projections.gridshift.tiles.LazyIfd α))
  for old in dropped do
    if old < (Int.ofNat after.tiles.size) then
      after := ({ after with tiles := Rs.setIdx after.tiles old none } : (Gen.projections.gridshift.tiles.LazyIfd α))
  return (values, after)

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

@[nospecialize] def Gen.projections.gridshift.tiles.with_tiles_watch_written {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → (Except Gen.engine.TransformError T'))) : ((Except Gen.engine.TransformError T') × Bool) :=
  (let u_outer := Gen.projections.gridshift.tiles.Outer.enter (α := α); ((Gen.projections.gridshift.tiles.passes_watch (α := α)) body : ((Except Gen.engine.TransformError T') × Bool)))

@[nospecialize] def Gen.projections.gridshift.tiles.with_tiles_written {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → (Except Gen.engine.TransformError T'))) : (Except Gen.engine.TransformError T') :=
  (let u_outer := Gen.projections.gridshift.tiles.Outer.enter (α := α); ((Gen.projections.gridshift.tiles.passes (α := α)) body : (Except Gen.engine.TransformError T')))

end ProjModel

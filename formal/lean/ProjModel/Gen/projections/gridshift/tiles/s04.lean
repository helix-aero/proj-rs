-- Written by formal/extract from src/projections/gridshift/tiles.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.grid_file.s03
import ProjModel.Gen.outside
import ProjModel.Gen.projections.gridshift.geotiff.s00
import ProjModel.Gen.projections.gridshift.geotiff.samples.s00
import ProjModel.Gen.projections.gridshift.tiles.s00
import ProjModel.Gen.projections.gridshift.tiles.s01
import ProjModel.Gen.projections.tiff_codec

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.gridshift.tiles.LazyIfd (α : Type) where
  file : (Gen.grid_file.GridFile α)
  geo : Gen.projections.gridshift.tiles.Geometry
  reading : Gen.projections.gridshift.tiles.Reading
  ifd : Int
  bits : Int
  format : Int
  order : Gen.projections.tiff_codec.ByteOrder
  places : (Array (Int × Int))
  tiles : (Array (Option (Array α)))
  resident : Gen.projections.gridshift.tiles.Resident
deriving Inhabited

inductive Gen.projections.gridshift.tiles.Samples (α : Type) where
  | Flat (f0 : (Array α))
  | Lazy (f0 : (Gen.projections.gridshift.tiles.LazyIfd α))
  | Undecoded
deriving Inhabited

def Gen.projections.gridshift.tiles.MISSING {α : Type} [Num α] : (Array ((Gen.projections.gridshift.tiles.LazyIfd α) × Int)) :=
  #[]

def Gen.projections.gridshift.tiles.note_missing {α : Type} [Num α] (lazy : (Gen.projections.gridshift.tiles.LazyIfd α)) (chunk : Int) : Unit := Id.run do
  return ()

def Gen.projections.gridshift.tiles.Samples.get {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.Samples α)) (x : Int) (y : Int) (sample : Int) (width : Int) (spp : Int) : (Option α) := do
  match self with
  | Gen.projections.gridshift.tiles.Samples.Flat values =>
    let t'2 ← Rs.checkedI 0 (2 ^ 64 - 1) (y * width)
    let t'3 ← Rs.checkedI 0 (2 ^ 64 - 1) (y * width)
    let t'4 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'3 + x)
    let t'5 ← Rs.checkedI 0 (2 ^ 64 - 1) (y * width)
    let t'6 ← Rs.checkedI 0 (2 ^ 64 - 1) (y * width)
    let t'7 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'6 + x)
    let t'8 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'7 * spp)
    let t'9 ← Rs.checkedI 0 (2 ^ 64 - 1) (y * width)
    let t'10 ← Rs.checkedI 0 (2 ^ 64 - 1) (y * width)
    let t'11 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'10 + x)
    let t'12 ← Rs.checkedI 0 (2 ^ 64 - 1) (y * width)
    let t'13 ← Rs.checkedI 0 (2 ^ 64 - 1) (y * width)
    let t'14 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'13 + x)
    let t'15 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'14 * spp)
    let t'16 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'15 + sample)
    let index := t'16
    Rs.getO values index
  | Gen.projections.gridshift.tiles.Samples.Lazy lazy =>
    let t'18 ← Gen.projections.gridshift.tiles.Geometry.locate (α := α) lazy.geo x y sample
    let (chunk, inside) := t'18
    let t'19 ← Rs.getO lazy.tiles chunk
    let read : (Option (Option α)) := Option.map (fun (values : (Array α)) => Rs.getO values inside) ((.ok t'19 : Except Unit _).toOption.getD default)
    match read with
    | some value =>
      value
    | none =>
      none
  | Gen.projections.gridshift.tiles.Samples.Undecoded =>
    some (Num.infinity : α)

def Gen.projections.gridshift.tiles.LazyIfd.lock {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) : (Gen.grid_file.GridFile α) :=
  (.ok self.file : Except Unit _).toOption.getD default

def Gen.projections.gridshift.tiles.LazyIfd.release {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) : Unit := Id.run do
  let t'2 := Gen.grid_file.GridFile.release (α := α) (Gen.projections.gridshift.tiles.LazyIfd.lock (α := α) self)
  return ()

def Gen.projections.gridshift.tiles.LazyIfd.read_file {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) (offset : Int) (size : Int) : (Except Unit (Array Int)) := do
  let t'3 := Gen.grid_file.GridFile.read_at (α := α) (Gen.projections.gridshift.tiles.LazyIfd.lock (α := α) self) offset size
  match t'3 with
  | .ok (t'1, t'2) =>
    pure ()
  | .error _ => pure ()
  let t'6 := Gen.grid_file.GridFile.read_at (α := α) (Gen.projections.gridshift.tiles.LazyIfd.lock (α := α) self) offset size
  match t'6 with
  | .ok (t'4, t'5) =>
    pure ()
  | .error _ => pure ()
  let t'7 ← Except.mapError (fun (_ : Gen.outside.IoError) => ()) (Except.map (fun x => x.1) t'6)
  let bytes := t'7
  if (Int.ofNat bytes.size) ≠ size then
    throw ()
  return bytes

def Gen.projections.gridshift.tiles.LazyIfd.chunk_bytes {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) (chunk : Int) : (Except Unit (Array Int)) := do
  let t'1 ← Rs.okOr (Rs.getO self.places chunk) ()
  let (offset, count) := t'1
  let t'2 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ count ∧ count ≤ (2 ^ 64 - 1) then Except.ok count else Except.error ())
  let size := t'2
  Gen.projections.gridshift.tiles.LazyIfd.read_file (α := α) self offset size

opaque Gen.projections.gridshift.tiles.LazyIfd.decode_chunk {α : Type} [Num α] (a0 : (Gen.projections.gridshift.tiles.LazyIfd α)) (a1 : Int) : (Except Unit (Array α))

def Gen.projections.gridshift.tiles.LazyIfd.has_changed {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) : Bool :=
  Gen.grid_file.GridFile.has_changed (α := α) (Gen.projections.gridshift.tiles.LazyIfd.lock (α := α) self)

opaque Gen.projections.gridshift.tiles.LazyIfd.load {α : Type} [Num α] (a0 : (Gen.projections.gridshift.tiles.LazyIfd α)) (a1 : Int) : (Except Unit Unit)

def Gen.projections.gridshift.tiles.LazyIfd.new {α : Type} [Num α] (file : (Gen.grid_file.GridFile α)) (image : Gen.projections.gridshift.tiles.ImageTiles) : (Except Unit (Gen.projections.gridshift.tiles.LazyIfd α)) := do
  let t'1 ← (Gen.projections.gridshift.tiles.chop_single_strip (α := α)) image
  let image'2 := t'1
  let t'3 ← (Gen.projections.gridshift.tiles.Geometry.new (α := α)) image'2.size image'2.tile image'2.layout image'2.spp image'2.storage
  let geo := t'3
  let t'4 ← Gen.projections.gridshift.tiles.Geometry.chunk_count (α := α) geo
  let count := t'4
  if (Int.ofNat image'2.places.size) ≠ count then
    throw ()
  return ({ file := file, geo := geo, reading := image'2.reading, ifd := image'2.ifd, bits := image'2.bits, format := image'2.format, order := image'2.order, places := image'2.places, tiles := (Rs.rangeI (0 : Int) count).map (fun (_ : Int) => none), resident := (default : Gen.projections.gridshift.tiles.Resident) } : (Gen.projections.gridshift.tiles.LazyIfd α))

def Gen.projections.gridshift.tiles.LazyIfd.read_coded {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) (index : Int) (coded : Gen.projections.gridshift.tiles.Coded) : (Except Unit (Array α)) := do
  let t'1 ← Gen.projections.gridshift.tiles.LazyIfd.chunk_bytes (α := α) self index
  let bytes := t'1
  let chunk := ({ len := Gen.projections.gridshift.tiles.Geometry.expected_len (α := α) self.geo (Gen.projections.gridshift.tiles.Geometry.plane_tile (α := α) self.geo index), row_samples := self.geo.tile_w * self.geo.chunk_spp, chunk_spp := self.geo.chunk_spp, bits := self.bits, format := self.format, order := self.order } : Gen.projections.gridshift.tiles.Chunk)
  (Gen.projections.gridshift.tiles.decode_coded (α := α)) bytes coded chunk

def Gen.projections.gridshift.tiles.LazyIfd.read_decoded {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) (chunk : Int) : (Except Unit (Array α)) :=
  ((Gen.projections.gridshift.geotiff.contained (α := α)) (fun (_ : Unit) => Gen.projections.gridshift.tiles.LazyIfd.decode_chunk (α := α) self chunk) : (Except Unit (Array α)))

def Gen.projections.gridshift.tiles.LazyIfd.read_raw {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) (chunk : Int) : (Except Unit (Array α)) := do
  let t'1 ← Gen.projections.gridshift.tiles.LazyIfd.chunk_bytes (α := α) self chunk
  let bytes := t'1
  let t'2 ← (Gen.projections.gridshift.geotiff.samples.raw_samples (α := α)) bytes self.format self.bits self.order
  let values := t'2
  if (Int.ofNat values.size) ≠ (Gen.projections.gridshift.tiles.Geometry.expected_len (α := α) self.geo (Gen.projections.gridshift.tiles.Geometry.plane_tile (α := α) self.geo chunk)) then
    throw ()
  return values

opaque Gen.projections.gridshift.tiles.take_missing {α : Type} [Num α] : (Array ((Gen.projections.gridshift.tiles.LazyIfd α) × Int))

def Gen.projections.gridshift.tiles.passes {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → (Except Gen.engine.TransformError T'))) : (Except Gen.engine.TransformError T') := do
  for _ in Rs.rangeI (0 : Int) (Gen.projections.gridshift.tiles.MAX_PASSES (α := α) : Int) do
    let answer := body ()
    let missing := Gen.projections.gridshift.tiles.take_missing (α := α)
    if missing.isEmpty = true then
      return (← answer)
    for (lazy, chunk) in missing do
      let t'1 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.NetworkUnavailable) (Gen.projections.gridshift.tiles.LazyIfd.load (α := α) lazy chunk)
  throw Gen.engine.TransformError.NetworkUnavailable

def Gen.projections.gridshift.tiles.passes_watch {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → (Except Gen.engine.TransformError T'))) : ((Except Gen.engine.TransformError T') × Bool) := Id.run do
  for _ in Rs.rangeI (0 : Int) (Gen.projections.gridshift.tiles.MAX_PASSES (α := α) : Int) do
    let answer := body ()
    let missing := Gen.projections.gridshift.tiles.take_missing (α := α)
    if missing.isEmpty = true then
      return (answer, false)
    let mut changed := false
    for (lazy, chunk) in missing do
      if (Gen.projections.gridshift.tiles.LazyIfd.load (α := α) lazy chunk).toOption.isNone = true then
        return (.error Gen.engine.TransformError.NetworkUnavailable, false)
      changed := changed || (Gen.projections.gridshift.tiles.LazyIfd.has_changed (α := α) lazy)
    if changed = true then
      return (.error Gen.engine.TransformError.NetworkUnavailable, true)
  return (.error Gen.engine.TransformError.NetworkUnavailable, false)

end ProjModel

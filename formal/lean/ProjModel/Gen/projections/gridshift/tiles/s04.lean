-- Written by formal/extract from src/projections/gridshift/tiles.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_file.s03
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projections.gridshift.geotiff.samples.s01
import ProjModel.Gen.projections.gridshift.tiles.s00
import ProjModel.Gen.projections.gridshift.tiles.s02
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

@[nospecialize] def Gen.projections.gridshift.tiles.LazyIfd.lock {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) : (Gen.grid_file.GridFile α) :=
  (.ok self.file : Except Unit _).toOption.getD default

@[nospecialize] def Gen.projections.gridshift.tiles.LazyIfd.read_file {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) (offset : Int) (size : Int) : (Except Unit (Array Int)) := do
  let t'3 := Gen.grid_file.GridFile.read_at (α := α) (Gen.projections.gridshift.tiles.LazyIfd.lock (α := α) self) offset size
  match t'3 with
  | .ok (t'1, t'2) =>
    pure ()
  | .error _ => pure ()
  let t'4 ← Except.mapError (fun (_ : Gen.outside.IoError) => ()) (Except.map (fun x => x.1) t'3)
  let bytes := t'4
  if (Int.ofNat bytes.size) ≠ size then
    throw ()
  return bytes

@[nospecialize] def Gen.projections.gridshift.tiles.LazyIfd.chunk_bytes {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) (chunk : Int) : (Except Unit (Array Int)) := do
  let t'1 ← Rs.okOr (Rs.getO self.places chunk) ()
  let (offset, count) := t'1
  let t'2 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ count ∧ count ≤ (2 ^ 64 - 1) then Except.ok count else Except.error ())
  let size := t'2
  Gen.projections.gridshift.tiles.LazyIfd.read_file (α := α) self offset size

@[nospecialize] def Gen.projections.gridshift.tiles.LazyIfd.read_coded {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) (index : Int) (coded : Gen.projections.gridshift.tiles.Coded) : (Except Unit (Array α)) := do
  let t'1 ← Gen.projections.gridshift.tiles.LazyIfd.chunk_bytes (α := α) self index
  let bytes := t'1
  let chunk := ({ len := Gen.projections.gridshift.tiles.Geometry.expected_len (α := α) self.geo (Gen.projections.gridshift.tiles.Geometry.plane_tile (α := α) self.geo index), row_samples := self.geo.tile_w * self.geo.chunk_spp, chunk_spp := self.geo.chunk_spp, bits := self.bits, format := self.format, order := self.order } : Gen.projections.gridshift.tiles.Chunk)
  (Gen.projections.gridshift.tiles.decode_coded (α := α)) bytes coded chunk

@[nospecialize] def Gen.projections.gridshift.tiles.LazyIfd.read_raw {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) (chunk : Int) : (Except Unit (Array α)) := do
  let t'1 ← Gen.projections.gridshift.tiles.LazyIfd.chunk_bytes (α := α) self chunk
  let bytes := t'1
  let t'2 ← (Gen.projections.gridshift.geotiff.samples.raw_samples (α := α)) bytes self.format self.bits self.order
  let values := t'2
  if (Int.ofNat values.size) ≠ (Gen.projections.gridshift.tiles.Geometry.expected_len (α := α) self.geo (Gen.projections.gridshift.tiles.Geometry.plane_tile (α := α) self.geo chunk)) then
    throw ()
  return values

@[nospecialize] def Gen.projections.gridshift.tiles.LazyIfd.release {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) : Unit := Id.run do
  let t'2 := Gen.grid_file.GridFile.release (α := α) (Gen.projections.gridshift.tiles.LazyIfd.lock (α := α) self)
  return ()

@[nospecialize] def Gen.projections.gridshift.tiles.LazyIfd.new {α : Type} [Num α] (file : (Gen.grid_file.GridFile α)) (image : Gen.projections.gridshift.tiles.ImageTiles) : (Except Unit (Gen.projections.gridshift.tiles.LazyIfd α)) := do
  let t'1 ← (Gen.projections.gridshift.tiles.chop_single_strip (α := α)) image
  let image'2 := t'1
  let t'3 ← (Gen.projections.gridshift.tiles.Geometry.new (α := α)) image'2.size image'2.tile image'2.layout image'2.spp image'2.storage
  let geo := t'3
  let t'4 ← Gen.projections.gridshift.tiles.Geometry.chunk_count (α := α) geo
  let count := t'4
  if (Int.ofNat image'2.places.size) ≠ count then
    throw ()
  return ({ file := file, geo := geo, reading := image'2.reading, ifd := image'2.ifd, bits := image'2.bits, format := image'2.format, order := image'2.order, places := image'2.places, tiles := (Rs.rangeI (0 : Int) count).map (fun (_ : Int) => none), resident := (default : Gen.projections.gridshift.tiles.Resident) } : (Gen.projections.gridshift.tiles.LazyIfd α))

@[nospecialize] def Gen.projections.gridshift.tiles.KEPT {α : Type} [Num α] : (Array ((Gen.projections.gridshift.tiles.LazyIfd α) × Int × (Array α))) :=
  #[]

@[nospecialize] def Gen.projections.gridshift.tiles.LazyIfd.has_changed {α : Type} [Num α] (self : (Gen.projections.gridshift.tiles.LazyIfd α)) : Bool :=
  Gen.grid_file.GridFile.has_changed (α := α) (Gen.projections.gridshift.tiles.LazyIfd.lock (α := α) self)

@[nospecialize] def Gen.projections.gridshift.tiles.MISSING {α : Type} [Num α] : (Array ((Gen.projections.gridshift.tiles.LazyIfd α) × Int)) :=
  #[]

structure Gen.projections.gridshift.tiles.Outer (α : Type) where
  f0 : (Array ((Gen.projections.gridshift.tiles.LazyIfd α) × Int))
  f1 : (Array ((Gen.projections.gridshift.tiles.LazyIfd α) × Int × (Array α)))
deriving Inhabited

@[noinline, nospecialize] def Gen.projections.gridshift.tiles.Outer.drop.hit {α : Type} [Num α] (a0 : (Gen.projections.gridshift.tiles.Outer α)) : (Gen.projections.gridshift.tiles.Outer α) :=
  dbgTrace "opaque projections::gridshift::tiles::Outer::drop" fun _ => default
@[implemented_by Gen.projections.gridshift.tiles.Outer.drop.hit] opaque Gen.projections.gridshift.tiles.Outer.drop {α : Type} [Num α] (a0 : (Gen.projections.gridshift.tiles.Outer α)) : (Gen.projections.gridshift.tiles.Outer α)

@[noinline, nospecialize] def Gen.projections.gridshift.tiles.Outer.enter.hit {α : Type} [Num α] : (Gen.projections.gridshift.tiles.Outer α) :=
  dbgTrace "opaque projections::gridshift::tiles::Outer::enter" fun _ => default
@[implemented_by Gen.projections.gridshift.tiles.Outer.enter.hit] opaque Gen.projections.gridshift.tiles.Outer.enter {α : Type} [Num α] : (Gen.projections.gridshift.tiles.Outer α)

@[nospecialize] def Gen.projections.gridshift.tiles.keep {α : Type} [Num α] (lazy : (Gen.projections.gridshift.tiles.LazyIfd α)) (chunk : Int) (values : (Array α)) : Unit := Id.run do
  return ()

@[noinline, nospecialize] def Gen.projections.gridshift.tiles.kept.hit {α : Type} [Num α] (a0 : (Gen.projections.gridshift.tiles.LazyIfd α)) (a1 : Int) : (Option (Array α)) :=
  dbgTrace "opaque projections::gridshift::tiles::kept" fun _ => default
@[implemented_by Gen.projections.gridshift.tiles.kept.hit] opaque Gen.projections.gridshift.tiles.kept {α : Type} [Num α] (a0 : (Gen.projections.gridshift.tiles.LazyIfd α)) (a1 : Int) : (Option (Array α))

@[nospecialize] def Gen.projections.gridshift.tiles.note_missing {α : Type} [Num α] (lazy : (Gen.projections.gridshift.tiles.LazyIfd α)) (chunk : Int) : Unit := Id.run do
  return ()

@[nospecialize] def Gen.projections.gridshift.tiles.take_missing {α : Type} [Num α] : (Array ((Gen.projections.gridshift.tiles.LazyIfd α) × Int)) :=
  #[]

end ProjModel

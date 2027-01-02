-- Written by formal/extract from src/projections/gridshift/tiles.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.tiff_codec
import ProjModel.Gen.projections.tiff_codec.predictor

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.gridshift.tiles.Layout where
  | Tiles
  | Strips
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.tiles.Layout.toIdx : Gen.projections.gridshift.tiles.Layout → Int
  | .Tiles => 0
  | .Strips => 1

inductive Gen.projections.gridshift.tiles.Storage where
  | Chunky
  | Separate
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.tiles.Storage.toIdx : Gen.projections.gridshift.tiles.Storage → Int
  | .Chunky => 0
  | .Separate => 1

structure Gen.projections.gridshift.tiles.Geometry where
  width : Int
  height : Int
  tile_w : Int
  tile_h : Int
  shifts : (Option (Int × Int))
  across : Int
  per_plane : Int
  layout : Gen.projections.gridshift.tiles.Layout
  spp : Int
  chunk_spp : Int
  storage : Gen.projections.gridshift.tiles.Storage
deriving Inhabited, Repr, DecidableEq

inductive Gen.projections.gridshift.tiles.Coded where
  | Lzw (f0 : Gen.projections.tiff_codec.predictor.Predictor)
  | PackBits
deriving Inhabited, Repr, DecidableEq

inductive Gen.projections.gridshift.tiles.Reading where
  | Raw
  | Decoded
  | Coded (f0 : Gen.projections.gridshift.tiles.Coded)
deriving Inhabited, Repr, DecidableEq

structure Gen.projections.gridshift.tiles.Resident where
  order : (Array (Int × Int))
  bytes : Int
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.gridshift.tiles.Geometry.locate {α : Type} [Num α] (self : Gen.projections.gridshift.tiles.Geometry) (x : Int) (y : Int) (sample : Int) : (Option (Int × Int)) := do
  if sample ≥ self.spp then
    return (← none)
  let (col, row, in_x, in_y) := match self.shifts with | some (across, down) => (Rs.shr x across, Rs.shr y down, Rs.bitAnd x (self.tile_w - (1 : Int)), Rs.bitAnd y (self.tile_h - (1 : Int))) | none => (let col := Int.tdiv x self.tile_w; let row := Int.tdiv y self.tile_h; (col, row, x - (col * self.tile_w), y - (row * self.tile_h)))
  let t'1 ← Rs.checkedI 0 (2 ^ 64 - 1) (row * self.across)
  let t'2 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'1 + col)
  let tile := t'2
  let t'3 ← Rs.checkedI 0 (2 ^ 64 - 1) (in_y * self.tile_w)
  let t'4 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'3 + in_x)
  let within := t'4
  match self.storage with
  | Gen.projections.gridshift.tiles.Storage.Chunky =>
    let t'6 ← Rs.checkedI 0 (2 ^ 64 - 1) (within * self.spp)
    let t'7 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'6 + sample)
    some (tile, t'7)
  | Gen.projections.gridshift.tiles.Storage.Separate =>
    let t'9 ← Rs.checkedI 0 (2 ^ 64 - 1) (sample * self.per_plane)
    let t'10 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'9 + tile)
    some (t'10, within)

structure Gen.projections.gridshift.tiles.Chunk where
  len : Int
  row_samples : Int
  chunk_spp : Int
  bits : Int
  format : Int
  order : Gen.projections.tiff_codec.ByteOrder
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.gridshift.tiles.Geometry.data_dims {α : Type} [Num α] (self : Gen.projections.gridshift.tiles.Geometry) (tile : Int) : (Int × Int) :=
  (let col := Int.tmod tile self.across; let row := Int.tdiv tile self.across; let width := Rs.imin (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (self.width - (col * self.tile_w)))) self.tile_w; let height := Rs.imin (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (self.height - (row * self.tile_h)))) self.tile_h; (width, height))

@[nospecialize] def Gen.projections.gridshift.tiles.Geometry.expected_len {α : Type} [Num α] (self : Gen.projections.gridshift.tiles.Geometry) (tile : Int) : Int :=
  match self.layout with | Gen.projections.gridshift.tiles.Layout.Tiles => (self.tile_w * self.tile_h) * self.chunk_spp | Gen.projections.gridshift.tiles.Layout.Strips => (let (width, rows) := Gen.projections.gridshift.tiles.Geometry.data_dims (α := α) self tile; (width * rows) * self.chunk_spp)

@[nospecialize] def Gen.projections.gridshift.tiles.Geometry.plane_tile {α : Type} [Num α] (self : Gen.projections.gridshift.tiles.Geometry) (chunk : Int) : Int :=
  Int.tmod chunk self.per_plane

@[nospecialize] def Gen.projections.gridshift.tiles.Geometry.chunk_count {α : Type} [Num α] (self : Gen.projections.gridshift.tiles.Geometry) : (Except Unit Int) :=
  (let planes := match self.storage with | Gen.projections.gridshift.tiles.Storage.Chunky => (1 : Int) | Gen.projections.gridshift.tiles.Storage.Separate => self.spp; Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (self.per_plane * planes)) ())

@[nospecialize] def Gen.projections.gridshift.tiles.Geometry.new {α : Type} [Num α] (size : (Int × Int)) (tile : (Int × Int)) (layout : Gen.projections.gridshift.tiles.Layout) (spp : Int) (storage : Gen.projections.gridshift.tiles.Storage) : (Except Unit Gen.projections.gridshift.tiles.Geometry) := do
  let t'1 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ size.1 ∧ size.1 ≤ (2 ^ 64 - 1) then Except.ok size.1 else Except.error ())
  let width := t'1
  let t'2 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ size.2 ∧ size.2 ≤ (2 ^ 64 - 1) then Except.ok size.2 else Except.error ())
  let height := t'2
  let t'3 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ tile.1 ∧ tile.1 ≤ (2 ^ 64 - 1) then Except.ok tile.1 else Except.error ())
  let tile_w := t'3
  let t'4 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ tile.2 ∧ tile.2 ≤ (2 ^ 64 - 1) then Except.ok tile.2 else Except.error ())
  let tile_h := t'4
  let tile_h'5 := match layout with | Gen.projections.gridshift.tiles.Layout.Tiles => tile_h | Gen.projections.gridshift.tiles.Layout.Strips => Rs.imin tile_h height
  if ((((width = (0 : Int)) ∨ (height = (0 : Int))) ∨ (tile_w = (0 : Int))) ∨ (tile_h'5 = (0 : Int))) ∨ (spp = (0 : Int)) then
    throw ()
  if (layout = Gen.projections.gridshift.tiles.Layout.Strips) ∧ (tile_w ≠ width) then
    throw ()
  let across := Int.tdiv (width + tile_w - 1) tile_w
  let t'6 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (across * (Int.tdiv (height + tile_h'5 - 1) tile_h'5))) ()
  let per_plane := t'6
  let chunk_spp := match storage with | Gen.projections.gridshift.tiles.Storage.Chunky => spp | Gen.projections.gridshift.tiles.Storage.Separate => (1 : Int)
  let t'7 ← Rs.okOr ((Rs.checkedI 0 (2 ^ 64 - 1) (tile_w * tile_h'5)).bind (fun (pixels : Int) => Rs.checkedI 0 (2 ^ 64 - 1) (pixels * chunk_spp))) ()
  let shifts := if ((Rs.isPowerOfTwo tile_w) && (Rs.isPowerOfTwo tile_h'5)) then some (Rs.trailingZeros tile_w, Rs.trailingZeros tile_h'5) else none
  return ({ width := width, height := height, tile_w := tile_w, tile_h := tile_h'5, shifts := shifts, across := across, per_plane := per_plane, layout := layout, spp := spp, chunk_spp := chunk_spp, storage := storage } : Gen.projections.gridshift.tiles.Geometry)

structure Gen.projections.gridshift.tiles.ImageTiles where
  size : (Int × Int)
  tile : (Int × Int)
  spp : Int
  bits : Int
  format : Int
  order : Gen.projections.tiff_codec.ByteOrder
  layout : Gen.projections.gridshift.tiles.Layout
  storage : Gen.projections.gridshift.tiles.Storage
  reading : Gen.projections.gridshift.tiles.Reading
  ifd : Int
  places : (Array (Int × Int))
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.gridshift.tiles.strip_places {α : Type} [Num α] (offset : Int) (count : Int) (strip_bytes : Int) (strips : Int) : (Array (Int × Int)) := Id.run do
  let mut left := count
  let mut at' := offset
  let mut places : (Array (Int × Int)) := #[]
  for _ in Rs.rangeI (0 : Int) strips do
    let bytes := Rs.imin strip_bytes left
    places := places.push (if bytes = (0 : Int) then (0 : Int) else at', bytes)
    at' := at' + bytes
    left := left - bytes
  return places

@[nospecialize] def Gen.projections.gridshift.tiles.chop_single_strip {α : Type} [Num α] (image : Gen.projections.gridshift.tiles.ImageTiles) (file_size : (Option Int)) : (Except Unit Gen.projections.gridshift.tiles.ImageTiles) := do
  if (Int.ofNat image.places.size) ≠ (1 : Int) then
    return image
  let (offset, count) := Rs.idx image.places (0 : Int)
  let single := ((decide (image.layout = Gen.projections.gridshift.tiles.Layout.Strips)) && (decide (image.storage = Gen.projections.gridshift.tiles.Storage.Chunky))) && (match image.reading with | Gen.projections.gridshift.tiles.Reading.Raw => true | _ => false)
  if ¬ (single = true) then
    return image
  let row_bits := (image.size.1 * image.spp) * image.bits
  let row_bytes := Int.tdiv (row_bits + (8 : Int) - 1) (8 : Int)
  if row_bytes = (0 : Int) then
    return image
  let rows := Rs.imax (Int.tdiv (8192 : Int) row_bytes) (1 : Int)
  let strip_bytes := rows * row_bytes
  if rows ≥ image.tile.2 then
    return image
  if (offset + count) ≥ (Rs.shl (1 : Int) (64 : Int)) then
    throw ()
  let strips := Int.tdiv (image.size.2 + rows - 1) rows
  let held := match file_size with | some size => (decide (offset < size)) && (decide ((Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((strips - (1 : Int)) * strip_bytes))) ≤ (size - offset))) | none => false
  if (strips > (1000000 : Int)) ∧ (¬ (held = true)) then
    return image
  let mut out := image
  out := ({ out with places := (Gen.projections.gridshift.tiles.strip_places (α := α)) offset count strip_bytes (Rs.wrapU 32 strips) } : Gen.projections.gridshift.tiles.ImageTiles)
  out := ({ out with tile := (out.tile.1, Rs.wrapU 32 rows) } : Gen.projections.gridshift.tiles.ImageTiles)
  return out

@[nospecialize] def Gen.projections.gridshift.tiles.CHUNK_BUDGET {α : Type} [Num α] : Int :=
  Rs.shl (24 : Int) (20 : Int)

@[nospecialize] def Gen.projections.gridshift.tiles.Resident.admit {α : Type} [Num α] (self : Gen.projections.gridshift.tiles.Resident) (chunk : Int) (bytes : Int) (budget : Int) : ((Array Int) × Gen.projections.gridshift.tiles.Resident) := Id.run do
  let mut self := self
  self := ({ self with order := self.order.push (chunk, bytes) } : Gen.projections.gridshift.tiles.Resident)
  self := ({ self with bytes := self.bytes + bytes } : Gen.projections.gridshift.tiles.Resident)
  let mut dropped : (Array Int) := #[]
  for _ in [0:Rs.loopFuel] do
    if ¬ ((self.bytes > budget) ∧ ((Int.ofNat self.order.size) > (1 : Int))) then break
    let t'1 := Rs.getO self.order 0
    self := ({ self with order := Rs.slice self.order 1 (Int.ofNat self.order.size) } : Gen.projections.gridshift.tiles.Resident)
    let some (old, size) := t'1
      | break
    self := ({ self with bytes := self.bytes - size } : Gen.projections.gridshift.tiles.Resident)
    dropped := dropped.push old
  return (dropped, self)

@[nospecialize] def Gen.projections.gridshift.tiles.MAX_PASSES {α : Type} [Num α] : Int :=
  (16 : Int)

@[nospecialize] def Gen.projections.gridshift.tiles.STRIP_SIZE_DEFAULT {α : Type} [Num α] : Int :=
  (8192 : Int)

@[nospecialize] def Gen.projections.gridshift.tiles.UNCHECKED_STRIPS {α : Type} [Num α] : Int :=
  (1000000 : Int)

@[nospecialize] def Gen.projections.gridshift.tiles.chop_single_strip_written {α : Type} [Num α] (image : Gen.projections.gridshift.tiles.ImageTiles) (file_size : (Option Int)) : (Except Unit Gen.projections.gridshift.tiles.ImageTiles) := do
  let mut image := image
  if (Int.ofNat image.places.size) ≠ (1 : Int) then
    return image
  let (offset, count) := Rs.idx image.places (0 : Int)
  let single := ((decide (image.layout = Gen.projections.gridshift.tiles.Layout.Strips)) && (decide (image.storage = Gen.projections.gridshift.tiles.Storage.Chunky))) && (match image.reading with | Gen.projections.gridshift.tiles.Reading.Raw => true | _ => false)
  if ¬ (single = true) then
    return image
  let t'1 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ image.spp ∧ image.spp ≤ (2 ^ 64 - 1) then Except.ok image.spp else Except.error ())
  let t'2 ← Rs.okOr ((Rs.checkedI 0 (2 ^ 64 - 1) (image.size.1 * t'1)).bind (fun (samples : Int) => Rs.checkedI 0 (2 ^ 64 - 1) (samples * image.bits))) ()
  let row_bits := t'2
  let row_bytes := Int.tdiv (row_bits + (8 : Int) - 1) (8 : Int)
  if row_bytes = (0 : Int) then
    return image
  let rows := Rs.imax (Int.tdiv (Gen.projections.gridshift.tiles.STRIP_SIZE_DEFAULT (α := α) : Int) row_bytes) (1 : Int)
  let strip_bytes := rows * row_bytes
  let t'3 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ rows ∧ rows ≤ (2 ^ 32 - 1) then Except.ok rows else Except.error ())
  let rows'4 := t'3
  if rows'4 ≥ image.tile.2 then
    return image
  let t'5 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (offset + count)) ()
  let strips := Int.tdiv (image.size.2 + rows'4 - 1) rows'4
  let held := (Option.map (fun (size : Int) => (decide (offset < size)) && (decide ((Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((strips - (1 : Int)) * strip_bytes))) ≤ (size - offset)))) file_size).getD false
  if (strips > (Gen.projections.gridshift.tiles.UNCHECKED_STRIPS (α := α) : Int)) ∧ (¬ (held = true)) then
    return image
  let mut out := image
  out := ({ out with places := (Gen.projections.gridshift.tiles.strip_places (α := α)) offset count strip_bytes strips } : Gen.projections.gridshift.tiles.ImageTiles)
  out := ({ out with tile := (out.tile.1, rows'4) } : Gen.projections.gridshift.tiles.ImageTiles)
  return out

end ProjModel

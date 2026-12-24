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

def Gen.projections.gridshift.tiles.Geometry.locate {α : Type} [Num α] (self : Gen.projections.gridshift.tiles.Geometry) (x : Int) (y : Int) (sample : Int) : (Option (Int × Int)) := do
  if sample ≥ self.spp then
    return (← none)
  let (col, row, in_x, in_y) := match self.shifts with | some (across, down) => (Rs.shr x across, Rs.shr y down, Rs.bitAnd x (self.tile_w - (1 : Int)), Rs.bitAnd y (self.tile_h - (1 : Int))) | none => (let col := Int.tdiv x self.tile_w; let row := Int.tdiv y self.tile_h; (col, row, x - (col * self.tile_w), y - (row * self.tile_h)))
  let t'1 ← Rs.checkedI 0 (2 ^ 64 - 1) (row * self.across)
  let t'2 ← Rs.checkedI 0 (2 ^ 64 - 1) (row * self.across)
  let t'3 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'2 + col)
  let tile := t'3
  let t'4 ← Rs.checkedI 0 (2 ^ 64 - 1) (in_y * self.tile_w)
  let t'5 ← Rs.checkedI 0 (2 ^ 64 - 1) (in_y * self.tile_w)
  let t'6 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'5 + in_x)
  let within := t'6
  match self.storage with
  | Gen.projections.gridshift.tiles.Storage.Chunky =>
    let t'8 ← Rs.checkedI 0 (2 ^ 64 - 1) (within * self.spp)
    let t'9 ← Rs.checkedI 0 (2 ^ 64 - 1) (within * self.spp)
    let t'10 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'9 + sample)
    some (tile, t'10)
  | Gen.projections.gridshift.tiles.Storage.Separate =>
    let t'12 ← Rs.checkedI 0 (2 ^ 64 - 1) (sample * self.per_plane)
    let t'13 ← Rs.checkedI 0 (2 ^ 64 - 1) (sample * self.per_plane)
    let t'14 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'13 + tile)
    some (t'14, within)

def Gen.projections.gridshift.tiles.CHUNK_BUDGET {α : Type} [Num α] : Int :=
  Rs.shl (24 : Int) (20 : Int)

structure Gen.projections.gridshift.tiles.Chunk where
  len : Int
  row_samples : Int
  chunk_spp : Int
  bits : Int
  format : Int
  order : Gen.projections.tiff_codec.ByteOrder
deriving Inhabited, Repr, DecidableEq

def Gen.projections.gridshift.tiles.Geometry.chunk_count {α : Type} [Num α] (self : Gen.projections.gridshift.tiles.Geometry) : (Except Unit Int) :=
  (let planes := match self.storage with | Gen.projections.gridshift.tiles.Storage.Chunky => (1 : Int) | Gen.projections.gridshift.tiles.Storage.Separate => self.spp; Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (self.per_plane * planes)) ())

def Gen.projections.gridshift.tiles.Geometry.data_dims {α : Type} [Num α] (self : Gen.projections.gridshift.tiles.Geometry) (tile : Int) : (Int × Int) :=
  (let col := Int.tmod tile self.across; let row := Int.tdiv tile self.across; let width := Rs.imin (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (self.width - (col * self.tile_w)))) self.tile_w; let height := Rs.imin (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (self.height - (row * self.tile_h)))) self.tile_h; (width, height))

def Gen.projections.gridshift.tiles.Geometry.expected_len {α : Type} [Num α] (self : Gen.projections.gridshift.tiles.Geometry) (tile : Int) : Int :=
  match self.layout with | Gen.projections.gridshift.tiles.Layout.Tiles => (self.tile_w * self.tile_h) * self.chunk_spp | Gen.projections.gridshift.tiles.Layout.Strips => (let (width, rows) := Gen.projections.gridshift.tiles.Geometry.data_dims (α := α) self tile; (width * rows) * self.chunk_spp)

opaque Gen.projections.gridshift.tiles.Geometry.new {α : Type} [Num α] (a0 : (Int × Int)) (a1 : (Int × Int)) (a2 : Gen.projections.gridshift.tiles.Layout) (a3 : Int) (a4 : Gen.projections.gridshift.tiles.Storage) : (Except Unit Gen.projections.gridshift.tiles.Geometry)

def Gen.projections.gridshift.tiles.Geometry.plane_tile {α : Type} [Num α] (self : Gen.projections.gridshift.tiles.Geometry) (chunk : Int) : Int :=
  Int.tmod chunk self.per_plane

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

opaque Gen.projections.gridshift.tiles.chop_single_strip {α : Type} [Num α] (a0 : Gen.projections.gridshift.tiles.ImageTiles) : (Except Unit Gen.projections.gridshift.tiles.ImageTiles)

def Gen.projections.gridshift.tiles.MAX_PASSES {α : Type} [Num α] : Int :=
  (16 : Int)

def Gen.projections.gridshift.tiles.Resident.admit {α : Type} [Num α] (self : Gen.projections.gridshift.tiles.Resident) (chunk : Int) (bytes : Int) (budget : Int) : ((Array Int) × Gen.projections.gridshift.tiles.Resident) := Id.run do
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

def Gen.projections.gridshift.tiles.STRIP_SIZE_DEFAULT {α : Type} [Num α] : Int :=
  (8192 : Int)

end ProjModel

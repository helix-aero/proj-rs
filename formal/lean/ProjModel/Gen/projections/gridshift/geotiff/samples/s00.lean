-- Written by formal/extract from src/projections/gridshift/geotiff/samples.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.tiff_codec

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.f32_from_f64 {α : Type} [Num α] (value : α) : α :=
  Num.toF32 value

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.f32_from_i32 {α : Type} [Num α] (value : Int) : α :=
  Num.toF32 (Num.ofInt value : α)

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.f32_from_piece {α : Type} [Num α] (piece : (Array Int)) (order : Gen.projections.tiff_codec.ByteOrder) : (Option α) := Id.run do
  if (Int.ofNat piece.size) ≠ (4 : Int) then
    return none
  return some (if order = Gen.projections.tiff_codec.ByteOrder.Big then (Num.ofBits32 (Rs.leInt piece.reverse) : α) else (Num.ofBits32 (Rs.leInt piece) : α))

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.f32_from_u32 {α : Type} [Num α] (value : Int) : α :=
  Num.toF32 (Num.ofInt value : α)

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.f64_from_piece {α : Type} [Num α] (piece : (Array Int)) (order : Gen.projections.tiff_codec.ByteOrder) : (Option α) := Id.run do
  if (Int.ofNat piece.size) ≠ (8 : Int) then
    return none
  return some (if order = Gen.projections.tiff_codec.ByteOrder.Big then (Num.ofBits (Rs.leInt piece.reverse) : α) else (Num.ofBits (Rs.leInt piece) : α))

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.i16_from_piece {α : Type} [Num α] (piece : (Array Int)) (order : Gen.projections.tiff_codec.ByteOrder) : (Option Int) := Id.run do
  if (Int.ofNat piece.size) ≠ (2 : Int) then
    return none
  return some (if order = Gen.projections.tiff_codec.ByteOrder.Big then (Rs.wrapI 16 (Rs.leInt piece.reverse)) else (Rs.wrapI 16 (Rs.leInt piece)))

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.i32_from_piece {α : Type} [Num α] (piece : (Array Int)) (order : Gen.projections.tiff_codec.ByteOrder) : (Option Int) := Id.run do
  if (Int.ofNat piece.size) ≠ (4 : Int) then
    return none
  return some (if order = Gen.projections.tiff_codec.ByteOrder.Big then (Rs.wrapI 32 (Rs.leInt piece.reverse)) else (Rs.wrapI 32 (Rs.leInt piece)))

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.u16_from_piece {α : Type} [Num α] (piece : (Array Int)) (order : Gen.projections.tiff_codec.ByteOrder) : (Option Int) := Id.run do
  if (Int.ofNat piece.size) ≠ (2 : Int) then
    return none
  return some (if order = Gen.projections.tiff_codec.ByteOrder.Big then (Rs.leInt piece.reverse) else (Rs.leInt piece))

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.u32_from_piece {α : Type} [Num α] (piece : (Array Int)) (order : Gen.projections.tiff_codec.ByteOrder) : (Option Int) := Id.run do
  if (Int.ofNat piece.size) ≠ (4 : Int) then
    return none
  return some (if order = Gen.projections.tiff_codec.ByteOrder.Big then (Rs.leInt piece.reverse) else (Rs.leInt piece))

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.word {α : Type} [Num α] {T' : Type} [Inhabited T'] (from_piece : ((Array Int) → Gen.projections.tiff_codec.ByteOrder → (Option T'))) (piece : (Array Int)) (order : Gen.projections.tiff_codec.ByteOrder) : (Except Unit T') :=
  Rs.okOr (from_piece piece order) ()

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.raw_samples_written {α : Type} [Num α] (bytes : (Array Int)) (format : Int) (bits : Int) (order : Gen.projections.tiff_codec.ByteOrder) : (Except Unit (Array α)) := do
  let t'1 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ (Int.tdiv bits (8 : Int)) ∧ (Int.tdiv bits (8 : Int)) ≤ (2 ^ 64 - 1) then Except.ok (Int.tdiv bits (8 : Int)) else Except.error ())
  let size := t'1
  if (size = (0 : Int)) ∨ (¬ ((decide (Int.emod (Int.ofNat bytes.size) size = 0)) = true)) then
    throw ()
  let mut out : (Array α) := #[]
  for piece in Rs.chunksA bytes size do
    let mut t'2 : α := default
    match (format, bits) with
    | (1, 16) =>
      let t'3 ← ((Gen.projections.gridshift.geotiff.samples.word (α := α)) (Gen.projections.gridshift.geotiff.samples.u16_from_piece (α := α)) piece order : (Except Unit Int))
      t'2 := Num.toF32 (Num.ofInt t'3 : α)
    | (2, 16) =>
      let t'4 ← ((Gen.projections.gridshift.geotiff.samples.word (α := α)) (Gen.projections.gridshift.geotiff.samples.i16_from_piece (α := α)) piece order : (Except Unit Int))
      t'2 := Num.toF32 (Num.ofInt t'4 : α)
    | (1, 32) =>
      let t'5 ← ((Gen.projections.gridshift.geotiff.samples.word (α := α)) (Gen.projections.gridshift.geotiff.samples.u32_from_piece (α := α)) piece order : (Except Unit Int))
      t'2 := (Gen.projections.gridshift.geotiff.samples.f32_from_u32 (α := α)) t'5
    | (2, 32) =>
      let t'6 ← ((Gen.projections.gridshift.geotiff.samples.word (α := α)) (Gen.projections.gridshift.geotiff.samples.i32_from_piece (α := α)) piece order : (Except Unit Int))
      t'2 := (Gen.projections.gridshift.geotiff.samples.f32_from_i32 (α := α)) t'6
    | (3, 32) =>
      let t'7 ← ((Gen.projections.gridshift.geotiff.samples.word (α := α)) (Gen.projections.gridshift.geotiff.samples.f32_from_piece (α := α)) piece order : (Except Unit α))
      t'2 := t'7
    | (3, 64) =>
      let t'8 ← ((Gen.projections.gridshift.geotiff.samples.word (α := α)) (Gen.projections.gridshift.geotiff.samples.f64_from_piece (α := α)) piece order : (Except Unit α))
      t'2 := (Gen.projections.gridshift.geotiff.samples.f32_from_f64 (α := α)) t'8
    | _ =>
      throw ()
    let value := t'2
    out := out.push value
  return out

end ProjModel

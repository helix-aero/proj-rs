-- Written by formal/extract from src/projections/tiff_codec/predictor.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.tiff_codec

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.projections.tiff_codec.predictor.Predictor where
  | Plain
  | Horizontal
  | Float
deriving Inhabited, Repr, DecidableEq
def Gen.projections.tiff_codec.predictor.Predictor.toIdx : Gen.projections.tiff_codec.predictor.Predictor → Int
  | .Plain => 0
  | .Horizontal => 1
  | .Float => 2

@[nospecialize] def Gen.projections.tiff_codec.predictor.undo_float {α : Type} [Num α] (row : (Array Int)) (stride : Int) (size : Int) (order : Gen.projections.tiff_codec.ByteOrder) : (Except Unit (Array Int)) := do
  let mut row := row
  if (size = (0 : Int)) ∨ (¬ ((decide (Int.emod (Int.ofNat row.size) size = 0)) = true)) then
    throw ()
  for index in Rs.rangeI stride (Int.ofNat row.size) do
    row := Rs.setIdx row index (Rs.wrapU 8 ((Rs.idx row index) + (Rs.idx row (index - stride))))
  let words := Int.tdiv (Int.ofNat row.size) size
  let planes := row
  for index in Rs.rangeI (0 : Int) words do
    for byte in Rs.rangeI (0 : Int) size do
      let plane := match order with | Gen.projections.tiff_codec.ByteOrder.Little => (size - (1 : Int)) - byte | Gen.projections.tiff_codec.ByteOrder.Big => byte
      row := Rs.setIdx row ((index * size) + byte) (Rs.idx planes ((plane * words) + index))
  return row

@[nospecialize] def Gen.projections.tiff_codec.predictor.put {α : Type} [Num α] (bytes : (Array Int)) (value : Int) (order : Gen.projections.tiff_codec.ByteOrder) : (Array Int) := Id.run do
  let mut bytes := bytes
  let len := Int.ofNat bytes.size
  for index in Rs.rangeI (0 : Int) len do
    let shift := match order with | Gen.projections.tiff_codec.ByteOrder.Little => (8 : Int) * index | Gen.projections.tiff_codec.ByteOrder.Big => (8 : Int) * ((len - (1 : Int)) - index)
    bytes := Rs.setIdx bytes index ((if 0 ≤ (Rs.bitAnd (Rs.shr value shift) (255 : Int)) ∧ (Rs.bitAnd (Rs.shr value shift) (255 : Int)) ≤ (2 ^ 8 - 1) then Except.ok (Rs.bitAnd (Rs.shr value shift) (255 : Int)) else Except.error ()).toOption.getD default)
  return bytes

@[nospecialize] def Gen.projections.tiff_codec.predictor.word {α : Type} [Num α] (bytes : (Array Int)) (order : Gen.projections.tiff_codec.ByteOrder) : Int :=
  match order with | Gen.projections.tiff_codec.ByteOrder.Little => bytes.reverse.foldl (fun (acc : Int) (byte : Int) => Rs.bitOr (Rs.shl acc (8 : Int)) byte) (0 : Int) | Gen.projections.tiff_codec.ByteOrder.Big => bytes.foldl (fun (acc : Int) (byte : Int) => Rs.bitOr (Rs.shl acc (8 : Int)) byte) (0 : Int)

@[nospecialize] def Gen.projections.tiff_codec.predictor.undo_horizontal {α : Type} [Num α] (row : (Array Int)) (stride : Int) (size : Int) (order : Gen.projections.tiff_codec.ByteOrder) : (Except Unit (Array Int)) := do
  let mut row := row
  if (¬ ((decide ((size = (2 : Int)) ∨ (size = (4 : Int)))) = true)) ∨ (¬ ((decide (Int.emod (Int.ofNat row.size) size = 0)) = true)) then
    throw ()
  let mask := if size = (4 : Int) then ((2 ^ 32 - 1) : Int) else ((Rs.shl (1 : Int) ((8 : Int) * size)) - (1 : Int))
  let count := Int.tdiv (Int.ofNat row.size) size
  for index in Rs.rangeI stride count do
    let before := (Gen.projections.tiff_codec.predictor.word (α := α)) (Rs.slice (Rs.slice row ((index - stride) * size) (Int.ofNat row.size)) (0 : Int) size) order
    let current := (Gen.projections.tiff_codec.predictor.word (α := α)) (Rs.slice (Rs.slice row (index * size) (Int.ofNat row.size)) (0 : Int) size) order
    let sum := Rs.bitAnd (Rs.wrapU 32 (current + before)) mask
    let t'2 := Gen.projections.tiff_codec.predictor.put (α := α) (Rs.slice (Rs.slice row (index * size) (Int.ofNat row.size)) (0 : Int) size) sum order
    row := Rs.blit row (index * size) (Rs.blit (Rs.slice row (index * size) (Int.ofNat row.size)) 0 t'2)
  return row

@[nospecialize] def Gen.projections.tiff_codec.predictor.undo_predictor {α : Type} [Num α] (out : (Array Int)) (row_bytes : Int) (stride : Int) (bits : Int) (predictor : Gen.projections.tiff_codec.predictor.Predictor) (order : Gen.projections.tiff_codec.ByteOrder) : (Except Unit (Array Int)) := do
  let mut out := out
  if predictor = Gen.projections.tiff_codec.predictor.Predictor.Plain then
    return out
  if ((row_bytes = (0 : Int)) ∨ (¬ ((decide (Int.emod (Int.ofNat out.size) row_bytes = 0)) = true))) ∨ (stride = (0 : Int)) then
    throw ()
  let t'1 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ (Int.tdiv bits (8 : Int)) ∧ (Int.tdiv bits (8 : Int)) ≤ (2 ^ 64 - 1) then Except.ok (Int.tdiv bits (8 : Int)) else Except.error ())
  let size := t'1
  match predictor with
  | Gen.projections.tiff_codec.predictor.Predictor.Plain =>
    return out
  | Gen.projections.tiff_codec.predictor.Predictor.Horizontal =>
    for index in Rs.rangeI (0 : Int) (Int.tdiv (Int.ofNat out.size) row_bytes) do
      let from' := index * row_bytes
      let mut row := Rs.slice out from' (from' + row_bytes)
      let t'5 ← Gen.projections.tiff_codec.predictor.undo_horizontal (α := α) row stride size order
      row := t'5
      out := Rs.blit out from' row
    return out
  | Gen.projections.tiff_codec.predictor.Predictor.Float =>
    for index in Rs.rangeI (0 : Int) (Int.tdiv (Int.ofNat out.size) row_bytes) do
      let from' := index * row_bytes
      let mut row := Rs.slice out from' (from' + row_bytes)
      let t'8 ← Gen.projections.tiff_codec.predictor.undo_float (α := α) row stride size order
      row := t'8
      out := Rs.blit out from' row
    return out

end ProjModel

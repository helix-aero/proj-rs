-- Written by formal/extract from src/projections/tiff_codec/predictor.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.projections.tiff_codec

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.tiff_codec.predictor

inductive Predictor where
  | Plain
  | Horizontal
  | Float
deriving Inhabited, Repr, DecidableEq
def Predictor.toIdx : Predictor → Int
  | .Plain => 0
  | .Horizontal => 1
  | .Float => 2

def put {α : Type} [Num α] (bytes : (Array Int)) (value : Int) (order : Gen.projections.tiff_codec.ByteOrder) : (Array Int) := Id.run do
  let mut bytes := bytes
  let len := Int.ofNat bytes.size
  for index in Rs.rangeI (0 : Int) len do
    let shift := match order with | Gen.projections.tiff_codec.ByteOrder.Little => (8 : Int) * index | Gen.projections.tiff_codec.ByteOrder.Big => (8 : Int) * ((len - (1 : Int)) - index)
    bytes := Rs.setIdx bytes index ((if 0 ≤ (Rs.bitAnd (Rs.shr value shift) (255 : Int)) ∧ (Rs.bitAnd (Rs.shr value shift) (255 : Int)) ≤ (2 ^ 8 - 1) then Except.ok (Rs.bitAnd (Rs.shr value shift) (255 : Int)) else Except.error ()).toOption.getD default)
  return bytes

def undo_float {α : Type} [Num α] (row : (Array Int)) (stride : Int) (size : Int) (order : Gen.projections.tiff_codec.ByteOrder) : (Except Unit (Array Int)) := do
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

def word {α : Type} [Num α] (bytes : (Array Int)) (order : Gen.projections.tiff_codec.ByteOrder) : Int :=
  match order with | Gen.projections.tiff_codec.ByteOrder.Little => bytes.reverse.foldl (fun (acc : Int) (byte : Int) => Rs.bitOr (Rs.shl acc (8 : Int)) byte) (0 : Int) | Gen.projections.tiff_codec.ByteOrder.Big => bytes.foldl (fun (acc : Int) (byte : Int) => Rs.bitOr (Rs.shl acc (8 : Int)) byte) (0 : Int)

end Gen.projections.tiff_codec.predictor

end ProjModel

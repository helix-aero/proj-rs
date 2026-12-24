-- Written by formal/extract from src/iso19111/suggest.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.iso19111.alternatives

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.suggest

inductive AxisOrder where
  | LatitudeFirst
  | LongitudeFirst
deriving Inhabited, Repr, DecidableEq
def AxisOrder.toIdx : AxisOrder → Int
  | .LatitudeFirst => 0
  | .LongitudeFirst => 1

structure Prepared (α : Type) where
  index : Int
  bounds : (Gen.iso19111.alternatives.Bounds α)
  pseudo_area : α
  accuracy : α
  offshore : Bool
  unknown_area : Bool
  priority : Bool
deriving Inhabited

def inside {α : Type} [Num α] (bounds : (Gen.iso19111.alternatives.Bounds α)) (x : α) (y : α) : Bool :=
  (((decide (x ≥ bounds.min_x)) && (decide (x ≤ bounds.max_x))) && (decide (y ≥ bounds.min_y))) && (decide (y ≤ bounds.max_y))

def normalize_longitude {α : Type} [Num α] (x : α) : α := Id.run do
  let mut x := x
  if x > (180.0 : α) then
    x := x - (360.0 : α)
    if x > (180.0 : α) then
      x := (Num.rem (x + (180.0 : α)) (360.0 : α)) - (180.0 : α)
  else
    if x < (-180.0 : α) then
      x := x + (360.0 : α)
      if x < (-180.0 : α) then
        x := (Rs.remEuclid (x + (180.0 : α)) (360.0 : α)) - (180.0 : α)
  return x

def priority_operation {α : Type} [Num α] (name : String) : Bool :=
  (((((Rs.contains name (Rs.pStr "NAD83 to NAD83(HARN) (47)")) || (Rs.contains name (Rs.pStr "NAD83 to NAD83(HARN) (48)"))) || (Rs.contains name (Rs.pStr "NAD83 to NAD83(HARN) (49)"))) || (Rs.contains name (Rs.pStr "NAD83 to NAD83(HARN) (50)"))) || (Rs.contains name (Rs.pStr "GDA94 to WGS 84 (1)"))) || (Rs.contains name (Rs.pStr "GDA2020 to WGS 84 (2)"))

end Gen.iso19111.suggest

end ProjModel

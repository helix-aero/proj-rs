-- Written by formal/extract from src/iso19111/suggest.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.suggest.priority_operation {α : Type} [Num α] (name : String) : Bool :=
  (((((Rs.contains name (Rs.pStr "NAD83 to NAD83(HARN) (47)")) || (Rs.contains name (Rs.pStr "NAD83 to NAD83(HARN) (48)"))) || (Rs.contains name (Rs.pStr "NAD83 to NAD83(HARN) (49)"))) || (Rs.contains name (Rs.pStr "NAD83 to NAD83(HARN) (50)"))) || (Rs.contains name (Rs.pStr "GDA94 to WGS 84 (1)"))) || (Rs.contains name (Rs.pStr "GDA2020 to WGS 84 (2)"))

inductive Gen.iso19111.suggest.AxisOrder where
  | LatitudeFirst
  | LongitudeFirst
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.suggest.AxisOrder.toIdx : Gen.iso19111.suggest.AxisOrder → Int
  | .LatitudeFirst => 0
  | .LongitudeFirst => 1

@[nospecialize] def Gen.iso19111.suggest.normalize_longitude {α : Type} [Num α] (x : α) : α := Id.run do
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

end ProjModel

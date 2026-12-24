-- Written by formal/extract from src/iso19111/json_read.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.json_read

def AXIS_DIRECTIONS {α : Type} [Num α] : (Array String) :=
  #["north", "northNorthEast", "northEast", "eastNorthEast", "east", "eastSouthEast",
    "southEast", "southSouthEast", "south", "southSouthWest", "southWest", "westSouthWest",
    "west", "westNorthWest", "northWest", "northNorthWest", "up", "down",
    "geocentricX", "geocentricY", "geocentricZ", "columnPositive", "columnNegative", "rowPositive",
    "rowNegative", "displayRight", "displayLeft", "displayUp", "displayDown", "forward",
    "aft", "port", "starboard", "clockwise", "counterClockwise", "towards",
    "awayFrom", "future", "past", "unspecified"]

inductive Motion where
  | Stationary
  | Point
deriving Inhabited, Repr, DecidableEq
def Motion.toIdx : Motion → Int
  | .Stationary => 0
  | .Point => 1

def is_integral {α : Type} [Num α] (number : α) : Bool :=
  ((decide (Num.eq (number - Num.trunc number) (0.0 : α))) && (decide (number ≥ (Num.ofInt ((-(2 ^ 31)) : Int) : α)))) && (decide (number ≤ (Num.ofInt ((2 ^ 31 - 1) : Int) : α)))

end Gen.iso19111.json_read

end ProjModel

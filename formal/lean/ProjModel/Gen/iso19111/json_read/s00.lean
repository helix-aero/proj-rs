-- Written by formal/extract from src/iso19111/json_read.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs_text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.json_read.Motion where
  | Stationary
  | Point
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.json_read.Motion.toIdx : Gen.iso19111.json_read.Motion → Int
  | .Stationary => 0
  | .Point => 1

@[nospecialize] def Gen.iso19111.json_read.AXIS_DIRECTIONS {α : Type} [Num α] : (Array String) :=
  #["north", "northNorthEast", "northEast", "eastNorthEast", "east", "eastSouthEast",
    "southEast", "southSouthEast", "south", "southSouthWest", "southWest", "westSouthWest",
    "west", "westNorthWest", "northWest", "northNorthWest", "up", "down",
    "geocentricX", "geocentricY", "geocentricZ", "columnPositive", "columnNegative", "rowPositive",
    "rowNegative", "displayRight", "displayLeft", "displayUp", "displayDown", "forward",
    "aft", "port", "starboard", "clockwise", "counterClockwise", "towards",
    "awayFrom", "future", "past", "unspecified"]

@[nospecialize] def Gen.iso19111.json_read.is_integral {α : Type} [Num α] (number : α) : Bool :=
  ((decide (Num.eq (number - Num.trunc number) (0.0 : α))) && (decide (number ≥ (Num.ofInt ((-(2 ^ 31)) : Int) : α)))) && (decide (number ≤ (Num.ofInt ((2 ^ 31 - 1) : Int) : α)))

@[nospecialize] def Gen.iso19111.json_read.contains {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (key : String) : Bool :=
  (Gen.crs_text.Object.get (α := α) object key).isSome

end ProjModel

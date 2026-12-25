-- Written by formal/extract from src/iso19111/alternatives.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.alternatives.BestPolicy where
  | Warn
  | Error
  | Discard
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.alternatives.BestPolicy.toIdx : Gen.iso19111.alternatives.BestPolicy → Int
  | .Warn => 0
  | .Error => 1
  | .Discard => 2

inductive Gen.iso19111.alternatives.FirstAxis where
  | LatitudeOrNorthing
  | Other
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.alternatives.FirstAxis.toIdx : Gen.iso19111.alternatives.FirstAxis → Int
  | .LatitudeOrNorthing => 0
  | .Other => 1

structure Gen.iso19111.alternatives.Bounds (α : Type) where
  min_x : α
  min_y : α
  max_x : α
  max_y : α
deriving Inhabited

inductive Gen.iso19111.alternatives.LogLevel where
  | Error
  | Debug
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.alternatives.LogLevel.toIdx : Gen.iso19111.alternatives.LogLevel → Int
  | .Error => 0
  | .Debug => 1

structure Gen.iso19111.alternatives.LogLine where
  level : Gen.iso19111.alternatives.LogLevel
  text : String
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.alternatives.NO_CURRENT {α : Type} [Num α] : Int :=
  ((2 ^ 64 - 1) : Int)

structure Gen.iso19111.alternatives.DegreeOrder where
  lon_lat : Bool
  lat_lon : Bool
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.alternatives.remainder_longitude {α : Type} [Num α] (x : α) : α :=
  (Num.rem (x + (180.0 : α)) (360.0 : α)) - (180.0 : α)

@[nospecialize] def Gen.iso19111.alternatives.normalize_longitude {α : Type} [Num α] (x : α) : α := Id.run do
  let mut x := x
  if x > (180.0 : α) then
    x := x - (360.0 : α)
    if x > (180.0 : α) then
      x := (Gen.iso19111.alternatives.remainder_longitude (α := α)) x
  else
    if x < (-180.0 : α) then
      x := x + (360.0 : α)
      if x < (-180.0 : α) then
        x := (Gen.iso19111.alternatives.remainder_longitude (α := α)) x
  return x

@[nospecialize] def Gen.iso19111.alternatives.inside {α : Type} [Num α] (bounds : (Gen.iso19111.alternatives.Bounds α)) (x : α) (y : α) : Bool :=
  (((decide (x ≥ bounds.min_x)) && (decide (x ≤ bounds.max_x))) && (decide (y ≥ bounds.min_y))) && (decide (y ≤ bounds.max_y))

inductive Gen.iso19111.alternatives.Instantiability where
  | Any
  | InstantiableOnly
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.alternatives.Instantiability.toIdx : Gen.iso19111.alternatives.Instantiability → Int
  | .Any => 0
  | .InstantiableOnly => 1

@[nospecialize] def Gen.iso19111.alternatives.LogLine.debug {α : Type} [Num α] (text : String) : Gen.iso19111.alternatives.LogLine :=
  ({ level := Gen.iso19111.alternatives.LogLevel.Debug, text := text } : Gen.iso19111.alternatives.LogLine)

@[nospecialize] def Gen.iso19111.alternatives.NO_INVERSE_OPERATION {α : Type} [Num α] : String :=
  "No inverse operation"

@[nospecialize] def Gen.iso19111.alternatives.WARN_SUFFIX {α : Type} [Num α] : String :=
  " This might become an error in a future PROJ major release. Set the ONLY_BEST option to YES or NO. This warning will no longer be emitted (for the current transformation instance)."

@[nospecialize] def Gen.iso19111.alternatives.LogLine.error {α : Type} [Num α] (text : String) : Gen.iso19111.alternatives.LogLine :=
  ({ level := Gen.iso19111.alternatives.LogLevel.Error, text := text } : Gen.iso19111.alternatives.LogLine)

@[nospecialize] def Gen.iso19111.alternatives.Bounds.beq {α : Type} [Num α] (a b : (Gen.iso19111.alternatives.Bounds α)) : Bool :=
  (decide (Num.eq a.min_x b.min_x)) && (decide (Num.eq a.min_y b.min_y)) && (decide (Num.eq a.max_x b.max_x)) && (decide (Num.eq a.max_y b.max_y))

structure Gen.iso19111.alternatives.PointState where
  current : (Option Int)
  last_failure : (Option String)
deriving Inhabited, Repr, DecidableEq

end ProjModel

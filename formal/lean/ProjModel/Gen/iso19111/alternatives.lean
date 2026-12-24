-- Written by formal/extract from src/iso19111/alternatives.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.engine

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.alternatives

inductive AlternativeError where
  | MissingGrid (f0 : String)
  | NoOperation
  | Network
  | Fallback (f0 : Gen.engine.TransformError)
deriving Inhabited, Repr, DecidableEq

inductive BestPolicy where
  | Warn
  | Error
  | Discard
deriving Inhabited, Repr, DecidableEq
def BestPolicy.toIdx : BestPolicy → Int
  | .Warn => 0
  | .Error => 1
  | .Discard => 2

structure Bounds (α : Type) where
  min_x : α
  min_y : α
  max_x : α
  max_y : α
deriving Inhabited

def Bounds.beq {α : Type} [Num α] (a b : (Gen.iso19111.alternatives.Bounds α)) : Bool :=
  (decide (Num.eq a.min_x b.min_x)) && (decide (Num.eq a.min_y b.min_y)) && (decide (Num.eq a.max_x b.max_x)) && (decide (Num.eq a.max_y b.max_y))

structure DegreeOrder where
  lon_lat : Bool
  lat_lon : Bool
deriving Inhabited, Repr, DecidableEq

inductive FirstAxis where
  | LatitudeOrNorthing
  | Other
deriving Inhabited, Repr, DecidableEq
def FirstAxis.toIdx : FirstAxis → Int
  | .LatitudeOrNorthing => 0
  | .Other => 1

inductive Instantiability where
  | Any
  | InstantiableOnly
deriving Inhabited, Repr, DecidableEq
def Instantiability.toIdx : Instantiability → Int
  | .Any => 0
  | .InstantiableOnly => 1

inductive LogLevel where
  | Error
  | Debug
deriving Inhabited, Repr, DecidableEq
def LogLevel.toIdx : LogLevel → Int
  | .Error => 0
  | .Debug => 1

structure LogLine where
  level : Gen.iso19111.alternatives.LogLevel
  text : String
deriving Inhabited, Repr, DecidableEq

def LogLine.debug {α : Type} [Num α] (text : String) : Gen.iso19111.alternatives.LogLine :=
  ({ level := Gen.iso19111.alternatives.LogLevel.Debug, text := text } : Gen.iso19111.alternatives.LogLine)

def LogLine.error {α : Type} [Num α] (text : String) : Gen.iso19111.alternatives.LogLine :=
  ({ level := Gen.iso19111.alternatives.LogLevel.Error, text := text } : Gen.iso19111.alternatives.LogLine)

def NO_CURRENT {α : Type} [Num α] : Int :=
  ((2 ^ 64 - 1) : Int)

def NO_INVERSE_OPERATION {α : Type} [Num α] : String :=
  "No inverse operation"

structure PointState where
  current : (Option Int)
  warn : Bool
  last_failure : (Option String)
deriving Inhabited, Repr, DecidableEq

def WARN_SUFFIX {α : Type} [Num α] : String :=
  " This might become an error in a future PROJ major release. Set the ONLY_BEST option to YES or NO. This warning will no longer be emitted (for the current transformation instance)."

def inside {α : Type} [Num α] (bounds : (Gen.iso19111.alternatives.Bounds α)) (x : α) (y : α) : Bool :=
  (((decide (x ≥ bounds.min_x)) && (decide (x ≤ bounds.max_x))) && (decide (y ≥ bounds.min_y))) && (decide (y ≤ bounds.max_y))

def remainder_longitude {α : Type} [Num α] (x : α) : α :=
  (Num.rem (x + (180.0 : α)) (360.0 : α)) - (180.0 : α)

def normalize_longitude {α : Type} [Num α] (x : α) : α := Id.run do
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

end Gen.iso19111.alternatives

end ProjModel

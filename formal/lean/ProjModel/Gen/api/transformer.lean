-- Written by formal/extract from src/api/transformer.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.api.error
import ProjModel.Gen.api.point
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.api.transformer.AxisOrder where
  | Authority
  | Gis
deriving Inhabited, Repr, DecidableEq
def Gen.api.transformer.AxisOrder.toIdx : Gen.api.transformer.AxisOrder → Int
  | .Authority => 0
  | .Gis => 1

inductive Gen.api.transformer.Ballpark where
  | Allowed
  | Forbidden
deriving Inhabited, Repr, DecidableEq
def Gen.api.transformer.Ballpark.toIdx : Gen.api.transformer.Ballpark → Int
  | .Allowed => 0
  | .Forbidden => 1

inductive Gen.api.transformer.OnlyBest where
  | Default
  | Yes
  | No
deriving Inhabited, Repr, DecidableEq
def Gen.api.transformer.OnlyBest.toIdx : Gen.api.transformer.OnlyBest → Int
  | .Default => 0
  | .Yes => 1
  | .No => 2

structure Gen.api.transformer.OperationInfo (α : Type) where
  name : (Option String)
  accuracy : (Option α)
  proj_string : (Option String)
  ballpark : Bool
deriving Inhabited

def Gen.api.transformer.OperationInfo.accuracy' {α : Type} [Num α] (self : (Gen.api.transformer.OperationInfo α)) : (Option α) :=
  self.accuracy

def Gen.api.transformer.OperationInfo.beq {α : Type} [Num α] (a b : (Gen.api.transformer.OperationInfo α)) : Bool :=
  (decide (a.name = b.name)) && (match a.accuracy, b.accuracy with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (decide (a.proj_string = b.proj_string)) && (decide (a.ballpark = b.ballpark))

def Gen.api.transformer.OperationInfo.is_ballpark {α : Type} [Num α] (self : (Gen.api.transformer.OperationInfo α)) : Bool :=
  self.ballpark

def Gen.api.transformer.OperationInfo.name' {α : Type} [Num α] (self : (Gen.api.transformer.OperationInfo α)) : (Option String) :=
  self.name

def Gen.api.transformer.OperationInfo.proj_string' {α : Type} [Num α] (self : (Gen.api.transformer.OperationInfo α)) : (Option String) :=
  self.proj_string

def Gen.api.transformer.SLICE_CHUNK {α : Type} [Num α] : Int :=
  (4096 : Int)

structure Gen.api.transformer.SingleInfo (α : Type) where
  definition : String
  name : String
  accuracy : (Option α)
  ballpark : Bool
deriving Inhabited

inductive Gen.api.transformer.Swap where
  | Kept
  | Swapped
deriving Inhabited, Repr, DecidableEq
def Gen.api.transformer.Swap.toIdx : Gen.api.transformer.Swap → Int
  | .Kept => 0
  | .Swapped => 1

def Gen.api.transformer.from_coord {α : Type} [Num α] (coord : (Gen.engine.Coord α)) (time_in : α) (swap : Gen.api.transformer.Swap) : (Gen.api.point.Point α) :=
  (let (x, y) := if swap = Gen.api.transformer.Swap.Swapped then (coord.y, coord.x) else (coord.x, coord.y); ({ x := x, y := y, z := coord.z, t := if (Num.isInfinite time_in) = true then time_in else coord.t } : (Gen.api.point.Point α)))

def Gen.api.transformer.to_coord {α : Type} [Num α] (point : (Gen.api.point.Point α)) (swap : Gen.api.transformer.Swap) : (Except Gen.api.error.Error (Gen.engine.Coord α)) := do
  if ¬ (((((Num.isFinite point.x) = true) ∧ ((Num.isFinite point.y) = true)) ∧ ((Num.isFinite point.z) = true)) ∧ (¬ ((Num.isNan point.t) = true))) then
    throw Gen.api.error.Error.InvalidCoordinate
  let (x, y) := if swap = Gen.api.transformer.Swap.Swapped then (point.y, point.x) else (point.x, point.y)
  return ({ x := x, y := y, z := point.z, t := if (Num.isInfinite point.t) = true then (0.0 : α) else point.t } : (Gen.engine.Coord α))

end ProjModel

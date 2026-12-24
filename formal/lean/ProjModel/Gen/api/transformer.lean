-- Written by formal/extract from src/api/transformer.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.api.error
import ProjModel.Gen.api.point
import ProjModel.Gen.engine

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.api.transformer

inductive AxisOrder where
  | Authority
  | Gis
deriving Inhabited, Repr, DecidableEq
def AxisOrder.toIdx : AxisOrder → Int
  | .Authority => 0
  | .Gis => 1

inductive Ballpark where
  | Allowed
  | Forbidden
deriving Inhabited, Repr, DecidableEq
def Ballpark.toIdx : Ballpark → Int
  | .Allowed => 0
  | .Forbidden => 1

inductive OnlyBest where
  | Default
  | Yes
  | No
deriving Inhabited, Repr, DecidableEq
def OnlyBest.toIdx : OnlyBest → Int
  | .Default => 0
  | .Yes => 1
  | .No => 2

structure OperationInfo (α : Type) where
  name : (Option String)
  accuracy : (Option α)
  proj_string : (Option String)
  ballpark : Bool
deriving Inhabited

def OperationInfo.accuracy' {α : Type} [Num α] (self : (Gen.api.transformer.OperationInfo α)) : (Option α) :=
  self.accuracy

def OperationInfo.beq {α : Type} [Num α] (a b : (Gen.api.transformer.OperationInfo α)) : Bool :=
  (decide (a.name = b.name)) && (match a.accuracy, b.accuracy with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (decide (a.proj_string = b.proj_string)) && (decide (a.ballpark = b.ballpark))

def OperationInfo.is_ballpark {α : Type} [Num α] (self : (Gen.api.transformer.OperationInfo α)) : Bool :=
  self.ballpark

def OperationInfo.name' {α : Type} [Num α] (self : (Gen.api.transformer.OperationInfo α)) : (Option String) :=
  self.name

def OperationInfo.proj_string' {α : Type} [Num α] (self : (Gen.api.transformer.OperationInfo α)) : (Option String) :=
  self.proj_string

def SLICE_CHUNK {α : Type} [Num α] : Int :=
  (4096 : Int)

structure SingleInfo (α : Type) where
  definition : String
  name : String
  accuracy : (Option α)
  ballpark : Bool
deriving Inhabited

inductive Swap where
  | Kept
  | Swapped
deriving Inhabited, Repr, DecidableEq
def Swap.toIdx : Swap → Int
  | .Kept => 0
  | .Swapped => 1

def from_coord {α : Type} [Num α] (coord : (Gen.engine.Coord α)) (time_in : α) (swap : Gen.api.transformer.Swap) : (Gen.api.point.Point α) :=
  (let (x, y) := if swap = Gen.api.transformer.Swap.Swapped then (coord.y, coord.x) else (coord.x, coord.y); ({ x := x, y := y, z := coord.z, t := if (Num.isInfinite time_in) = true then time_in else coord.t } : (Gen.api.point.Point α)))

def to_coord {α : Type} [Num α] (point : (Gen.api.point.Point α)) (swap : Gen.api.transformer.Swap) : (Except Gen.api.error.Error (Gen.engine.Coord α)) := do
  if ¬ (((((Num.isFinite point.x) = true) ∧ ((Num.isFinite point.y) = true)) ∧ ((Num.isFinite point.z) = true)) ∧ (¬ ((Num.isNan point.t) = true))) then
    throw Gen.api.error.Error.InvalidCoordinate
  let (x, y) := if swap = Gen.api.transformer.Swap.Swapped then (point.y, point.x) else (point.x, point.y)
  return ({ x := x, y := y, z := point.z, t := if (Num.isInfinite point.t) = true then (0.0 : α) else point.t } : (Gen.engine.Coord α))

end Gen.api.transformer

end ProjModel

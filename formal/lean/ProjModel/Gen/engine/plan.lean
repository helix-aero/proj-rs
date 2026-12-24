-- Written by formal/extract from src/projections/plan.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.engine

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.engine.plan

inductive Shape where
  | InPlace
  | SwapXy
  | Any
deriving Inhabited, Repr, DecidableEq
def Shape.toIdx : Shape → Int
  | .InPlace => 0
  | .SwapXy => 1
  | .Any => 2

structure Affine (α : Type) where
  src : (Array Int)
  mul : (Array α)
  shape : Gen.engine.plan.Shape
deriving Inhabited

def Affine.IDENTITY {α : Type} [Num α] : (Gen.engine.plan.Affine α) :=
  ({ src := #[(0 : Int), (1 : Int), (2 : Int), (3 : Int)], mul := Array.replicate (Int.toNat (4 : Int)) (1.0 : α), shape := Gen.engine.plan.Shape.InPlace } : (Gen.engine.plan.Affine α))

structure BatchStack (α : Type) where
  axes : (Array (Array α))
deriving Inhabited

inductive Exec (α : Type) where
  | Forward (f0 : (Gen.engine.Step α))
  | Inverse (f0 : (Gen.engine.Step α))
  | Affine (f0 : (Gen.engine.plan.Affine α))
deriving Inhabited

structure StackOp where
  axes : (Array Bool)
  push : Bool
deriving Inhabited, Repr, DecidableEq

def StackOp.new {α : Type} [Num α] (axes : (Array Bool)) (push : Bool) : Gen.engine.plan.StackOp :=
  ({ axes := axes, push := push } : Gen.engine.plan.StackOp)

def axis_of {α : Type} [Num α] (coord : (Gen.engine.Coord α)) (index : Int) : α :=
  match index with | 0 => coord.x | 1 => coord.y | 2 => coord.z | _ => coord.t

def set_axis {α : Type} [Num α] (coord : (Gen.engine.Coord α)) (index : Int) (value : α) : (Gen.engine.Coord α) := Id.run do
  let mut coord := coord
  match index with
  | 0 =>
    coord := ({ coord with x := value } : (Gen.engine.Coord α))
  | 1 =>
    coord := ({ coord with y := value } : (Gen.engine.Coord α))
  | 2 =>
    coord := ({ coord with z := value } : (Gen.engine.Coord α))
  | _ =>
    coord := ({ coord with t := value } : (Gen.engine.Coord α))
  return coord

end Gen.engine.plan

end ProjModel

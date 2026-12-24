-- Written by formal/extract from src/projections/plan.rs. Do not edit.
import ProjModel.Text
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

def Affine.apply {α : Type} [Num α] (self : (Gen.engine.plan.Affine α)) (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) := Id.run do
  let t'1 := self.mul
  let mx := Rs.idx t'1 0
  let my := Rs.idx t'1 1
  let mz := Rs.idx t'1 2
  let mt := Rs.idx t'1 3
  match self.shape with
  | Gen.engine.plan.Shape.InPlace =>
    return ({ x := coord.x * mx, y := coord.y * my, z := coord.z * mz, t := coord.t * mt } : (Gen.engine.Coord α))
  | Gen.engine.plan.Shape.SwapXy =>
    return ({ x := coord.y * mx, y := coord.x * my, z := coord.z * mz, t := coord.t * mt } : (Gen.engine.Coord α))
  | Gen.engine.plan.Shape.Any =>
    let values := #[coord.x, coord.y, coord.z, coord.t]
    return ({ x := (Rs.idx values (Rs.bitAnd (Rs.idx self.src (0 : Int)) (3 : Int))) * mx, y := (Rs.idx values (Rs.bitAnd (Rs.idx self.src (1 : Int)) (3 : Int))) * my, z := (Rs.idx values (Rs.bitAnd (Rs.idx self.src (2 : Int)) (3 : Int))) * mz, t := (Rs.idx values (Rs.bitAnd (Rs.idx self.src (3 : Int)) (3 : Int))) * mt } : (Gen.engine.Coord α))

def Affine.beq {α : Type} [Num α] (a b : (Gen.engine.plan.Affine α)) : Bool :=
  (decide (a.src = b.src)) && (a.mul.size == b.mul.size && (a.mul.zip b.mul).all fun x => (decide (Num.eq x.1 x.2))) && (decide (a.shape = b.shape))

def Affine.new {α : Type} [Num α] (src : (Array Int)) (mul : (Array α)) : (Gen.engine.plan.Affine α) := Id.run do
  let shape := match src with | #[0, 1, 2, 3] => Gen.engine.plan.Shape.InPlace | #[1, 0, 2, 3] => Gen.engine.plan.Shape.SwapXy | _ => Gen.engine.plan.Shape.Any
  return ({ src := src, mul := mul, shape := shape } : (Gen.engine.plan.Affine α))

def Affine.scale {α : Type} [Num α] (xy : α) (z : α) : (Gen.engine.plan.Affine α) :=
  (Gen.engine.plan.Affine.new (α := α)) #[(0 : Int), (1 : Int), (2 : Int), (3 : Int)] #[xy, xy, z, (1.0 : α)]

def Affine.then' {α : Type} [Num α] (self : (Gen.engine.plan.Affine α)) (next : (Gen.engine.plan.Affine α)) : (Gen.engine.plan.Affine α) := Id.run do
  let mut src := Array.replicate (Int.toNat (4 : Int)) (0 : Int)
  let mut mul := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
  for axis in Rs.rangeI (0 : Int) (4 : Int) do
    let from' := Rs.idx next.src axis
    src := Rs.setIdx src axis (Rs.idx self.src from')
    mul := Rs.setIdx mul axis ((Rs.idx self.mul from') * (Rs.idx next.mul axis))
  return (Gen.engine.plan.Affine.new (α := α)) src mul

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

def flush {α : Type} [Num α] (out : (Array (Gen.engine.plan.Exec α))) (pending : (Option (Gen.engine.plan.Affine α))) : (Array (Gen.engine.plan.Exec α)) := Id.run do
  let mut out := out
  match pending.filter (fun (affine : (Gen.engine.plan.Affine α)) => decide ((Gen.engine.plan.Affine.beq (α := α) affine (Gen.engine.plan.Affine.IDENTITY (α := α) : (Gen.engine.plan.Affine α))) = false)) with
  | .some affine =>
    out := out.push (Gen.engine.plan.Exec.Affine affine)
  | _ =>
    pure ()
  return out

def run {α : Type} [Num α] (plan : (Array (Gen.engine.plan.Exec α))) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  for exec in plan do
    let mut t'1 : (Gen.engine.Coord α) := default
    match exec with
    | Gen.engine.plan.Exec.Forward step =>
      let t'2 ← step.forward coord
      t'1 := t'2
    | Gen.engine.plan.Exec.Inverse step =>
      let t'3 ← step.inverse coord
      t'1 := t'3
    | Gen.engine.plan.Exec.Affine affine =>
      t'1 := Gen.engine.plan.Affine.apply (α := α) affine coord
    coord := t'1
  return coord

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

-- Written by formal/extract from src/projections/plan.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gpu.program

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.engine.plan.Shape where
  | InPlace
  | SwapXy
  | Any
deriving Inhabited, Repr, DecidableEq
def Gen.engine.plan.Shape.toIdx : Gen.engine.plan.Shape → Int
  | .InPlace => 0
  | .SwapXy => 1
  | .Any => 2

structure Gen.engine.plan.Affine (α : Type) where
  src : (Array Int)
  mul : (Array α)
  shape : Gen.engine.plan.Shape
deriving Inhabited

structure Gen.engine.plan.StackOp where
  axes : (Array Bool)
  push : Bool
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.engine.plan.Affine.new {α : Type} [Num α] (src : (Array Int)) (mul : (Array α)) : (Gen.engine.plan.Affine α) := Id.run do
  let shape := (let t'1 := src; (let part__2 := t'1; if ((part__2.size = 4) ∧ ((Rs.idx part__2 0) = (0 : Int)) ∧ ((Rs.idx part__2 1) = (1 : Int)) ∧ ((Rs.idx part__2 2) = (2 : Int)) ∧ ((Rs.idx part__2 3) = (3 : Int))) then Gen.engine.plan.Shape.InPlace else (let part__3 := t'1; if ((part__3.size = 4) ∧ ((Rs.idx part__3 0) = (1 : Int)) ∧ ((Rs.idx part__3 1) = (0 : Int)) ∧ ((Rs.idx part__3 2) = (2 : Int)) ∧ ((Rs.idx part__3 3) = (3 : Int))) then Gen.engine.plan.Shape.SwapXy else (match t'1 with | _ => Gen.engine.plan.Shape.Any))))
  return ({ src := src, mul := mul, shape := shape } : (Gen.engine.plan.Affine α))

@[nospecialize] def Gen.engine.plan.StackOp.new {α : Type} [Num α] (axes : (Array Bool)) (push : Bool) : Gen.engine.plan.StackOp :=
  ({ axes := axes, push := push } : Gen.engine.plan.StackOp)

@[nospecialize] def Gen.engine.plan.Affine.scale {α : Type} [Num α] (xy : α) (z : α) : (Gen.engine.plan.Affine α) :=
  (Gen.engine.plan.Affine.new (α := α)) #[(0 : Int), (1 : Int), (2 : Int), (3 : Int)] #[xy, xy, z, (1.0 : α)]

@[nospecialize] def Gen.engine.plan.Affine.then' {α : Type} [Num α] (self : (Gen.engine.plan.Affine α)) (next : (Gen.engine.plan.Affine α)) : (Gen.engine.plan.Affine α) := Id.run do
  let mut src := Array.replicate (Int.toNat (4 : Int)) (0 : Int)
  let mut mul := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
  for axis in Rs.rangeI (0 : Int) (4 : Int) do
    let from' := Rs.idx next.src axis
    src := Rs.setIdx src axis (Rs.idx self.src from')
    mul := Rs.setIdx mul axis ((Rs.idx self.mul from') * (Rs.idx next.mul axis))
  return (Gen.engine.plan.Affine.new (α := α)) src mul

@[nospecialize] def Gen.engine.plan.Affine.IDENTITY {α : Type} [Num α] : (Gen.engine.plan.Affine α) :=
  ({ src := #[(0 : Int), (1 : Int), (2 : Int), (3 : Int)], mul := Array.replicate (Int.toNat (4 : Int)) (1.0 : α), shape := Gen.engine.plan.Shape.InPlace } : (Gen.engine.plan.Affine α))

@[nospecialize] def Gen.engine.plan.Affine.beq {α : Type} [Num α] (a b : (Gen.engine.plan.Affine α)) : Bool :=
  (decide (a.src = b.src)) && (a.mul.size == b.mul.size && (a.mul.zip b.mul).all fun x => (decide (Num.eq x.1 x.2))) && (decide (a.shape = b.shape))

structure Gen.engine.plan.BatchStack (α : Type) where
  axes : (Array (Array α))
deriving Inhabited

@[nospecialize] def Gen.engine.plan.Affine.lower_gpu {α : Type} [Num α] (self : (Gen.engine.plan.Affine α)) (program : (Gen.gpu.program.GpuProgram α)) : (Bool × (Gen.gpu.program.GpuProgram α)) := Id.run do
  let mut program := program
  let mut t'1 : Gen.gpu.program.Swap := default
  let t'2 := #[Rs.idx self.src (0 : Int), Rs.idx self.src (1 : Int)]
  let part__3 := t'2
  if ((part__3.size = 2) ∧ ((Rs.idx part__3 0) = (0 : Int)) ∧ ((Rs.idx part__3 1) = (1 : Int))) then
    t'1 := Gen.gpu.program.Swap.No
  else
    let part__4 := t'2
    if ((part__4.size = 2) ∧ ((Rs.idx part__4 0) = (1 : Int)) ∧ ((Rs.idx part__4 1) = (0 : Int))) then
      t'1 := Gen.gpu.program.Swap.Yes
    else
      match t'2 with
      | _ =>
        return (false, program)
  let swap := t'1
  let t'6 := Gen.gpu.program.GpuProgram.push (α := α) program ((Gen.gpu.program.GpuOp.affine (α := α)) swap (Rs.idx self.mul (0 : Int)) (Rs.idx self.mul (1 : Int)))
  program := t'6
  return (true, program)

end ProjModel

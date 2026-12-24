-- Written by formal/extract from src/projections/plan.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.plan.s00
import ProjModel.Gen.engine.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.engine.plan.Affine.apply {α : Type} [Num α] (self : (Gen.engine.plan.Affine α)) (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) := Id.run do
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

def Gen.engine.plan.axis_of {α : Type} [Num α] (coord : (Gen.engine.Coord α)) (index : Int) : α :=
  match index with | 0 => coord.x | 1 => coord.y | 2 => coord.z | _ => coord.t

def Gen.engine.plan.set_axis {α : Type} [Num α] (coord : (Gen.engine.Coord α)) (index : Int) (value : α) : (Gen.engine.Coord α) := Id.run do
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

def Gen.engine.plan.BatchStack.apply {α : Type} [Num α] (self : (Gen.engine.plan.BatchStack α)) (op : Gen.engine.plan.StackOp) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Gen.engine.plan.BatchStack α) × (Array (Gen.engine.Coord α))) := Id.run do
  let mut self := self
  let mut coords := coords
  let count := Int.ofNat coords.size
  for t'2 in Rs.rangeI 0 (Int.ofNat self.axes.size) do
    let index := t'2
    let t'5 := t'2
    if ¬ ((Rs.idx op.axes index) = true) then
      continue
    if op.push = true then
      self := ({ self with axes := Rs.setIdx self.axes t'5 ((Rs.idx self.axes t'5) ++ (coords.map (fun (coord : (Gen.engine.Coord α)) => (Gen.engine.plan.axis_of (α := α)) coord index))) } : (Gen.engine.plan.BatchStack α))
    else
      if (Int.ofNat (Rs.idx self.axes t'5).size) ≥ count then
        let from' := (Int.ofNat (Rs.idx self.axes t'5).size) - count
        let t'6 := Rs.slice (Rs.idx self.axes t'5) from' (Int.ofNat (Rs.idx self.axes t'5).size)
        self := ({ self with axes := Rs.setIdx self.axes t'5 (Rs.slice (Rs.idx self.axes t'5) 0 from' ++ Rs.slice (Rs.idx self.axes t'5) (Int.ofNat (Rs.idx self.axes t'5).size) (Int.ofNat (Rs.idx self.axes t'5).size)) } : (Gen.engine.plan.BatchStack α))
        for t'8 in Rs.rangeI 0 (Rs.imin (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) (Int.ofNat t'6.size)) do
          let t'11 := t'8
          let failed'12 := Rs.idx failed t'8
          let t'13 := Rs.slice (Rs.idx self.axes t'5) from' (Int.ofNat (Rs.idx self.axes t'5).size)
          self := ({ self with axes := Rs.setIdx self.axes t'5 (Rs.slice (Rs.idx self.axes t'5) 0 from' ++ Rs.slice (Rs.idx self.axes t'5) (Int.ofNat (Rs.idx self.axes t'5).size) (Int.ofNat (Rs.idx self.axes t'5).size)) } : (Gen.engine.plan.BatchStack α))
          let value := Rs.idx t'13 t'8
          if failed'12.isNone = true then
            let t'15 := Gen.engine.plan.set_axis (α := α) (Rs.idx coords t'11) index value
            coords := Rs.setIdx coords t'11 t'15
  return (self, coords)

end ProjModel

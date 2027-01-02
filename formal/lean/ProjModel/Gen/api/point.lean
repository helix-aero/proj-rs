-- Written by formal/extract from src/api/point.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.api.point.Point (α : Type) where
  x : α
  y : α
  z : α
  t : α
deriving Inhabited

@[nospecialize] def Gen.api.point.Point.beq {α : Type} [Num α] (a b : (Gen.api.point.Point α)) : Bool :=
  (decide (Num.eq a.x b.x)) && (decide (Num.eq a.y b.y)) && (decide (Num.eq a.z b.z)) && (decide (Num.eq a.t b.t))

@[nospecialize] def Gen.api.point.Point.new {α : Type} [Num α] (x : α) (y : α) : (Gen.api.point.Point α) :=
  ({ x := x, y := y, z := (0.0 : α), t := (Num.infinity : α) } : (Gen.api.point.Point α))

@[nospecialize] def Gen.api.point.Point.default' {α : Type} [Num α] : (Gen.api.point.Point α) :=
  (Gen.api.point.Point.new (α := α)) (0.0 : α) (0.0 : α)

@[nospecialize] def Gen.api.point.Point.from_TupleFF {α : Type} [Num α] (p'0 : (α × α)) : (Gen.api.point.Point α) := Id.run do
  let (x, y) := p'0
  return (Gen.api.point.Point.new (α := α)) x y

@[nospecialize] def Gen.api.point.Point.xyz {α : Type} [Num α] (x : α) (y : α) (z : α) : (Gen.api.point.Point α) :=
  ({ x := x, y := y, z := z, t := (Num.infinity : α) } : (Gen.api.point.Point α))

@[nospecialize] def Gen.api.point.Point.xyzt {α : Type} [Num α] (x : α) (y : α) (z : α) (t : α) : (Gen.api.point.Point α) :=
  ({ x := x, y := y, z := z, t := t } : (Gen.api.point.Point α))

end ProjModel

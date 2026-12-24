-- Written by formal/extract from src/projections/models/grid.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.models.grid

structure Grid (α : Type) where
  width : Int
  height : Int
  samples : Int
  values : (Array α)
  west : α
  south : α
  east : α
  north : α
  res_x : α
  res_y : α
  geographic : Bool
  desc : (Array String)
  unit : (Array String)
deriving Inhabited

def Grid.value {α : Type} [Num α] (self : (Gen.projections.models.grid.Grid α)) (x : Int) (y : Int) (sample : Int) : (Option α) := Id.run do
  if ((x ≥ self.width) ∨ (y ≥ self.height)) ∨ (sample ≥ self.samples) then
    return none
  return self.values[Int.toNat ((((y * self.width) + x) * self.samples) + sample)]?

def Grid.contains {α : Type} [Num α] (self : (Gen.projections.models.grid.Grid α)) (x : α) (y : α) (eps : α) : Bool := Id.run do
  if ¬ (((y + eps) ≥ self.south) ∧ ((y - eps) ≤ self.north)) then
    return false
  let mut x := x
  if self.geographic = true then
    if (x + eps) < self.west then
      x := x + ((2.0 : α) * (Num.pi : α))
    else
      if (x - eps) > self.east then
        x := x - ((2.0 : α) * (Num.pi : α))
  return (decide ((x + eps) ≥ self.west)) && (decide ((x - eps) ≤ self.east))

def DEG_TO_RAD {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

def dim {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

end Gen.projections.models.grid

end ProjModel

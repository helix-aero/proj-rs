-- Written by formal/extract from src/projections/models/grid.rs. Do not edit.
import ProjModel.Text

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
  return Rs.getO self.values ((((y * self.width) + x) * self.samples) + sample)

def Grid.description {α : Type} [Num α] (self : (Gen.projections.models.grid.Grid α)) (sample : Int) : String :=
  (Option.map (fun (x__ : String) => x__) (Rs.getO self.desc sample)).getD ""

def Grid.unit' {α : Type} [Num α] (self : (Gen.projections.models.grid.Grid α)) (sample : Int) : String :=
  (Option.map (fun (x__ : String) => x__) (Rs.getO self.unit sample)).getD ""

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

def is_le_tiff {α : Type} [Num α] (bytes : (Array Int)) : Bool :=
  ((((decide ((Int.ofNat bytes.size) ≥ (4 : Int))) && (decide ((Rs.idx bytes (0 : Int)) = (73 : Int)))) && (decide ((Rs.idx bytes (1 : Int)) = (73 : Int)))) && (decide ((Rs.idx bytes (2 : Int)) = (42 : Int)))) && (decide ((Rs.idx bytes (3 : Int)) = (0 : Int)))

def name_ends {α : Type} [Num α] (name : String) (suffix : String) : Bool :=
  Rs.endsWith (Rs.lower ((Rs.getO (Rs.split name (Rs.pAny #['/', '\\'])).reverse 0).getD name)) (Rs.pStr suffix)

end Gen.projections.models.grid

end ProjModel

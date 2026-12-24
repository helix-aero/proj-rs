-- Written by formal/extract from src/projections/models/grid.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.models.grid.Grid (α : Type) where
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

def Gen.projections.models.grid.Grid.value {α : Type} [Num α] (self : (Gen.projections.models.grid.Grid α)) (x : Int) (y : Int) (sample : Int) : (Option α) := Id.run do
  if ((x ≥ self.width) ∨ (y ≥ self.height)) ∨ (sample ≥ self.samples) then
    return none
  return Rs.getO self.values ((((y * self.width) + x) * self.samples) + sample)

def Gen.projections.models.grid.Grid.description {α : Type} [Num α] (self : (Gen.projections.models.grid.Grid α)) (sample : Int) : String :=
  (Option.map (fun (x__ : String) => x__) (Rs.getO self.desc sample)).getD ""

def Gen.projections.models.grid.Grid.unit' {α : Type} [Num α] (self : (Gen.projections.models.grid.Grid α)) (sample : Int) : String :=
  (Option.map (fun (x__ : String) => x__) (Rs.getO self.unit sample)).getD ""

def Gen.projections.models.grid.Grid.contains {α : Type} [Num α] (self : (Gen.projections.models.grid.Grid α)) (x : α) (y : α) (eps : α) : Bool := Id.run do
  if ¬ (((y + eps) ≥ self.south) ∧ ((y - eps) ≤ self.north)) then
    return false
  let mut x'1 := x
  if self.geographic = true then
    if (x'1 + eps) < self.west then
      x'1 := x'1 + ((2.0 : α) * (Num.pi : α))
    else
      if (x'1 - eps) > self.east then
        x'1 := x'1 - ((2.0 : α) * (Num.pi : α))
  return (decide ((x'1 + eps) ≥ self.west)) && (decide ((x'1 - eps) ≤ self.east))

def Gen.projections.models.grid.DEG_TO_RAD {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

def Gen.projections.models.grid.dim {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

def Gen.projections.models.grid.is_le_tiff {α : Type} [Num α] (bytes : (Array Int)) : Bool :=
  ((((decide ((Int.ofNat bytes.size) ≥ (4 : Int))) && (decide ((Rs.idx bytes (0 : Int)) = (73 : Int)))) && (decide ((Rs.idx bytes (1 : Int)) = (73 : Int)))) && (decide ((Rs.idx bytes (2 : Int)) = (42 : Int)))) && (decide ((Rs.idx bytes (3 : Int)) = (0 : Int)))

def Gen.projections.models.grid.name_ends {α : Type} [Num α] (name : String) (suffix : String) : Bool :=
  Rs.endsWith (Rs.lower ((Rs.getO (Rs.split name (Rs.pAny #['/', '\\'])).reverse 0).getD name)) (Rs.pStr suffix)

end ProjModel

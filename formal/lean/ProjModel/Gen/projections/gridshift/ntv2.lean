-- Written by formal/extract from src/projections/gridshift/ntv2.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.projections.gridshift

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.gridshift.ntv2.ARCSEC_TO_RAD {α : Type} [Num α] : α :=
  ((Num.pi : α) / (180.0 : α)) / (3600.0 : α)

def Gen.projections.gridshift.ntv2.RECORD {α : Type} [Num α] : Int :=
  (16 : Int)

def Gen.projections.gridshift.ntv2.HEADER {α : Type} [Num α] : Int :=
  (11 : Int) * (Gen.projections.gridshift.ntv2.RECORD (α := α) : Int)

structure Gen.projections.gridshift.ntv2.NtvGrid (α : Type) where
  width : Int
  height : Int
  extent : (Gen.projections.gridshift.Extent α)
  samples : (Array α)
  grid_name : String
  parent_name : String
deriving Inhabited

inductive Gen.projections.gridshift.ntv2.Order where
  | Little
  | Big
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.ntv2.Order.toIdx : Gen.projections.gridshift.ntv2.Order → Int
  | .Little => 0
  | .Big => 1

def Gen.projections.gridshift.ntv2.is_ntv2 {α : Type} [Num α] (bytes : (Array Int)) : Bool :=
  ((decide ((Int.ofNat bytes.size) ≥ ((48 : Int) + (7 : Int)))) && (#[(78 : Int), (85 : Int), (77 : Int), (95 : Int), (79 : Int), (82 : Int), (69 : Int), (67 : Int)].toList.isPrefixOf bytes.toList)) && (decide ((Rs.slice bytes (48 : Int) (55 : Int)) = #[(71 : Int), (83 : Int), (95 : Int), (84 : Int), (89 : Int), (80 : Int), (69 : Int)]))

def Gen.projections.gridshift.ntv2.trunc_positive {α : Type} [Num α] (value : α) : (Except Unit Int) := do
  if ((¬ ((Num.isFinite value) = true)) ∨ (value < (0.0 : α))) ∨ (value > (Num.ofInt ((2 ^ 31 - 1) : Int) : α)) then
    throw ()
  return Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) value

end ProjModel

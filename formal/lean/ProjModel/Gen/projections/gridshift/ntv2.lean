-- Written by formal/extract from src/projections/gridshift/ntv2.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.projections.gridshift

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.gridshift.ntv2

def ARCSEC_TO_RAD {α : Type} [Num α] : α :=
  ((Num.pi : α) / (180.0 : α)) / (3600.0 : α)

def RECORD {α : Type} [Num α] : Int :=
  (16 : Int)

def HEADER {α : Type} [Num α] : Int :=
  (11 : Int) * (Gen.projections.gridshift.ntv2.RECORD (α := α) : Int)

structure NtvGrid (α : Type) where
  width : Int
  height : Int
  extent : (Gen.projections.gridshift.Extent α)
  samples : (Array α)
  grid_name : String
  parent_name : String
deriving Inhabited

inductive Order where
  | Little
  | Big
deriving Inhabited, Repr, DecidableEq
def Order.toIdx : Order → Int
  | .Little => 0
  | .Big => 1

def trunc_positive {α : Type} [Num α] (value : α) : (Except Unit Int) := do
  if ((¬ ((Num.isFinite value) = true)) ∨ (value < (0.0 : α))) ∨ (value > (Num.ofInt ((2 ^ 31 - 1) : Int) : α)) then
    throw ()
  return Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) value

end Gen.projections.gridshift.ntv2

end ProjModel

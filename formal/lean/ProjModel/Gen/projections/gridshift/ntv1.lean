-- Written by formal/extract from src/projections/gridshift/ntv1.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.gridshift.ntv1

def ARCSEC_TO_RAD {α : Type} [Num α] : α :=
  ((Num.pi : α) / (180.0 : α)) / (3600.0 : α)

def DEG_TO_RAD {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

def HEADER {α : Type} [Num α] : Int :=
  (192 : Int)

def RECORD {α : Type} [Num α] : Int :=
  (16 : Int)

def trunc_positive {α : Type} [Num α] (value : α) : (Except Unit Int) := do
  if ((¬ ((Num.isFinite value) = true)) ∨ (value < (0.0 : α))) ∨ (value > (Num.ofInt ((2 ^ 31 - 1) : Int) : α)) then
    throw ()
  return Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) value

end Gen.projections.gridshift.ntv1

end ProjModel

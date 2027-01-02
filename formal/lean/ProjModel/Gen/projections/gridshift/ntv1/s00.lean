-- Written by formal/extract from src/projections/gridshift/ntv1.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.ntv1.is_ntv1 {α : Type} [Num α] (bytes : (Array Int)) : Bool :=
  (((decide ((Int.ofNat bytes.size) ≥ (160 : Int))) && (#[(72 : Int), (69 : Int), (65 : Int), (68 : Int), (69 : Int), (82 : Int)].toList.isPrefixOf bytes.toList)) && (decide ((Rs.slice bytes (96 : Int) (102 : Int)) = #[(87 : Int), (32 : Int), (71 : Int), (82 : Int), (73 : Int), (68 : Int)]))) && (decide ((Rs.slice bytes (144 : Int) (160 : Int)) = #[(84 : Int), (79 : Int), (32 : Int), (32 : Int), (32 : Int), (32 : Int), (32 : Int), (32 : Int), (78 : Int), (65 : Int), (68 : Int), (56 : Int), (51 : Int), (32 : Int), (32 : Int), (32 : Int)]))

@[nospecialize] def Gen.projections.gridshift.ntv1.ARCSEC_TO_RAD {α : Type} [Num α] : α :=
  ((Num.pi : α) / (180.0 : α)) / (3600.0 : α)

@[nospecialize] def Gen.projections.gridshift.ntv1.DEG_TO_RAD {α : Type} [Num α] : α :=
  (Num.pi : α) / (180.0 : α)

@[nospecialize] def Gen.projections.gridshift.ntv1.HEADER {α : Type} [Num α] : Int :=
  (192 : Int)

@[nospecialize] def Gen.projections.gridshift.ntv1.RECORD {α : Type} [Num α] : Int :=
  (16 : Int)

@[nospecialize] def Gen.projections.gridshift.ntv1.f32_from_f64 {α : Type} [Num α] (value : α) : α :=
  Num.toF32 value

@[nospecialize] def Gen.projections.gridshift.ntv1.read_f64 {α : Type} [Num α] (bytes : (Array Int)) : α := Id.run do
  let mut buf := Array.replicate (Int.toNat (8 : Int)) (0 : Int)
  buf := Rs.slice bytes (0 : Int) (8 : Int)
  return (Num.ofBits (Rs.leInt buf.reverse) : α)

@[nospecialize] def Gen.projections.gridshift.ntv1.read_i32 {α : Type} [Num α] (bytes : (Array Int)) : Int := Id.run do
  let mut buf := Array.replicate (Int.toNat (4 : Int)) (0 : Int)
  buf := Rs.slice bytes (0 : Int) (4 : Int)
  return Rs.wrapI 32 (Rs.leInt buf.reverse)

@[nospecialize] def Gen.projections.gridshift.ntv1.trunc_positive {α : Type} [Num α] (value : α) : (Except Unit Int) := do
  if ((¬ ((Num.isFinite value) = true)) ∨ (value < (0.0 : α))) ∨ (value > (Num.ofInt ((2 ^ 31 - 1) : Int) : α)) then
    throw ()
  return Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) value

end ProjModel

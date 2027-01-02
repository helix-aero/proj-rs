-- Written by formal/extract from src/projections/gridshift/ntv2.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.ntv2.is_ntv2 {α : Type} [Num α] (bytes : (Array Int)) : Bool :=
  ((decide ((Int.ofNat bytes.size) ≥ ((48 : Int) + (7 : Int)))) && (#[(78 : Int), (85 : Int), (77 : Int), (95 : Int), (79 : Int), (82 : Int), (69 : Int), (67 : Int)].toList.isPrefixOf bytes.toList)) && (decide ((Rs.slice bytes (48 : Int) (55 : Int)) = #[(71 : Int), (83 : Int), (95 : Int), (84 : Int), (89 : Int), (80 : Int), (69 : Int)]))

@[nospecialize] def Gen.projections.gridshift.ntv2.ARCSEC_TO_RAD {α : Type} [Num α] : α :=
  ((Num.pi : α) / (180.0 : α)) / (3600.0 : α)

@[nospecialize] def Gen.projections.gridshift.ntv2.RECORD {α : Type} [Num α] : Int :=
  (16 : Int)

@[nospecialize] def Gen.projections.gridshift.ntv2.HEADER {α : Type} [Num α] : Int :=
  (11 : Int) * (Gen.projections.gridshift.ntv2.RECORD (α := α) : Int)

inductive Gen.projections.gridshift.ntv2.Order where
  | Little
  | Big
deriving Inhabited, Repr, DecidableEq
def Gen.projections.gridshift.ntv2.Order.toIdx : Gen.projections.gridshift.ntv2.Order → Int
  | .Little => 0
  | .Big => 1

@[nospecialize] def Gen.projections.gridshift.ntv2.latin8 {α : Type} [Num α] (bytes : (Array Int)) : String :=
  String.ofList (bytes.map (fun x => Char.ofNat (Int.toNat x))).toList

@[nospecialize] def Gen.projections.gridshift.ntv2.read_f32_at {α : Type} [Num α] (bytes : (Array Int)) (index : Int) (order : Gen.projections.gridshift.ntv2.Order) : (Except Unit α) := do
  let t'1 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (index * (4 : Int))) ()
  let start := t'1
  let end' := start + (4 : Int)
  if end' > (Int.ofNat bytes.size) then
    throw ()
  let mut buf := Array.replicate (Int.toNat (4 : Int)) (0 : Int)
  buf := Rs.slice bytes start end'
  return match order with | Gen.projections.gridshift.ntv2.Order.Little => (Num.ofBits32 (Rs.leInt buf) : α) | Gen.projections.gridshift.ntv2.Order.Big => (Num.ofBits32 (Rs.leInt buf.reverse) : α)

@[nospecialize] def Gen.projections.gridshift.ntv2.read_f64 {α : Type} [Num α] (bytes : (Array Int)) (order : Gen.projections.gridshift.ntv2.Order) : α := Id.run do
  let mut buf := Array.replicate (Int.toNat (8 : Int)) (0 : Int)
  buf := Rs.slice bytes (0 : Int) (8 : Int)
  match order with
  | Gen.projections.gridshift.ntv2.Order.Little =>
    return (Num.ofBits (Rs.leInt buf) : α)
  | Gen.projections.gridshift.ntv2.Order.Big =>
    return (Num.ofBits (Rs.leInt buf.reverse) : α)

@[nospecialize] def Gen.projections.gridshift.ntv2.read_u32 {α : Type} [Num α] (bytes : (Array Int)) (order : Gen.projections.gridshift.ntv2.Order) : Int := Id.run do
  let mut buf := Array.replicate (Int.toNat (4 : Int)) (0 : Int)
  buf := Rs.slice bytes (0 : Int) (4 : Int)
  match order with
  | Gen.projections.gridshift.ntv2.Order.Little =>
    return Rs.leInt buf
  | Gen.projections.gridshift.ntv2.Order.Big =>
    return Rs.leInt buf.reverse

@[nospecialize] def Gen.projections.gridshift.ntv2.f32_from_f64 {α : Type} [Num α] (value : α) : α :=
  Num.toF32 value

@[nospecialize] def Gen.projections.gridshift.ntv2.seconds_to_rad {α : Type} [Num α] (seconds : α) : α :=
  (Gen.projections.gridshift.ntv2.f32_from_f64 (α := α)) (seconds * (Gen.projections.gridshift.ntv2.ARCSEC_TO_RAD (α := α) : α))

@[nospecialize] def Gen.projections.gridshift.ntv2.trunc_positive {α : Type} [Num α] (value : α) : (Except Unit Int) := do
  if ((¬ ((Num.isFinite value) = true)) ∨ (value < (0.0 : α))) ∨ (value > (Num.ofInt ((2 ^ 31 - 1) : Int) : α)) then
    throw ()
  return Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) value

end ProjModel

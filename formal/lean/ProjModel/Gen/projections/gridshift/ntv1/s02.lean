-- Written by formal/extract from src/projections/gridshift/ntv1.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.gridshift.ntv1.s00
import ProjModel.Gen.projections.gridshift.ntv2.s01
import ProjModel.Gen.projections.gridshift.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.ntv1.load {α : Type} [Num α] (bytes : (Array Int)) : (Except Unit (Gen.projections.gridshift.ntv2.NtvGrid α)) := do
  if ((Int.ofNat bytes.size) < (Gen.projections.gridshift.ntv1.HEADER (α := α) : Int)) ∨ (((Gen.projections.gridshift.ntv1.read_i32 (α := α)) (Rs.slice bytes (8 : Int) (12 : Int))) ≠ (12 : Int)) then
    throw ()
  let south := ((Gen.projections.gridshift.ntv1.read_f64 (α := α)) (Rs.slice bytes (24 : Int) (32 : Int))) * (Gen.projections.gridshift.ntv1.DEG_TO_RAD (α := α) : α)
  let north := ((Gen.projections.gridshift.ntv1.read_f64 (α := α)) (Rs.slice bytes (40 : Int) (48 : Int))) * (Gen.projections.gridshift.ntv1.DEG_TO_RAD (α := α) : α)
  let east := (-((Gen.projections.gridshift.ntv1.read_f64 (α := α)) (Rs.slice bytes (56 : Int) (64 : Int)))) * (Gen.projections.gridshift.ntv1.DEG_TO_RAD (α := α) : α)
  let west := (-((Gen.projections.gridshift.ntv1.read_f64 (α := α)) (Rs.slice bytes (72 : Int) (80 : Int)))) * (Gen.projections.gridshift.ntv1.DEG_TO_RAD (α := α) : α)
  let res_y := ((Gen.projections.gridshift.ntv1.read_f64 (α := α)) (Rs.slice bytes (88 : Int) (96 : Int))) * (Gen.projections.gridshift.ntv1.DEG_TO_RAD (α := α) : α)
  let res_x := ((Gen.projections.gridshift.ntv1.read_f64 (α := α)) (Rs.slice bytes (104 : Int) (112 : Int))) * (Gen.projections.gridshift.ntv1.DEG_TO_RAD (α := α) : α)
  let t'1 ← (Gen.projections.gridshift.Extent.try_new (α := α)) Gen.projections.gridshift.Domain.Geographic west south east north res_x res_y
  let extent := t'1
  let t'2 ← (Gen.projections.gridshift.ntv1.trunc_positive (α := α)) ((Num.abs (((east - west) * extent.inv_x) + (0.5 : α))) + (1.0 : α))
  let columns := t'2
  let t'3 ← (Gen.projections.gridshift.ntv1.trunc_positive (α := α)) ((Num.abs (((north - south) * extent.inv_y) + (0.5 : α))) + (1.0 : α))
  let rows := t'3
  if (columns * rows) > ((2 ^ 31 - 1) : Int) then
    throw ()
  let t'4 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ columns ∧ columns ≤ (2 ^ 64 - 1) then Except.ok columns else Except.error ())
  let cols := t'4
  let t'5 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ rows ∧ rows ≤ (2 ^ 64 - 1) then Except.ok rows else Except.error ())
  let rows_us := t'5
  let t'6 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (cols * rows_us)) ()
  let records := t'6
  let t'7 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (records * (Gen.projections.gridshift.ntv1.RECORD (α := α) : Int))) ()
  let data_len := t'7
  let t'8 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) ((Gen.projections.gridshift.ntv1.HEADER (α := α) : Int) + data_len)) ()
  let end' := t'8
  if (Int.ofNat bytes.size) < end' then
    throw ()
  let data := Rs.slice bytes (Gen.projections.gridshift.ntv1.HEADER (α := α) : Int) end'
  let mut samples := Array.replicate (Int.toNat (records * (2 : Int))) (0.0 : α)
  for row in Rs.rangeI (0 : Int) rows_us do
    for col in Rs.rangeI (0 : Int) cols do
      let record := ((row * cols) + ((cols - (1 : Int)) - col)) * (Gen.projections.gridshift.ntv1.RECORD (α := α) : Int)
      let lat := (Gen.projections.gridshift.ntv1.read_f64 (α := α)) (Rs.slice data record (record + (8 : Int)))
      let lon := (Gen.projections.gridshift.ntv1.read_f64 (α := α)) (Rs.slice data (record + (8 : Int)) (record + (16 : Int)))
      let dest := ((row * cols) + col) * (2 : Int)
      samples := Rs.setIdx samples dest ((Gen.projections.gridshift.ntv1.f32_from_f64 (α := α)) (lat * (Gen.projections.gridshift.ntv1.ARCSEC_TO_RAD (α := α) : α)))
      samples := Rs.setIdx samples (dest + (1 : Int)) ((Gen.projections.gridshift.ntv1.f32_from_f64 (α := α)) ((-lon) * (Gen.projections.gridshift.ntv1.ARCSEC_TO_RAD (α := α) : α)))
  return ({ width := columns, height := rows, extent := extent, samples := samples, grid_name := "", parent_name := "" } : (Gen.projections.gridshift.ntv2.NtvGrid α))

end ProjModel

-- Written by formal/extract from src/projections/gridshift/ntv2.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.gridshift.ntv2.s00
import ProjModel.Gen.projections.gridshift.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.gridshift.ntv2.NtvGrid (α : Type) where
  width : Int
  height : Int
  extent : (Gen.projections.gridshift.Extent α)
  samples : (Array α)
  grid_name : String
  parent_name : String
deriving Inhabited

def Gen.projections.gridshift.ntv2.load {α : Type} [Num α] (bytes : (Array Int)) : (Except Unit (Array (Gen.projections.gridshift.ntv2.NtvGrid α))) := do
  if ((Int.ofNat bytes.size) < (Gen.projections.gridshift.ntv2.HEADER (α := α) : Int)) ∨ ((Rs.slice bytes (56 : Int) (63 : Int)) ≠ #[(83 : Int), (69 : Int), (67 : Int), (79 : Int), (78 : Int), (68 : Int), (83 : Int)]) then
    throw ()
  let order := if (Rs.idx bytes (8 : Int)) = (11 : Int) then Gen.projections.gridshift.ntv2.Order.Little else Gen.projections.gridshift.ntv2.Order.Big
  let count := (Gen.projections.gridshift.ntv2.read_u32 (α := α)) (Rs.slice bytes (40 : Int) (44 : Int)) order
  if (count = (0 : Int)) ∨ (count > (10000 : Int)) then
    throw ()
  let mut cursor := (Gen.projections.gridshift.ntv2.HEADER (α := α) : Int)
  let mut grids : (Array (Gen.projections.gridshift.ntv2.NtvGrid α)) := #[]
  for _ in Rs.rangeI (0 : Int) count do
    if (Int.ofNat bytes.size) < (cursor + (Gen.projections.gridshift.ntv2.HEADER (α := α) : Int)) then
      throw ()
    let header := Rs.slice bytes cursor (cursor + (Gen.projections.gridshift.ntv2.HEADER (α := α) : Int))
    cursor := cursor + (Gen.projections.gridshift.ntv2.HEADER (α := α) : Int)
    if (Rs.slice header (0 : Int) (8 : Int)) ≠ #[(83 : Int), (85 : Int), (66 : Int), (95 : Int), (78 : Int), (65 : Int), (77 : Int), (69 : Int)] then
      throw ()
    let grid_name := (Gen.projections.gridshift.ntv2.latin8 (α := α)) (Rs.slice header (8 : Int) (16 : Int))
    let parent_name := (Gen.projections.gridshift.ntv2.latin8 (α := α)) (Rs.slice header (24 : Int) (32 : Int))
    let south := ((Gen.projections.gridshift.ntv2.read_f64 (α := α)) (Rs.slice header (72 : Int) (80 : Int)) order) * (Gen.projections.gridshift.ntv2.ARCSEC_TO_RAD (α := α) : α)
    let north := ((Gen.projections.gridshift.ntv2.read_f64 (α := α)) (Rs.slice header (88 : Int) (96 : Int)) order) * (Gen.projections.gridshift.ntv2.ARCSEC_TO_RAD (α := α) : α)
    let east := (-((Gen.projections.gridshift.ntv2.read_f64 (α := α)) (Rs.slice header (104 : Int) (112 : Int)) order)) * (Gen.projections.gridshift.ntv2.ARCSEC_TO_RAD (α := α) : α)
    let west := (-((Gen.projections.gridshift.ntv2.read_f64 (α := α)) (Rs.slice header (120 : Int) (128 : Int)) order)) * (Gen.projections.gridshift.ntv2.ARCSEC_TO_RAD (α := α) : α)
    let res_y := ((Gen.projections.gridshift.ntv2.read_f64 (α := α)) (Rs.slice header (136 : Int) (144 : Int)) order) * (Gen.projections.gridshift.ntv2.ARCSEC_TO_RAD (α := α) : α)
    let res_x := ((Gen.projections.gridshift.ntv2.read_f64 (α := α)) (Rs.slice header (152 : Int) (160 : Int)) order) * (Gen.projections.gridshift.ntv2.ARCSEC_TO_RAD (α := α) : α)
    let t'1 ← (Gen.projections.gridshift.Extent.try_new (α := α)) Gen.projections.gridshift.Domain.Geographic west south east north res_x res_y
    let extent := t'1
    let t'2 ← (Gen.projections.gridshift.ntv2.trunc_positive (α := α)) ((Num.abs (((east - west) * extent.inv_x) + (0.5 : α))) + (1.0 : α))
    let columns := t'2
    let t'3 ← (Gen.projections.gridshift.ntv2.trunc_positive (α := α)) ((Num.abs (((north - south) * extent.inv_y) + (0.5 : α))) + (1.0 : α))
    let rows := t'3
    if (columns ≤ (0 : Int)) ∨ (rows ≤ (0 : Int)) then
      throw ()
    let gs_count := (Gen.projections.gridshift.ntv2.read_u32 (α := α)) (Rs.slice header (168 : Int) (172 : Int)) order
    let t'4 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ columns ∧ columns ≤ (2 ^ 32 - 1) then Except.ok columns else Except.error ())
    let columns_u := t'4
    let t'5 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ rows ∧ rows ≤ (2 ^ 32 - 1) then Except.ok rows else Except.error ())
    let rows_u := t'5
    if (columns_u = (0 : Int)) ∨ ((Int.tdiv gs_count columns_u) ≠ rows_u) then
      throw ()
    let t'6 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ gs_count ∧ gs_count ≤ (2 ^ 64 - 1) then Except.ok gs_count else Except.error ())
    let t'7 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ gs_count ∧ gs_count ≤ (2 ^ 64 - 1) then Except.ok gs_count else Except.error ())
    let t'8 ← Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (t'7 * (16 : Int))) ()
    let bytes_len := t'8
    if (Int.ofNat bytes.size) < (cursor + bytes_len) then
      throw ()
    let data := Rs.slice bytes cursor (cursor + bytes_len)
    cursor := cursor + bytes_len
    let t'9 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ columns ∧ columns ≤ (2 ^ 64 - 1) then Except.ok columns else Except.error ())
    let cols_us := t'9
    let t'10 ← Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ rows ∧ rows ≤ (2 ^ 64 - 1) then Except.ok rows else Except.error ())
    let rows_us := t'10
    let mut samples := Array.replicate (Int.toNat ((rows_us * cols_us) * (2 : Int))) (0.0 : α)
    for row in Rs.rangeI (0 : Int) rows_us do
      for col in Rs.rangeI (0 : Int) cols_us do
        let record := ((row * cols_us) + col) * (4 : Int)
        let t'11 ← (Gen.projections.gridshift.ntv2.read_f32_at (α := α)) data record order
        let lat := t'11
        let t'12 ← (Gen.projections.gridshift.ntv2.read_f32_at (α := α)) data (record + (1 : Int)) order
        let lon := t'12
        let dest_col := (cols_us - (1 : Int)) - col
        let dest := ((row * cols_us) + dest_col) * (2 : Int)
        samples := Rs.setIdx samples dest ((Gen.projections.gridshift.ntv2.seconds_to_rad (α := α)) lat)
        samples := Rs.setIdx samples (dest + (1 : Int)) (-((Gen.projections.gridshift.ntv2.seconds_to_rad (α := α)) lon))
    grids := grids.push ({ width := columns, height := rows, extent := extent, samples := samples, grid_name := grid_name, parent_name := parent_name } : (Gen.projections.gridshift.ntv2.NtvGrid α))
  return grids

end ProjModel

-- Written by formal/extract from src/projections/gridshift/geotiff/georef.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projections.gridshift.geotiff.georef.s00
import ProjModel.Gen.projections.gridshift.geotiff.tags.s01
import ProjModel.Gen.projections.gridshift.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.geotiff.georef.read_extent {α : Type} [Num α] (decoder : Gen.outside.Decoder) (width : Int) (height : Int) : (Except Unit (((Gen.projections.gridshift.Extent α) × Bool) × Gen.outside.Decoder)) := do
  let mut decoder := decoder
  let mut geographic := true
  let mut pixel_is_area := false
  let (t'1, t'2) ← Gen.projections.gridshift.geotiff.tags.optional_u16s (α := α) decoder ((Gen.outside.Tag.from_u16_exhaustive (α := α)) (Gen.projections.gridshift.geotiff.georef.GEO_KEYS (α := α) : Int))
  decoder := t'2
  match t'1 with
  | some keys =>
    if (((Int.ofNat keys.size) < (4 : Int)) ∨ ((Int.tmod (Int.ofNat keys.size) (4 : Int)) ≠ (0 : Int))) ∨ ((Rs.idx keys (0 : Int)) ≠ (1 : Int)) then
      throw ()
    let mut index := (4 : Int)
    for _ in [0:Rs.loopFuel] do
      if ¬ ((index + (3 : Int)) < (Int.ofNat keys.size)) then break
      let key := Rs.idx keys index
      let value := Rs.idx keys (index + (3 : Int))
      if key = (1024 : Int) then
        if value = (1 : Int) then
          geographic := false
        else
          if value ≠ (2 : Int) then
            throw ()
      else
        if (key = (1025 : Int)) ∧ (value = (1 : Int)) then
          pixel_is_area := true
      index := index + (4 : Int)
  | _ =>
    pure ()
  let (t'3, t'4) ← Gen.projections.gridshift.geotiff.tags.optional_f64s (α := α) decoder ((Gen.outside.Tag.from_u16_exhaustive (α := α)) (Gen.projections.gridshift.geotiff.georef.GEO_MATRIX (α := α) : Int))
  decoder := t'4
  let matrix := t'3
  let mut t'5 : (α × α × α × α) := default
  match matrix.filter (fun (m : (Array α)) => decide ((Int.ofNat m.size) = (16 : Int))) with
  | some matrix'6 =>
    if (¬ Num.eq (Rs.idx matrix'6 (1 : Int)) (0.0 : α)) ∨ (¬ Num.eq (Rs.idx matrix'6 (4 : Int)) (0.0 : α)) then
      throw ()
    t'5 := (Rs.idx matrix'6 (3 : Int), Rs.idx matrix'6 (7 : Int), Rs.idx matrix'6 (0 : Int), -(Rs.idx matrix'6 (5 : Int)))
  | _ =>
    let (t'7, t'8) ← Gen.projections.gridshift.geotiff.tags.optional_f64s (α := α) decoder ((Gen.outside.Tag.from_u16_exhaustive (α := α)) (Gen.projections.gridshift.geotiff.georef.GEO_PIXEL_SCALE (α := α) : Int))
    decoder := t'8
    let t'9 ← Rs.okOr t'7 ()
    let scale := t'9
    if (Int.ofNat scale.size) ≠ (3 : Int) then
      throw ()
    let (t'10, t'11) ← Gen.projections.gridshift.geotiff.tags.optional_f64s (α := α) decoder ((Gen.outside.Tag.from_u16_exhaustive (α := α)) (Gen.projections.gridshift.geotiff.georef.GEO_TIE_POINTS (α := α) : Int))
    decoder := t'11
    let t'12 ← Rs.okOr t'10 ()
    let tie := t'12
    if (Int.ofNat tie.size) ≠ (6 : Int) then
      throw ()
    let h_res := Rs.idx scale (0 : Int)
    let v_res := Rs.idx scale (1 : Int)
    t'5 := ((Rs.idx tie (3 : Int)) - ((Rs.idx tie (0 : Int)) * h_res), (Rs.idx tie (4 : Int)) + ((Rs.idx tie (1 : Int)) * v_res), h_res, v_res)
  let (west, north, h_res, v_res) := t'5
  let mut west := west
  let mut north := north
  if pixel_is_area = true then
    west := west + ((0.5 : α) * h_res)
    north := north - ((0.5 : α) * v_res)
  let span_x := (Gen.projections.gridshift.geotiff.georef.f64_u32 (α := α)) (Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (width - (1 : Int))))
  let span_y := (Gen.projections.gridshift.geotiff.georef.f64_u32 (α := α)) (Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (height - (1 : Int))))
  let mul := if geographic = true then ((Num.pi : α) / (180.0 : α)) else (1.0 : α)
  let mut north_m := north * mul
  let mut south_m := (north - (v_res * span_y)) * mul
  let west_m := west * mul
  let east_m := (west + (h_res * span_x)) * mul
  let res_x := h_res * mul
  let res_y := (Num.abs v_res) * mul
  if v_res < (0.0 : α) then
    let t'13 := north_m
    north_m := south_m
    south_m := t'13
  let domain := if geographic = true then Gen.projections.gridshift.Domain.Geographic else Gen.projections.gridshift.Domain.Projected
  let t'14 ← (Gen.projections.gridshift.Extent.try_new (α := α)) domain west_m south_m east_m north_m res_x res_y
  let extent := t'14
  return ((extent, decide (v_res < (0.0 : α))), decoder)

end ProjModel

-- Written by formal/extract from src/projections/models/deformation.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.models.deformation.s00
import ProjModel.Gen.projections.models.grid.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.deformation.index {α : Type} [Num α] (value : Int) : (Except Gen.engine.TransformError Int) :=
  Except.mapError (fun (_ : Unit) => Gen.engine.TransformError.OutsideGrid) (if 0 ≤ value ∧ value ≤ (2 ^ 64 - 1) then Except.ok value else Except.error ())

@[nospecialize] def Gen.projections.models.deformation.node {α : Type} [Num α] (grid : (Gen.projections.models.grid.Grid α)) (x : Int) (y : Int) (east_band : Int) (north_band : Int) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← Rs.okOr (Gen.projections.models.grid.Grid.value (α := α) grid x y east_band) Gen.engine.TransformError.OutsideGrid
  let t'2 ← Rs.okOr (Gen.projections.models.grid.Grid.value (α := α) grid x y north_band) Gen.engine.TransformError.OutsideGrid
  return (t'1, t'2)

@[nospecialize] def Gen.projections.models.deformation.hgrid_interpolate {α : Type} [Num α] (grid : (Gen.projections.models.grid.Grid α)) (x : α) (y : α) (east_band : Int) (north_band : Int) : (Except Gen.engine.TransformError (α × α)) := do
  let lam := x / grid.res_x
  let phi := y / grid.res_y
  let mut ix := (Gen.projections.models.deformation.trunc_i32 (α := α)) (Num.floor lam)
  let mut iy := (Gen.projections.models.deformation.trunc_i32 (α := α)) (Num.floor phi)
  let mut frct_x := lam - ((Gen.projections.models.deformation.dim_i (α := α)) ix)
  let mut frct_y := phi - ((Gen.projections.models.deformation.dim_i (α := α)) iy)
  if ix < (0 : Int) then
    if (ix = (-1 : Int)) ∧ (frct_x > ((1.0 : α) - ((10.0 : α) * (Gen.projections.models.deformation.REL (α := α) : α)))) then
      ix := (0 : Int)
      frct_x := (0.0 : α)
    else
      throw Gen.engine.TransformError.OutsideGrid
  else
    if (ix + (1 : Int)) ≥ ((Gen.projections.models.deformation.i32_width (α := α)) grid.width) then
      if ((ix + (1 : Int)) = ((Gen.projections.models.deformation.i32_width (α := α)) grid.width)) ∧ (frct_x < ((10.0 : α) * (Gen.projections.models.deformation.REL (α := α) : α))) then
        ix := ix - (1 : Int)
        frct_x := (1.0 : α)
      else
        throw Gen.engine.TransformError.OutsideGrid
  if iy < (0 : Int) then
    if (iy = (-1 : Int)) ∧ (frct_y > ((1.0 : α) - ((10.0 : α) * (Gen.projections.models.deformation.REL (α := α) : α)))) then
      iy := (0 : Int)
      frct_y := (0.0 : α)
    else
      throw Gen.engine.TransformError.OutsideGrid
  else
    if (iy + (1 : Int)) ≥ ((Gen.projections.models.deformation.i32_width (α := α)) grid.height) then
      if ((iy + (1 : Int)) = ((Gen.projections.models.deformation.i32_width (α := α)) grid.height)) ∧ (frct_y < ((10.0 : α) * (Gen.projections.models.deformation.REL (α := α) : α))) then
        iy := iy - (1 : Int)
        frct_y := (1.0 : α)
      else
        throw Gen.engine.TransformError.OutsideGrid
  let t'1 ← (Gen.projections.models.deformation.index (α := α)) ix
  let ix'2 := t'1
  let t'3 ← (Gen.projections.models.deformation.index (α := α)) iy
  let iy'4 := t'3
  let t'5 ← (Gen.projections.models.deformation.node (α := α)) grid ix'2 iy'4 east_band north_band
  let s00 := t'5
  let t'6 ← (Gen.projections.models.deformation.node (α := α)) grid (ix'2 + (1 : Int)) iy'4 east_band north_band
  let s10 := t'6
  let t'7 ← (Gen.projections.models.deformation.node (α := α)) grid ix'2 (iy'4 + (1 : Int)) east_band north_band
  let s01 := t'7
  let t'8 ← (Gen.projections.models.deformation.node (α := α)) grid (ix'2 + (1 : Int)) (iy'4 + (1 : Int)) east_band north_band
  let s11 := t'8
  let m10 := frct_x * ((1.0 : α) - frct_y)
  let m11 := frct_x * frct_y
  let m01 := ((1.0 : α) - frct_x) * frct_y
  let m00 := ((1.0 : α) - frct_x) * ((1.0 : α) - frct_y)
  return ((((m00 * s00.1) + (m10 * s10.1)) + (m01 * s01.1)) + (m11 * s11.1), (((m00 * s00.2) + (m10 * s10.2)) + (m01 * s01.2)) + (m11 * s11.2))

@[nospecialize] def Gen.projections.models.deformation.horizontal_layout {α : Type} [Num α] (grid : (Gen.projections.models.grid.Grid α)) : (Int × Int × α) := Id.run do
  let mut east := (0 : Int)
  let mut north := (1 : Int)
  for sample in Rs.rangeI (0 : Int) grid.samples do
    match Gen.projections.models.grid.Grid.description (α := α) grid sample with
    | "longitude_offset" | "east_velocity" | "east" =>
      east := sample
    | "latitude_offset" | "north_velocity" | "north" =>
      north := sample
    | _ =>
      pure ()
  let factor := match Gen.projections.models.grid.Grid.unit' (α := α) grid east with | "arc-second" | "arc-seconds per year" => ((Num.pi : α) / (180.0 : α)) / (3600.0 : α) | "degree" => (Num.pi : α) / (180.0 : α) | _ => (1.0 : α)
  return (east, north, factor)

@[nospecialize] def Gen.projections.models.deformation.pick {α : Type} [Num α] (grids : (Array (Gen.projections.models.grid.Grid α))) (lam : α) (phi : α) : (Except Gen.engine.TransformError (Gen.projections.models.grid.Grid α)) :=
  Rs.okOr (grids.find? (fun (grid : (Gen.projections.models.grid.Grid α)) => (let eps := (grid.res_x + grid.res_y) * (Gen.projections.models.deformation.REL (α := α) : α); Gen.projections.models.grid.Grid.contains (α := α) grid lam phi eps))) Gen.engine.TransformError.OutsideGrid

@[nospecialize] def Gen.projections.models.deformation.sample_horizontal {α : Type} [Num α] (grids : (Array (Gen.projections.models.grid.Grid α))) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← (Gen.projections.models.deformation.pick (α := α)) grids lam phi
  let grid := t'1
  let eps := (grid.res_x + grid.res_y) * (Gen.projections.models.deformation.REL (α := α) : α)
  let mut x := lam - grid.west
  if (x + eps) < (0.0 : α) then
    x := x + ((2.0 : α) * (Num.pi : α))
  else
    if (x - eps) > (grid.east - grid.west) then
      x := x - ((2.0 : α) * (Num.pi : α))
  let y := phi - grid.south
  let (east_band, north_band, factor) := (Gen.projections.models.deformation.horizontal_layout (α := α)) grid
  let t'2 ← (Gen.projections.models.deformation.hgrid_interpolate (α := α)) grid x y east_band north_band
  let (east, north) := t'2
  return (east * factor, north * factor)

@[nospecialize] def Gen.projections.models.deformation.sample_vertical {α : Type} [Num α] (grids : (Array (Gen.projections.models.grid.Grid α))) (lam : α) (phi : α) : (Except Gen.engine.TransformError α) := do
  let t'1 ← (Gen.projections.models.deformation.pick (α := α)) grids lam phi
  let grid := t'1
  if ¬ (grid.geographic = true) then
    throw Gen.engine.TransformError.OutsideDomain
  let mut grid_x := (lam - grid.west) / grid.res_x
  if lam < grid.west then
    grid_x := ((lam + ((2.0 : α) * (Num.pi : α))) - grid.west) / grid.res_x
  else
    if lam > grid.east then
      grid_x := ((lam - ((2.0 : α) * (Num.pi : α))) - grid.west) / grid.res_x
  let grid_y := (phi - grid.south) / grid.res_y
  let ix := (Gen.projections.models.deformation.trunc_i32 (α := α)) (Num.floor grid_x)
  let iy := (Gen.projections.models.deformation.trunc_i32 (α := α)) (Num.floor grid_y)
  let mut t'2 : Bool := (decide (ix < (0 : Int))) || (decide (iy < (0 : Int)))
  if ¬ t'2 then
    let t'3 ← (Gen.projections.models.deformation.index (α := α)) ix
    t'2 := decide (t'3 ≥ grid.width)
  let mut t'4 : Bool := t'2
  if ¬ t'4 then
    let t'5 ← (Gen.projections.models.deformation.index (α := α)) iy
    t'4 := decide (t'5 ≥ grid.height)
  if t'4 = true then
    throw Gen.engine.TransformError.OutsideGrid
  let t'6 ← (Gen.projections.models.deformation.index (α := α)) ix
  let ix'7 := t'6
  let t'8 ← (Gen.projections.models.deformation.index (α := α)) iy
  let iy'9 := t'8
  let ix2 := if (ix'7 + (1 : Int)) ≥ grid.width then (grid.width - (1 : Int)) else (ix'7 + (1 : Int))
  let iy2 := if (iy'9 + (1 : Int)) ≥ grid.height then (grid.height - (1 : Int)) else (iy'9 + (1 : Int))
  let fx := grid_x - ((Gen.projections.models.deformation.dim (α := α)) ix'7)
  let fy := grid_y - ((Gen.projections.models.deformation.dim (α := α)) iy'9)
  let t'10 ← Rs.okOr (Gen.projections.models.grid.Grid.value (α := α) grid ix'7 iy'9 (0 : Int)) Gen.engine.TransformError.OutsideGrid
  let a := t'10
  let t'11 ← Rs.okOr (Gen.projections.models.grid.Grid.value (α := α) grid ix2 iy'9 (0 : Int)) Gen.engine.TransformError.OutsideGrid
  let b := t'11
  let t'12 ← Rs.okOr (Gen.projections.models.grid.Grid.value (α := α) grid ix'7 iy2 (0 : Int)) Gen.engine.TransformError.OutsideGrid
  let c := t'12
  let t'13 ← Rs.okOr (Gen.projections.models.grid.Grid.value (α := α) grid ix2 iy2 (0 : Int)) Gen.engine.TransformError.OutsideGrid
  let d := t'13
  if (((((Gen.projections.models.deformation.nodata (α := α)) a) = true) ∧ (((Gen.projections.models.deformation.nodata (α := α)) b) = true)) ∧ (((Gen.projections.models.deformation.nodata (α := α)) c) = true)) ∧ (((Gen.projections.models.deformation.nodata (α := α)) d) = true) then
    throw Gen.engine.TransformError.OutsideGrid
  let w00 := ((1.0 : α) - fx) * ((1.0 : α) - fy)
  let w10 := fx * ((1.0 : α) - fy)
  let w01 := ((1.0 : α) - fx) * fy
  let w11 := fx * fy
  let mut value := (0.0 : α)
  let mut weight := (0.0 : α)
  for (valid, sample, sample_weight) in #[(!((Gen.projections.models.deformation.nodata (α := α)) a), a, w00), (!((Gen.projections.models.deformation.nodata (α := α)) b), b, w10), (!((Gen.projections.models.deformation.nodata (α := α)) c), c, w01), (!((Gen.projections.models.deformation.nodata (α := α)) d), d, w11)] do
    if valid = true then
      value := value + (sample * sample_weight)
      weight := weight + sample_weight
  if Num.eq weight (0.0 : α) then
    throw Gen.engine.TransformError.OutsideGrid
  return value / weight

end ProjModel

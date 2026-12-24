-- Written by formal/extract from src/projections/models/deformation.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.projections.models.grid

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.models.deformation.keys {α : Type} [Num α] : (Array String) :=
  #["dt", "t_epoch", "t_obs", "grids", "xy_grids", "z_grids"]

def Gen.projections.models.deformation.REL {α : Type} [Num α] : α :=
  (1.0e-5 : α)

def Gen.projections.models.deformation.TOL {α : Type} [Num α] : α :=
  (1.0e-8 : α)

def Gen.projections.models.deformation.dim {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

def Gen.projections.models.deformation.dim_i {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

def Gen.projections.models.deformation.enu_to_geocentric {α : Type} [Num α] (lam : α) (phi : α) (east : α) (north : α) (up : α) : (α × α × α) :=
  (let sp := Num.sin phi; let cp := Num.cos phi; let sl := Num.sin lam; let cl := Num.cos lam; (((((-sp) * cl) * north) - (sl * east)) + ((cp * cl) * up), ((((-sp) * sl) * north) + (cl * east)) + ((cp * sl) * up), (cp * north) + (sp * up)))

def Gen.projections.models.deformation.i32_width {α : Type} [Num α] (value : Int) : Int :=
  Rs.wrapI 32 value

def Gen.projections.models.deformation.index {α : Type} [Num α] (value : Int) : (Except Gen.engine.TransformError Int) :=
  Except.mapError (fun (_ : Unit) => Gen.engine.TransformError.OutsideGrid) (if 0 ≤ value ∧ value ≤ (2 ^ 64 - 1) then Except.ok value else Except.error ())

def Gen.projections.models.deformation.node {α : Type} [Num α] (grid : (Gen.projections.models.grid.Grid α)) (x : Int) (y : Int) (east_band : Int) (north_band : Int) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← Rs.okOr (Gen.projections.models.grid.Grid.value (α := α) grid x y east_band) Gen.engine.TransformError.OutsideGrid
  let t'2 ← Rs.okOr (Gen.projections.models.grid.Grid.value (α := α) grid x y north_band) Gen.engine.TransformError.OutsideGrid
  return (t'1, t'2)

def Gen.projections.models.deformation.trunc_i32 {α : Type} [Num α] (value : α) : Int :=
  Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) value

def Gen.projections.models.deformation.hgrid_interpolate {α : Type} [Num α] (grid : (Gen.projections.models.grid.Grid α)) (x : α) (y : α) (east_band : Int) (north_band : Int) : (Except Gen.engine.TransformError (α × α)) := do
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

def Gen.projections.models.deformation.horizontal_layout {α : Type} [Num α] (grid : (Gen.projections.models.grid.Grid α)) : (Int × Int × α) := Id.run do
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

def Gen.projections.models.deformation.nodata {α : Type} [Num α] (value : α) : Bool :=
  ((decide (value > (1000.0 : α))) || (decide (value < (-1000.0 : α)))) || (decide (Num.eq value (-88.88880 : α)))

def Gen.projections.models.deformation.pick {α : Type} [Num α] (grids : (Array (Gen.projections.models.grid.Grid α))) (lam : α) (phi : α) : (Except Gen.engine.TransformError (Gen.projections.models.grid.Grid α)) :=
  Rs.okOr (grids.find? (fun (grid : (Gen.projections.models.grid.Grid α)) => (let eps := (grid.res_x + grid.res_y) * (Gen.projections.models.deformation.REL (α := α) : α); Gen.projections.models.grid.Grid.contains (α := α) grid lam phi eps))) Gen.engine.TransformError.OutsideGrid

def Gen.projections.models.deformation.sample_horizontal {α : Type} [Num α] (grids : (Array (Gen.projections.models.grid.Grid α))) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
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

end ProjModel

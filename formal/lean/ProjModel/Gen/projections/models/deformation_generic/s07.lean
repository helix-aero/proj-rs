-- Written by formal/extract from src/projections/models/deformation_generic.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.gridshift.public'.s06
import ProjModel.Gen.projections.models.deformation.s00
import ProjModel.Gen.projections.models.deformation.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.models.deformation_generic.bilinear3 {α : Type} [Num α] (grid : (Gen.projections.gridshift.public'.Grid α)) (lam : α) (phi : α) (bands : (Array Int)) : (Except Gen.engine.TransformError (α × α × α)) := do
  let extent := Gen.projections.gridshift.public'.Grid.extent (α := α) grid
  if ¬ (extent.is_geographic = true) then
    throw Gen.engine.TransformError.OutsideDomain
  let mut grid_x := (lam - extent.west) / extent.res_x
  if lam < extent.west then
    grid_x := ((lam + ((2.0 : α) * (Num.pi : α))) - extent.west) / extent.res_x
  else
    if lam > extent.east then
      grid_x := ((lam - ((2.0 : α) * (Num.pi : α))) - extent.west) / extent.res_x
  let grid_y := (phi - extent.south) / extent.res_y
  let t'1 ← (Gen.projections.models.deformation.index (α := α)) ((Gen.projections.models.deformation.trunc_i32 (α := α)) grid_x)
  let ix := t'1
  let t'2 ← (Gen.projections.models.deformation.index (α := α)) ((Gen.projections.models.deformation.trunc_i32 (α := α)) grid_y)
  let iy := t'2
  if (ix ≥ (Gen.projections.gridshift.public'.Grid.width (α := α) grid)) ∨ (iy ≥ (Gen.projections.gridshift.public'.Grid.height (α := α) grid)) then
    throw Gen.engine.TransformError.OutsideGrid
  let ix2 := Rs.imin (ix + (1 : Int)) ((Gen.projections.gridshift.public'.Grid.width (α := α) grid) - (1 : Int))
  let iy2 := Rs.imin (iy + (1 : Int)) ((Gen.projections.gridshift.public'.Grid.height (α := α) grid) - (1 : Int))
  let corner := (fun x y => (do
          let mut out := Array.replicate (Int.toNat (3 : Int)) (0.0 : α)
          for t'4 in Rs.rangeI 0 (Rs.imin (Int.ofNat out.size) (Int.ofNat bands.size)) do
            let t'7 := t'4
            let band := Rs.idx bands t'4
            let t'8 ← Rs.okOr (Option.map (fun x => x) (Gen.projections.gridshift.public'.Grid.value_at (α := α) grid x y band)) Gen.engine.TransformError.OutsideGrid
            out := Rs.setIdx out t'7 t'8
          return out))
  let t'9 ← corner ix iy
  let c00 := t'9
  let t'10 ← corner ix2 iy
  let c10 := t'10
  let t'11 ← corner ix iy2
  let c01 := t'11
  let t'12 ← corner ix2 iy2
  let c11 := t'12
  let frct_x := grid_x - ((Gen.projections.models.deformation.dim (α := α)) ix)
  let frct_y := grid_y - ((Gen.projections.models.deformation.dim (α := α)) iy)
  let m10 := frct_x * ((1.0 : α) - frct_y)
  let m11 := frct_x * frct_y
  let m01 := ((1.0 : α) - frct_x) * frct_y
  let m00 := ((1.0 : α) - frct_x) * ((1.0 : α) - frct_y)
  let mix := fun (band : Int) => (((m00 * (Rs.idx c00 band)) + (m10 * (Rs.idx c10 band))) + (m01 * (Rs.idx c01 band))) + (m11 * (Rs.idx c11 band))
  return (mix (0 : Int), mix (1 : Int), mix (2 : Int))

def Gen.projections.models.deformation_generic.velocity_bands {α : Type} [Num α] (grid : (Gen.projections.gridshift.public'.Grid α)) : (Except Gen.engine.TransformError (Int × Int × Int)) := do
  let (east, north, up) := ((0 : Int), (1 : Int), (2 : Int))
  let mut east := east
  let mut north := north
  let mut up := up
  for sample in Rs.rangeI (0 : Int) (Gen.projections.gridshift.public'.Grid.samples_per_pixel (α := α) grid) do
    match Gen.projections.gridshift.public'.Grid.description (α := α) grid sample with
    | "east_velocity" =>
      east := sample
    | "north_velocity" =>
      north := sample
    | "up_velocity" =>
      up := sample
    | _ =>
      pure ()
  let unit := Gen.projections.gridshift.public'.Grid.unit (α := α) grid east
  if (¬ (unit.isEmpty = true)) ∧ (unit ≠ "millimetres per year") then
    throw Gen.engine.TransformError.OutsideDomain
  return (east, north, up)

def Gen.projections.models.deformation_generic.sample {α : Type} [Num α] (sets : (Array (Gen.projections.gridshift.public'.GenericShiftGridSet α))) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α × α)) := do
  let t'1 ← Rs.okOr (sets.findSome? (fun (set : (Gen.projections.gridshift.public'.GenericShiftGridSet α)) => Gen.projections.gridshift.public'.GenericShiftGridSet.grid_at (α := α) set lam phi)) Gen.engine.TransformError.OutsideGrid
  let grid := t'1
  if (Gen.projections.gridshift.public'.Grid.is_null_grid (α := α) grid) = true then
    return ((0.0 : α), (0.0 : α), (0.0 : α))
  let t'2 ← (Gen.projections.models.deformation_generic.velocity_bands (α := α)) grid
  let (east, north, up) := t'2
  (Gen.projections.models.deformation_generic.bilinear3 (α := α)) grid lam phi #[east, north, up]

end ProjModel

-- Written by formal/extract from src/proj/bounds.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.proj.bounds.s00
import ProjModel.Gen.proj.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.bounds.latitude_error {α : Type} [Num α] : Gen.proj.ProjError :=
  Gen.proj.ProjError.Conversion "latitude max < latitude min."

@[nospecialize] def Gen.proj.bounds.walk {α : Type} [Num α] (forward : (α → α → α → (α × α × α))) (backward : (α → α → α → (α × α × α))) (sides : Gen.proj.bounds.Sides) (min' : (Array α)) (max' : (Array α)) (densify : Int) (dims : Gen.proj.bounds.Dims) : (Except Gen.proj.ProjError ((Array α) × (Array α))) := do
  let t'1 := min'
  let xmin := Rs.idx t'1 0
  let ymin := Rs.idx t'1 1
  let zmin := Rs.idx t'1 2
  let t'2 := max'
  let xmax := Rs.idx t'2 0
  let ymax := Rs.idx t'2 1
  let zmax := Rs.idx t'2 2
  let side := densify + (1 : Int)
  let side_f := (Gen.proj.bounds.index_f64 (α := α)) side
  let mut t'3 : α := default
  if (sides.degree_input = true) ∧ (xmax < xmin) then
    if sides.input_order ≠ Gen.proj.bounds.Order.LonLat then
      throw (Gen.proj.bounds.latitude_error (α := α))
    t'3 := ((xmax - xmin) + (360.0 : α)) / side_f
  else
    t'3 := (xmax - xmin) / side_f
  let delta_x := t'3
  let mut t'4 : α := default
  if (sides.degree_input = true) ∧ (ymax < ymin) then
    if sides.input_order = Gen.proj.bounds.Order.LonLat then
      throw (Gen.proj.bounds.latitude_error (α := α))
    t'4 := ((ymax - ymin) + (360.0 : α)) / side_f
  else
    t'4 := (ymax - ymin) / side_f
  let delta_y := t'4
  let north := sides.degree_output && ((Gen.proj.bounds.pole_in_box (α := α)) backward sides.output_order (90.0 : α) #[xmin, ymin, xmax, ymax])
  let south := sides.degree_output && ((Gen.proj.bounds.pole_in_box (α := α)) backward sides.output_order (-90.0 : α) #[xmin, ymin, xmax, ymax])
  let (start_min, start_max) := match dims with | Gen.proj.bounds.Dims.Two => ((Gen.proj.bounds.HUGE (α := α) : α), -(Gen.proj.bounds.HUGE (α := α) : α)) | Gen.proj.bounds.Dims.Three => ((1.7976931348623157e308 : α), (-1.7976931348623157e308 : α))
  let mut out_min := Array.replicate (Int.toNat (3 : Int)) start_min
  let mut out_max := Array.replicate (Int.toNat (3 : Int)) start_max
  let planes := match dims with | Gen.proj.bounds.Dims.Two => #[(0.0 : α)] | Gen.proj.bounds.Dims.Three => #[zmin, zmax]
  if sides.input_geocentric = true then
    let mut x : (Array α) := #[]
    let mut y : (Array α) := #[]
    let mut z : (Array α) := #[]
    for z0 in #[zmin, zmax] do
      for i in Rs.rangeI (0 : Int) side do
        let fi := (Gen.proj.bounds.index_f64 (α := α)) i
        x := x.push xmin
        y := y.push (ymax - (fi * delta_y))
        z := z.push z0
      for i in Rs.rangeI (0 : Int) side do
        let fi := (Gen.proj.bounds.index_f64 (α := α)) i
        x := x.push (xmin + (fi * delta_x))
        y := y.push ymin
        z := z.push z0
      for i in Rs.rangeI (0 : Int) side do
        let fi := (Gen.proj.bounds.index_f64 (α := α)) i
        x := x.push xmax
        y := y.push (ymin + (fi * delta_y))
        z := z.push z0
      for i in Rs.rangeI (0 : Int) side do
        let fi := (Gen.proj.bounds.index_f64 (α := α)) i
        x := x.push (xmax - (fi * delta_x))
        y := y.push ymax
        z := z.push z0
    let delta_z := (zmax - zmin) / side_f
    for (xe, ye) in #[(xmin, ymin), (xmin, ymax), (xmax, ymin), (xmax, ymax)] do
      for i in Rs.rangeI (0 : Int) side do
        x := x.push xe
        y := y.push ye
        z := z.push (zmin + (((Gen.proj.bounds.index_f64 (α := α)) i) * delta_z))
    let (t'6, t'7, t'8) := Gen.proj.bounds.map_all (α := α) forward x y z
    x := t'6
    y := t'7
    z := t'8
    for (axis, values) in #[x, y, z].mapIdx fun k x => ((k : Int), x) do
      out_min := Rs.setIdx out_min axis ((Gen.proj.bounds.cmin (α := α)) (Rs.idx out_min axis) ((Gen.proj.bounds.simple_min (α := α)) values))
      out_max := Rs.setIdx out_max axis ((Gen.proj.bounds.cmax (α := α)) (Rs.idx out_max axis) ((Gen.proj.bounds.simple_max (α := α)) values))
    return (out_min, out_max)
  for z0 in planes do
    let mut x := Array.replicate (Int.toNat ((4 : Int) * side)) (0.0 : α)
    let mut y := Array.replicate (Int.toNat ((4 : Int) * side)) (0.0 : α)
    let mut z := Array.replicate (Int.toNat ((4 : Int) * side)) z0
    for i in Rs.rangeI (0 : Int) side do
      let fi := (Gen.proj.bounds.index_f64 (α := α)) i
      y := Rs.setIdx y i (ymax - (fi * delta_y))
      x := Rs.setIdx x i xmin
      y := Rs.setIdx y (i + side) ymin
      x := Rs.setIdx x (i + side) (xmin + (fi * delta_x))
      y := Rs.setIdx y (i + ((2 : Int) * side)) (ymin + (fi * delta_y))
      x := Rs.setIdx x (i + ((2 : Int) * side)) xmax
      y := Rs.setIdx y (i + ((3 : Int) * side)) ymax
      x := Rs.setIdx x (i + ((3 : Int) * side)) (xmax - (fi * delta_x))
    let (t'10, t'11, t'12) := Gen.proj.bounds.map_all (α := α) forward x y z
    x := t'10
    y := t'11
    z := t'12
    if (sides.degree_output = true) ∧ (sides.output_order = Gen.proj.bounds.Order.LatLon) then
      let t'13 := x
      x := y
      y := t'13
    let mut crossed_antimeridian := false
    if ¬ (sides.degree_output = true) then
      out_min := Rs.setIdx out_min (0 : Int) ((Gen.proj.bounds.cmin (α := α)) (Rs.idx out_min (0 : Int)) ((Gen.proj.bounds.simple_min (α := α)) x))
      out_max := Rs.setIdx out_max (0 : Int) ((Gen.proj.bounds.cmax (α := α)) (Rs.idx out_max (0 : Int)) ((Gen.proj.bounds.simple_max (α := α)) x))
      out_min := Rs.setIdx out_min (1 : Int) ((Gen.proj.bounds.cmin (α := α)) (Rs.idx out_min (1 : Int)) ((Gen.proj.bounds.simple_min (α := α)) y))
      out_max := Rs.setIdx out_max (1 : Int) ((Gen.proj.bounds.cmax (α := α)) (Rs.idx out_max (1 : Int)) ((Gen.proj.bounds.simple_max (α := α)) y))
    else
      if north = true then
        out_min := Rs.setIdx out_min (0 : Int) (-180.0 : α)
        out_max := Rs.setIdx out_max (0 : Int) (180.0 : α)
        out_min := Rs.setIdx out_min (1 : Int) ((Gen.proj.bounds.cmin (α := α)) (Rs.idx out_min (1 : Int)) ((Gen.proj.bounds.simple_min (α := α)) y))
        out_max := Rs.setIdx out_max (1 : Int) (90.0 : α)
      else
        if south = true then
          out_min := Rs.setIdx out_min (0 : Int) (-180.0 : α)
          out_max := Rs.setIdx out_max (0 : Int) (180.0 : α)
          out_min := Rs.setIdx out_min (1 : Int) (-90.0 : α)
          out_max := Rs.setIdx out_max (1 : Int) ((Gen.proj.bounds.cmax (α := α)) (Rs.idx out_max (1 : Int)) ((Gen.proj.bounds.simple_max (α := α)) y))
        else
          out_min := Rs.setIdx out_min (0 : Int) ((Gen.proj.bounds.cmin (α := α)) (Rs.idx out_min (0 : Int)) ((Gen.proj.bounds.antimeridian_min (α := α)) x))
          out_max := Rs.setIdx out_max (0 : Int) ((Gen.proj.bounds.cmax (α := α)) (Rs.idx out_max (0 : Int)) ((Gen.proj.bounds.antimeridian_max (α := α)) x))
          crossed_antimeridian := decide ((Rs.idx out_min (0 : Int)) > (Rs.idx out_max (0 : Int)))
          out_min := Rs.setIdx out_min (1 : Int) ((Gen.proj.bounds.cmin (α := α)) (Rs.idx out_min (1 : Int)) ((Gen.proj.bounds.simple_min (α := α)) y))
          out_max := Rs.setIdx out_max (1 : Int) ((Gen.proj.bounds.cmax (α := α)) (Rs.idx out_max (1 : Int)) ((Gen.proj.bounds.simple_max (α := α)) y))
    out_min := Rs.setIdx out_min (2 : Int) ((Gen.proj.bounds.cmin (α := α)) (Rs.idx out_min (2 : Int)) ((Gen.proj.bounds.simple_min (α := α)) z))
    out_max := Rs.setIdx out_max (2 : Int) ((Gen.proj.bounds.cmax (α := α)) (Rs.idx out_max (2 : Int)) ((Gen.proj.bounds.simple_max (α := α)) z))
    if (sides.degree_output = true) ∧ (sides.output_order = Gen.proj.bounds.Order.LatLon) then
      out_min := Rs.setIdx (Rs.setIdx out_min (0 : Int) (Rs.idx out_min (1 : Int))) (1 : Int) (Rs.idx out_min (0 : Int))
      out_max := Rs.setIdx (Rs.setIdx out_max (0 : Int) (Rs.idx out_max (1 : Int))) (1 : Int) (Rs.idx out_max (0 : Int))
    if ¬ (crossed_antimeridian = true) then
      for j in Rs.rangeI (1 : Int) (side - (1 : Int)) do
        let fj := (Gen.proj.bounds.index_f64 (α := α)) j
        let mut xs := (Rs.rangeI (0 : Int) side).map (fun (i : Int) => xmin + (((Gen.proj.bounds.index_f64 (α := α)) i) * delta_x))
        let mut ys := Array.replicate (Int.toNat side) (ymin + (fj * delta_y))
        let mut zs := Array.replicate (Int.toNat side) z0
        let (t'15, t'16, t'17) := Gen.proj.bounds.map_all (α := α) forward xs ys zs
        xs := t'15
        ys := t'16
        zs := t'17
        for i in Rs.rangeI (0 : Int) side do
          if ((Num.isFinite (Rs.idx xs i)) = true) ∧ ((Num.isFinite (Rs.idx ys i)) = true) then
            out_min := Rs.setIdx out_min (0 : Int) ((Gen.proj.bounds.cmin (α := α)) (Rs.idx out_min (0 : Int)) (Rs.idx xs i))
            out_max := Rs.setIdx out_max (0 : Int) ((Gen.proj.bounds.cmax (α := α)) (Rs.idx out_max (0 : Int)) (Rs.idx xs i))
            out_min := Rs.setIdx out_min (1 : Int) ((Gen.proj.bounds.cmin (α := α)) (Rs.idx out_min (1 : Int)) (Rs.idx ys i))
            out_max := Rs.setIdx out_max (1 : Int) ((Gen.proj.bounds.cmax (α := α)) (Rs.idx out_max (1 : Int)) (Rs.idx ys i))
            out_min := Rs.setIdx out_min (2 : Int) ((Gen.proj.bounds.cmin (α := α)) (Rs.idx out_min (2 : Int)) (Rs.idx zs i))
            out_max := Rs.setIdx out_max (2 : Int) ((Gen.proj.bounds.cmax (α := α)) (Rs.idx out_max (2 : Int)) (Rs.idx zs i))
  return (out_min, out_max)

end ProjModel

-- Written by formal/extract from src/iso19111/alternatives_index.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.alternatives_index.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.alternatives_index.is_empty {α : Type} [Num α] (bounds : (Gen.iso19111.alternatives.Bounds α)) : Bool :=
  !((decide (bounds.min_x ≤ bounds.max_x)) && (decide (bounds.min_y ≤ bounds.max_y)))

@[nospecialize] def Gen.iso19111.alternatives_index.BoxIndex.build {α : Type} [Num α] (boxes : (Array ((Gen.iso19111.alternatives.Bounds α) × Gen.iso19111.alternatives.DegreeOrder))) : (Gen.iso19111.alternatives_index.BoxIndex α) := Id.run do
  let (min_x, max_x, min_y, max_y) := ((Num.infinity : α), (-Num.infinity : α), (Num.infinity : α), (-Num.infinity : α))
  let mut min_x := min_x
  let mut max_x := max_x
  let mut min_y := min_y
  let mut max_y := max_y
  for (bounds, _) in boxes.filter (fun ((bounds, _) : ((Gen.iso19111.alternatives.Bounds α) × Gen.iso19111.alternatives.DegreeOrder)) => !((Gen.iso19111.alternatives_index.is_empty (α := α)) bounds)) do
    for value in #[bounds.min_x, bounds.max_x] do
      if (Num.abs value) ≤ (Gen.iso19111.alternatives_index.EXTENT_LIMIT (α := α) : α) then
        min_x := Num.min min_x value
        max_x := Num.max max_x value
    for value in #[bounds.min_y, bounds.max_y] do
      if (Num.abs value) ≤ (Gen.iso19111.alternatives_index.EXTENT_LIMIT (α := α) : α) then
        min_y := Num.min min_y value
        max_y := Num.max max_y value
  if min_x > max_x then
    (min_x, max_x) := ((0.0 : α), (0.0 : α))
  if min_y > max_y then
    (min_y, max_y) := ((0.0 : α), (0.0 : α))
  let x_scale := (Gen.iso19111.alternatives_index.scale (α := α)) min_x max_x (Gen.iso19111.alternatives_index.COLUMNS_F (α := α) : α)
  let y_scale := (Gen.iso19111.alternatives_index.scale (α := α)) min_y max_y (Gen.iso19111.alternatives_index.ROWS_F (α := α) : α)
  let span := fun (bounds : (Gen.iso19111.alternatives.Bounds α)) => (Rs.rangeI ((Gen.iso19111.alternatives_index.cell (α := α)) bounds.min_x min_x x_scale (Gen.iso19111.alternatives_index.COLUMNS_F (α := α) : α)) (((Gen.iso19111.alternatives_index.cell (α := α)) bounds.max_x min_x x_scale (Gen.iso19111.alternatives_index.COLUMNS_F (α := α) : α)) + 1), Rs.rangeI ((Gen.iso19111.alternatives_index.cell (α := α)) bounds.min_y min_y y_scale (Gen.iso19111.alternatives_index.ROWS_F (α := α) : α)) (((Gen.iso19111.alternatives_index.cell (α := α)) bounds.max_y min_y y_scale (Gen.iso19111.alternatives_index.ROWS_F (α := α) : α)) + 1))
  let mut offsets := Array.replicate (Int.toNat (((Gen.iso19111.alternatives_index.COLUMNS (α := α) : Int) * (Gen.iso19111.alternatives_index.ROWS (α := α) : Int)) + (1 : Int))) (0 : Int)
  for (bounds, _) in boxes.filter (fun ((bounds, _) : ((Gen.iso19111.alternatives.Bounds α) × Gen.iso19111.alternatives.DegreeOrder)) => !((Gen.iso19111.alternatives_index.is_empty (α := α)) bounds)) do
    let (columns, rows) := span bounds
    for row in rows do
      for column in columns do
        offsets := Rs.setIdx offsets (((row * (Gen.iso19111.alternatives_index.COLUMNS (α := α) : Int)) + column) + (1 : Int)) ((Rs.idx offsets (((row * (Gen.iso19111.alternatives_index.COLUMNS (α := α) : Int)) + column) + (1 : Int))) + (1 : Int))
  for slot in Rs.rangeI (1 : Int) (Int.ofNat offsets.size) do
    offsets := Rs.setIdx offsets slot ((Rs.idx offsets slot) + (Rs.idx offsets (slot - (1 : Int))))
  let mut fill := offsets
  let mut entries := Array.replicate (Int.toNat (Rs.idx offsets ((Int.ofNat offsets.size) - (1 : Int)))) (0 : Int)
  for (index, (bounds, _)) in boxes.mapIdx fun k x => ((k : Int), x) do
    if ((Gen.iso19111.alternatives_index.is_empty (α := α)) bounds) = true then
      continue
    let (columns, rows) := span bounds
    for row in rows do
      for column in columns do
        let at' := (row * (Gen.iso19111.alternatives_index.COLUMNS (α := α) : Int)) + column
        entries := Rs.setIdx entries (Rs.idx fill at') index
        fill := Rs.setIdx fill at' ((Rs.idx fill at') + (1 : Int))
  return ({ min_x := min_x, min_y := min_y, x_scale := x_scale, y_scale := y_scale, offsets := offsets, entries := entries, any_lon_lat := boxes.any (fun ((_, order) : ((Gen.iso19111.alternatives.Bounds α) × Gen.iso19111.alternatives.DegreeOrder)) => order.lon_lat), any_lat_lon := boxes.any (fun ((_, order) : ((Gen.iso19111.alternatives.Bounds α) × Gen.iso19111.alternatives.DegreeOrder)) => order.lat_lon) } : (Gen.iso19111.alternatives_index.BoxIndex α))

@[nospecialize] def Gen.iso19111.alternatives_index.BoxIndex.candidates {α : Type} [Num α] (self : (Gen.iso19111.alternatives_index.BoxIndex α)) (x : α) (y : α) : (Option (Array Int)) := Id.run do
  if ((Num.isNan x) = true) ∨ ((Num.isNan y) = true) then
    return none
  if ((self.any_lon_lat = true) ∧ (¬ Num.eq ((Gen.iso19111.alternatives.normalize_longitude (α := α)) x) x)) ∨ ((self.any_lat_lon = true) ∧ (¬ Num.eq ((Gen.iso19111.alternatives.normalize_longitude (α := α)) y) y)) then
    return none
  let column := (Gen.iso19111.alternatives_index.cell (α := α)) x self.min_x self.x_scale (Gen.iso19111.alternatives_index.COLUMNS_F (α := α) : α)
  let row := (Gen.iso19111.alternatives_index.cell (α := α)) y self.min_y self.y_scale (Gen.iso19111.alternatives_index.ROWS_F (α := α) : α)
  let slot := (row * (Gen.iso19111.alternatives_index.COLUMNS (α := α) : Int)) + column
  return some (Rs.slice self.entries (Rs.idx self.offsets slot) (Rs.idx self.offsets (slot + (1 : Int))))

end ProjModel

-- Written by formal/extract from src/iso19111/alternatives_index.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.alternatives_index.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

opaque Gen.iso19111.alternatives_index.BoxIndex.build {α : Type} [Num α] (a0 : (Array ((Gen.iso19111.alternatives.Bounds α) × Gen.iso19111.alternatives.DegreeOrder))) : (Gen.iso19111.alternatives_index.BoxIndex α)

def Gen.iso19111.alternatives_index.BoxIndex.candidates {α : Type} [Num α] (self : (Gen.iso19111.alternatives_index.BoxIndex α)) (x : α) (y : α) : (Option (Array Int)) := Id.run do
  if ((Num.isNan x) = true) ∨ ((Num.isNan y) = true) then
    return none
  if ((self.any_lon_lat = true) ∧ (¬ Num.eq ((Gen.iso19111.alternatives.normalize_longitude (α := α)) x) x)) ∨ ((self.any_lat_lon = true) ∧ (¬ Num.eq ((Gen.iso19111.alternatives.normalize_longitude (α := α)) y) y)) then
    return none
  let column := (Gen.iso19111.alternatives_index.cell (α := α)) x self.min_x self.x_scale (Gen.iso19111.alternatives_index.COLUMNS_F (α := α) : α)
  let row := (Gen.iso19111.alternatives_index.cell (α := α)) y self.min_y self.y_scale (Gen.iso19111.alternatives_index.ROWS_F (α := α) : α)
  let slot := (row * (Gen.iso19111.alternatives_index.COLUMNS (α := α) : Int)) + column
  return some (Rs.slice self.entries (Rs.idx self.offsets slot) (Rs.idx self.offsets (slot + (1 : Int))))

def Gen.iso19111.alternatives_index.is_empty {α : Type} [Num α] (bounds : (Gen.iso19111.alternatives.Bounds α)) : Bool :=
  !((decide (bounds.min_x ≤ bounds.max_x)) && (decide (bounds.min_y ≤ bounds.max_y)))

end ProjModel

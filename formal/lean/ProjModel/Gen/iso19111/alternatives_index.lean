-- Written by formal/extract from src/iso19111/alternatives_index.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.alternatives_index.BoxIndex (α : Type) where
  min_x : α
  min_y : α
  x_scale : α
  y_scale : α
  offsets : (Array Int)
  entries : (Array Int)
  any_lon_lat : Bool
  any_lat_lon : Bool
deriving Inhabited

def Gen.iso19111.alternatives_index.COLUMNS {α : Type} [Num α] : Int :=
  (48 : Int)

def Gen.iso19111.alternatives_index.COLUMNS_F {α : Type} [Num α] : α :=
  (48.0 : α)

def Gen.iso19111.alternatives_index.ROWS_F {α : Type} [Num α] : α :=
  (24.0 : α)

def Gen.iso19111.alternatives_index.cell {α : Type} [Num α] (value : α) (origin : α) (scale : α) (count : α) : Int :=
  Rs.satInt 0 (2 ^ 64 - 1) (Rs.clampF (Num.floor ((value - origin) * scale)) (0.0 : α) (count - (1.0 : α)))

def Gen.iso19111.alternatives_index.BoxIndex.candidates {α : Type} [Num α] (self : (Gen.iso19111.alternatives_index.BoxIndex α)) (x : α) (y : α) : (Option (Array Int)) := Id.run do
  if ((Num.isNan x) = true) ∨ ((Num.isNan y) = true) then
    return none
  if ((self.any_lon_lat = true) ∧ (¬ Num.eq ((Gen.iso19111.alternatives.normalize_longitude (α := α)) x) x)) ∨ ((self.any_lat_lon = true) ∧ (¬ Num.eq ((Gen.iso19111.alternatives.normalize_longitude (α := α)) y) y)) then
    return none
  let column := (Gen.iso19111.alternatives_index.cell (α := α)) x self.min_x self.x_scale (Gen.iso19111.alternatives_index.COLUMNS_F (α := α) : α)
  let row := (Gen.iso19111.alternatives_index.cell (α := α)) y self.min_y self.y_scale (Gen.iso19111.alternatives_index.ROWS_F (α := α) : α)
  let slot := (row * (Gen.iso19111.alternatives_index.COLUMNS (α := α) : Int)) + column
  return some (Rs.slice self.entries (Rs.idx self.offsets slot) (Rs.idx self.offsets (slot + (1 : Int))))

def Gen.iso19111.alternatives_index.EXTENT_LIMIT {α : Type} [Num α] : α :=
  (1.0e8 : α)

def Gen.iso19111.alternatives_index.ROWS {α : Type} [Num α] : Int :=
  (24 : Int)

def Gen.iso19111.alternatives_index.is_empty {α : Type} [Num α] (bounds : (Gen.iso19111.alternatives.Bounds α)) : Bool :=
  !((decide (bounds.min_x ≤ bounds.max_x)) && (decide (bounds.min_y ≤ bounds.max_y)))

def Gen.iso19111.alternatives_index.scale {α : Type} [Num α] (min' : α) (max' : α) (count : α) : α :=
  if (max' > min') ∧ ((Num.isFinite (max' - min')) = true) then (count / (max' - min')) else (0.0 : α)

end ProjModel

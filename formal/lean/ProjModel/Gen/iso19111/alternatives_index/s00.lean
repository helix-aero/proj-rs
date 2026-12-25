-- Written by formal/extract from src/iso19111/alternatives_index.rs. Do not edit.
import ProjModel.World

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

@[nospecialize] def Gen.iso19111.alternatives_index.COLUMNS {α : Type} [Num α] : Int :=
  (48 : Int)

@[nospecialize] def Gen.iso19111.alternatives_index.COLUMNS_F {α : Type} [Num α] : α :=
  (48.0 : α)

@[nospecialize] def Gen.iso19111.alternatives_index.EXTENT_LIMIT {α : Type} [Num α] : α :=
  (1.0e8 : α)

@[nospecialize] def Gen.iso19111.alternatives_index.ROWS {α : Type} [Num α] : Int :=
  (24 : Int)

@[nospecialize] def Gen.iso19111.alternatives_index.ROWS_F {α : Type} [Num α] : α :=
  (24.0 : α)

@[nospecialize] def Gen.iso19111.alternatives_index.cell {α : Type} [Num α] (value : α) (origin : α) (scale : α) (count : α) : Int :=
  Rs.satInt 0 (2 ^ 64 - 1) (Rs.clampF (Num.floor ((value - origin) * scale)) (0.0 : α) (count - (1.0 : α)))

@[nospecialize] def Gen.iso19111.alternatives_index.scale {α : Type} [Num α] (min' : α) (max' : α) (count : α) : α :=
  if (max' > min') ∧ ((Num.isFinite (max' - min')) = true) then (count / (max' - min')) else (0.0 : α)

end ProjModel

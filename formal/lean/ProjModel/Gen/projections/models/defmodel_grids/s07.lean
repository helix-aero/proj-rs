-- Written by formal/extract from src/projections/models/defmodel_grids.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.gridshift.public'.s06

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.models.defmodel_grids.ShiftGridNode (α : Type) where
  set : (Gen.projections.gridshift.public'.GenericShiftGridSet α)
  id' : (Option Int)
deriving Inhabited

structure Gen.projections.models.defmodel_grids.ShiftGridFile (α : Type) where
  set : (Gen.projections.gridshift.public'.GenericShiftGridSet α)
  null : (Option (Gen.projections.models.defmodel_grids.ShiftGridNode α))
  grids : (Array (Option (Gen.projections.models.defmodel_grids.ShiftGridNode α)))
deriving Inhabited

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridFile.grid_at {α : Type} [Num α] (self : (Gen.projections.models.defmodel_grids.ShiftGridFile α)) (x : α) (y : α) : (Option (Gen.projections.models.defmodel_grids.ShiftGridNode α)) := do
  let t'1 ← Gen.projections.gridshift.public'.GenericShiftGridSet.grid_id_at (α := α) self.set x y
  let id' := t'1
  let mut t'2 : (Option (Gen.projections.models.defmodel_grids.ShiftGridNode α)) := default
  match id' with
  | none =>
    t'2 := self.null
  | some index =>
    let t'5 ← Rs.getO self.grids index
    t'2 := t'5
  let cell := t'2
  some (cell.getD ((fun (_ : Unit) => ({ set := self.set, id' := id' } : (Gen.projections.models.defmodel_grids.ShiftGridNode α))) ()))

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridNode.grid {α : Type} [Num α] (self : (Gen.projections.models.defmodel_grids.ShiftGridNode α)) : (Gen.projections.gridshift.public'.Grid α) :=
  Gen.projections.gridshift.public'.GenericShiftGridSet.grid_by_id (α := α) self.set self.id'

@[nospecialize] def Gen.projections.models.defmodel_grids.band_pair {α : Type} [Num α] (grid : (Gen.projections.gridshift.public'.Grid α)) : (Option (Int × Int)) := Id.run do
  let samples := Gen.projections.gridshift.public'.Grid.samples_per_pixel (α := α) grid
  if samples < (2 : Int) then
    return none
  let mut x := (0 : Int)
  let mut y := (1 : Int)
  let mut found := false
  let mut any := false
  for sample in Rs.rangeI (0 : Int) samples do
    let desc := Gen.projections.gridshift.public'.Grid.description (α := α) grid sample
    if ¬ (desc.isEmpty = true) then
      any := true
    if desc = "east_offset" then
      x := sample
      found := true
    else
      if desc = "north_offset" then
        y := sample
  let have_y := (Rs.rangeI (0 : Int) samples).any (fun (sample : Int) => decide ((Gen.projections.gridshift.public'.Grid.description (α := α) grid sample) = "north_offset"))
  if (any = true) ∧ ((¬ (found = true)) ∨ (¬ (have_y = true))) then
    return none
  let unit := Gen.projections.gridshift.public'.Grid.unit (α := α) grid x
  if ((¬ (unit.isEmpty = true)) ∧ (unit ≠ "degree")) ∧ (unit ≠ "metre") then
    return none
  return some (x, y)

@[nospecialize] def Gen.projections.models.defmodel_grids.band_z {α : Type} [Num α] (grid : (Gen.projections.gridshift.public'.Grid α)) : (Option Int) := Id.run do
  let samples := Gen.projections.gridshift.public'.Grid.samples_per_pixel (α := α) grid
  if samples = (1 : Int) then
    return some (0 : Int)
  if (samples < (3 : Int)) ∧ ((Gen.projections.gridshift.public'.Grid.description (α := α) grid (0 : Int)) ≠ "vertical_offset") then
    return none
  let mut sample_z := (2 : Int)
  let mut any := false
  let mut found := false
  for sample in Rs.rangeI (0 : Int) samples do
    let desc := Gen.projections.gridshift.public'.Grid.description (α := α) grid sample
    if ¬ (desc.isEmpty = true) then
      any := true
    if desc = "vertical_offset" then
      sample_z := sample
      found := true
  if (any = true) ∧ (¬ (found = true)) then
    return none
  let unit := Gen.projections.gridshift.public'.Grid.unit (α := α) grid sample_z
  if (¬ (unit.isEmpty = true)) ∧ (unit ≠ "metre") then
    return none
  return some sample_z

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridNode.height {α : Type} [Num α] (self : (Gen.projections.models.defmodel_grids.ShiftGridNode α)) : Int :=
  Gen.projections.gridshift.public'.Grid.height (α := α) (Gen.projections.models.defmodel_grids.ShiftGridNode.grid (α := α) self)

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridNode.min_x {α : Type} [Num α] (self : (Gen.projections.models.defmodel_grids.ShiftGridNode α)) : α :=
  (Gen.projections.gridshift.public'.Grid.extent (α := α) (Gen.projections.models.defmodel_grids.ShiftGridNode.grid (α := α) self)).west

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridNode.min_y {α : Type} [Num α] (self : (Gen.projections.models.defmodel_grids.ShiftGridNode α)) : α :=
  (Gen.projections.gridshift.public'.Grid.extent (α := α) (Gen.projections.models.defmodel_grids.ShiftGridNode.grid (α := α) self)).south

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridNode.res_x {α : Type} [Num α] (self : (Gen.projections.models.defmodel_grids.ShiftGridNode α)) : α :=
  (Gen.projections.gridshift.public'.Grid.extent (α := α) (Gen.projections.models.defmodel_grids.ShiftGridNode.grid (α := α) self)).res_x

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridNode.res_y {α : Type} [Num α] (self : (Gen.projections.models.defmodel_grids.ShiftGridNode α)) : α :=
  (Gen.projections.gridshift.public'.Grid.extent (α := α) (Gen.projections.models.defmodel_grids.ShiftGridNode.grid (α := α) self)).res_y

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridNode.width {α : Type} [Num α] (self : (Gen.projections.models.defmodel_grids.ShiftGridNode α)) : Int :=
  Gen.projections.gridshift.public'.Grid.width (α := α) (Gen.projections.models.defmodel_grids.ShiftGridNode.grid (α := α) self)

end ProjModel

-- Written by formal/extract from src/projections/models/defmodel_grids.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.gridshift.public'.s07
import ProjModel.Gen.projections.models.defmodel.s00
import ProjModel.Gen.projections.models.defmodel_grids.s07

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridNode.value {α : Type} [Num α] (self : (Gen.projections.models.defmodel_grids.ShiftGridNode α)) (ix : Int) (iy : Int) (sample : Int) : (Option α) :=
  Option.map (fun x => x) (Gen.projections.gridshift.public'.Grid.value_at (α := α) (Gen.projections.models.defmodel_grids.ShiftGridNode.grid (α := α) self) ix iy sample)

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridNode.easting_northing_offset {α : Type} [Num α] (self : (Gen.projections.models.defmodel_grids.ShiftGridNode α)) (ix : Int) (iy : Int) : (Option (α × α)) := do
  let t'1 ← (Gen.projections.models.defmodel_grids.band_pair (α := α)) (Gen.projections.models.defmodel_grids.ShiftGridNode.grid (α := α) self)
  let (sample_x, sample_y) := t'1
  let t'2 ← Gen.projections.models.defmodel_grids.ShiftGridNode.value (α := α) self ix iy sample_x
  let t'3 ← Gen.projections.models.defmodel_grids.ShiftGridNode.value (α := α) self ix iy sample_y
  some (t'2, t'3)

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridNode.z_offset {α : Type} [Num α] (self : (Gen.projections.models.defmodel_grids.ShiftGridNode α)) (ix : Int) (iy : Int) : (Option α) := do
  let t'1 ← (Gen.projections.models.defmodel_grids.band_z (α := α)) (Gen.projections.models.defmodel_grids.ShiftGridNode.grid (α := α) self)
  let sample := t'1
  Gen.projections.models.defmodel_grids.ShiftGridNode.value (α := α) self ix iy sample

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridNode.easting_northing_z_offset {α : Type} [Num α] (self : (Gen.projections.models.defmodel_grids.ShiftGridNode α)) (ix : Int) (iy : Int) : (Option (α × α × α)) := do
  let t'1 ← Gen.projections.models.defmodel_grids.ShiftGridNode.easting_northing_offset (α := α) self ix iy
  let (east, north) := t'1
  let t'2 ← Gen.projections.models.defmodel_grids.ShiftGridNode.z_offset (α := α) self ix iy
  some (east, north, t'2)

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridNode.long_lat_offset {α : Type} [Num α] (self : (Gen.projections.models.defmodel_grids.ShiftGridNode α)) (ix : Int) (iy : Int) : (Option (α × α)) := do
  let t'1 ← (Gen.projections.models.defmodel_grids.band_pair (α := α)) (Gen.projections.models.defmodel_grids.ShiftGridNode.grid (α := α) self)
  let (sample_x, sample_y) := t'1
  let t'2 ← Gen.projections.models.defmodel_grids.ShiftGridNode.value (α := α) self ix iy sample_x
  let east := t'2 * (Gen.projections.models.defmodel.DEG_TO_RAD (α := α) : α)
  let t'3 ← Gen.projections.models.defmodel_grids.ShiftGridNode.value (α := α) self ix iy sample_y
  let north := t'3 * (Gen.projections.models.defmodel.DEG_TO_RAD (α := α) : α)
  some (east, north)

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridNode.long_lat_z_offset {α : Type} [Num α] (self : (Gen.projections.models.defmodel_grids.ShiftGridNode α)) (ix : Int) (iy : Int) : (Option (α × α × α)) := do
  let t'1 ← Gen.projections.models.defmodel_grids.ShiftGridNode.long_lat_offset (α := α) self ix iy
  let (lam, phi) := t'1
  let t'2 ← Gen.projections.models.defmodel_grids.ShiftGridNode.z_offset (α := α) self ix iy
  some (lam, phi, t'2)

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridNode.toGrid {α : Type} [Num α] (self : (Gen.projections.models.defmodel_grids.ShiftGridNode α)) : (Gen.projections.models.defmodel.Grid α) :=
  let base : (Gen.projections.models.defmodel.Grid α) := { (default : (Gen.projections.models.defmodel.Grid α)) with min_x := Gen.projections.models.defmodel_grids.ShiftGridNode.min_x (α := α) self, min_y := Gen.projections.models.defmodel_grids.ShiftGridNode.min_y (α := α) self, res_x := Gen.projections.models.defmodel_grids.ShiftGridNode.res_x (α := α) self, res_y := Gen.projections.models.defmodel_grids.ShiftGridNode.res_y (α := α) self, width := Gen.projections.models.defmodel_grids.ShiftGridNode.width (α := α) self, height := Gen.projections.models.defmodel_grids.ShiftGridNode.height (α := α) self, long_lat_offset := Gen.projections.models.defmodel_grids.ShiftGridNode.long_lat_offset (α := α) self, long_lat_z_offset := Gen.projections.models.defmodel_grids.ShiftGridNode.long_lat_z_offset (α := α) self, easting_northing_offset := Gen.projections.models.defmodel_grids.ShiftGridNode.easting_northing_offset (α := α) self, easting_northing_z_offset := Gen.projections.models.defmodel_grids.ShiftGridNode.easting_northing_z_offset (α := α) self, z_offset := Gen.projections.models.defmodel_grids.ShiftGridNode.z_offset (α := α) self }
  base

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridFile.toGridSet {α : Type} [Num α] (self : (Gen.projections.models.defmodel_grids.ShiftGridFile α)) : (Gen.projections.models.defmodel.GridSet α) :=
  let base : (Gen.projections.models.defmodel.GridSet α) := { (default : (Gen.projections.models.defmodel.GridSet α)) with grid_at := fun x1 x2 => (Gen.projections.models.defmodel_grids.ShiftGridFile.grid_at (α := α) self x1 x2).map (Gen.projections.models.defmodel_grids.ShiftGridNode.toGrid (α := α)) }
  base

end ProjModel

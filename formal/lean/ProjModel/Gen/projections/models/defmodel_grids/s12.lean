-- Written by formal/extract from src/projections/models/defmodel_grids.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.gridshift.public'.s06
import ProjModel.Gen.projections.gridshift.public'.s11
import ProjModel.Gen.projections.models.defmodel.s00
import ProjModel.Gen.projections.models.defmodel_grids.s00
import ProjModel.Gen.projections.models.defmodel_grids.s03
import ProjModel.Gen.projections.models.defmodel_grids.s07
import ProjModel.Gen.projections.models.defmodel_grids.s08

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridProvider.open' {α : Type} [Num α] (self : Gen.projections.models.defmodel_grids.ShiftGridProvider) (filename : String) : (Option (Gen.projections.models.defmodel_grids.ShiftGridFile α)) := do
  let t'1 ← ((Gen.projections.gridshift.public'.GenericShiftGridSet.open' (α := α)) filename).toOption
  let set := t'1
  let grids := (Rs.rangeI (0 : Int) (Gen.projections.gridshift.public'.GenericShiftGridSet.grid_count (α := α) set)).map (fun (_ : Int) => none)
  some ({ set := set, null := none, grids := grids } : (Gen.projections.models.defmodel_grids.ShiftGridFile α))

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridProvider.toGridProvider {α : Type} [Num α] (self : Gen.projections.models.defmodel_grids.ShiftGridProvider) : (Gen.projections.models.defmodel.GridProvider α) :=
  let base : (Gen.projections.models.defmodel.GridProvider α) := { (default : (Gen.projections.models.defmodel.GridProvider α)) with open' := fun x1 => (Gen.projections.models.defmodel_grids.ShiftGridProvider.open' (α := α) self x1).map (Gen.projections.models.defmodel_grids.ShiftGridFile.toGridSet (α := α)), is_geographic_crs := Gen.projections.models.defmodel_grids.ShiftGridProvider.is_geographic_crs (α := α) self }
  base

end ProjModel

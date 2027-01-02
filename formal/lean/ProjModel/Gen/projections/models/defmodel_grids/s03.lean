-- Written by formal/extract from src/projections/models/defmodel_grids.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.models.defmodel.s02
import ProjModel.Gen.projections.models.defmodel_grids.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.defmodel_grids.ShiftGridProvider.is_geographic_crs {α : Type} [Num α] (self : Gen.projections.models.defmodel_grids.ShiftGridProvider) (definition : String) : Bool :=
  (Gen.projections.models.defmodel.is_geographic (α := α)) definition

end ProjModel

-- Written by formal/extract from src/projections/models/defmodel_grids.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.models.defmodel_grids.ShiftGridProvider where
deriving Inhabited, Repr, DecidableEq

end ProjModel

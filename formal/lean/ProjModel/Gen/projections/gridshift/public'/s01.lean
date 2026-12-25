-- Written by formal/extract from src/projections/gridshift/public.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.gridshift.public'.s00
import ProjModel.Gen.projections.gridshift.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.public'.ExtentAndRes.from_Extent {α : Type} [Num α] (extent : (Gen.projections.gridshift.Extent α)) : (Gen.projections.gridshift.public'.ExtentAndRes α) :=
  ({ is_geographic := extent.geographic, west := extent.west, south := extent.south, east := extent.east, north := extent.north, res_x := extent.res_x, res_y := extent.res_y } : (Gen.projections.gridshift.public'.ExtentAndRes α))

end ProjModel

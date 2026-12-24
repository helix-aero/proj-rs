-- Written by formal/extract from src/projections/gridshift/geotiff/samples.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.gridshift.tiles.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

opaque Gen.projections.gridshift.geotiff.samples.place {α : Type} [Num α] (a0 : (Array α)) (a1 : Int) (a2 : Int) (a3 : Gen.projections.gridshift.tiles.Storage) (a4 : Int) (a5 : Int) (a6 : Int) (a7 : Int) (a8 : Int) (a9 : Int) (a10 : (Array α)) : (Except Unit (Array α))

end ProjModel

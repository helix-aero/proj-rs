-- Written by formal/extract from src/projections/gridshift/geotiff/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.gridshift.s00
import ProjModel.Gen.projections.gridshift.tiles.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.gridshift.geotiff.RawIfd (α : Type) where
  width : Int
  height : Int
  extent : (Gen.projections.gridshift.Extent α)
  bottom_up : Bool
  spp : Int
  samples : (Gen.projections.gridshift.tiles.Samples α)
  scale : (Array α)
  offset : (Array α)
  nodata : (Option α)
  meta' : (Array ((Int × String) × String))
  subfile : Int
deriving Inhabited

end ProjModel

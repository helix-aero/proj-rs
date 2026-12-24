-- Written by formal/extract from src/projections/gridshift/geotiff/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.grid_file.s03
import ProjModel.Gen.projections.gridshift.geotiff.s00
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

opaque Gen.projections.gridshift.geotiff.load_lazy_images {α : Type} [Num α] (a0 : (Gen.grid_file.GridFile α)) : (Except Unit (Option (Array (Gen.projections.gridshift.geotiff.RawIfd α))))

def Gen.projections.gridshift.geotiff.load_lazy {α : Type} [Num α] (file : (Gen.grid_file.GridFile α)) : (Except Unit (Option (Array (Gen.projections.gridshift.geotiff.RawIfd α)))) :=
  ((Gen.projections.gridshift.geotiff.contained (α := α)) (fun (_ : Unit) => (Gen.projections.gridshift.geotiff.load_lazy_images (α := α)) file) : (Except Unit (Option (Array (Gen.projections.gridshift.geotiff.RawIfd α)))))

opaque Gen.projections.gridshift.geotiff.load_images {α : Type} [Num α] (a0 : (Array Int)) : (Except Unit (Array (Gen.projections.gridshift.geotiff.RawIfd α)))

def Gen.projections.gridshift.geotiff.load {α : Type} [Num α] (bytes : (Array Int)) : (Except Unit (Array (Gen.projections.gridshift.geotiff.RawIfd α))) :=
  ((Gen.projections.gridshift.geotiff.contained (α := α)) (fun (_ : Unit) => (Gen.projections.gridshift.geotiff.load_images (α := α)) bytes) : (Except Unit (Array (Gen.projections.gridshift.geotiff.RawIfd α))))

end ProjModel

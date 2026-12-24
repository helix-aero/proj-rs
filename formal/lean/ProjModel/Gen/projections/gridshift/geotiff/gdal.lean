-- Written by formal/extract from src/projections/gridshift/geotiff/gdal.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.gridshift.geotiff.gdal.GDAL_METADATA {α : Type} [Num α] : Int :=
  (42112 : Int)

def Gen.projections.gridshift.geotiff.gdal.GDAL_NODATA {α : Type} [Num α] : Int :=
  (42113 : Int)

structure Gen.projections.gridshift.geotiff.gdal.GdalFields (α : Type) where
  meta' : (Array ((Int × String) × String))
  scale : (Array α)
  offset : (Array α)
deriving Inhabited

def Gen.projections.gridshift.geotiff.gdal.attr {α : Type} [Num α] (tag : String) (key : String) : (Option String) := do
  let needle := key ++ "=\""
  let t'1 ← Rs.find tag (Rs.pStr needle)
  let start := t'1 + (Rs.slen needle)
  let t'2 ← Rs.find (Rs.sliceStr tag start (Rs.slen tag)) (Rs.pChar '"')
  let end' := t'2 + start
  some (Rs.sliceStr tag start end')

end ProjModel

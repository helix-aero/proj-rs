-- Written by formal/extract from src/projections/gridshift/geotiff/gdal.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.gridshift.geotiff.gdal

def GDAL_METADATA {α : Type} [Num α] : Int :=
  (42112 : Int)

def GDAL_NODATA {α : Type} [Num α] : Int :=
  (42113 : Int)

structure GdalFields (α : Type) where
  meta' : (Array ((Int × String) × String))
  scale : (Array α)
  offset : (Array α)
deriving Inhabited

def attr {α : Type} [Num α] (tag : String) (key : String) : (Option String) := do
  let needle := key ++ "=\""
  let t'1 ← Rs.find tag (Rs.pStr needle)
  let start := t'1 + (Rs.slen needle)
  let t'2 ← Rs.find (Rs.sliceStr tag start (Rs.slen tag)) (Rs.pChar '"')
  let end' := t'2 + start
  some (Rs.sliceStr tag start end')

end Gen.projections.gridshift.geotiff.gdal

end ProjModel

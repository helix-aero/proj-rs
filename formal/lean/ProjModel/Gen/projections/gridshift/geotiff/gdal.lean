-- Written by formal/extract from src/projections/gridshift/geotiff/gdal.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.gridshift.geotiff.gdal

def GDAL_METADATA {α : Type} [Num α] : Int :=
  (42112 : Int)

def GDAL_NODATA {α : Type} [Num α] : Int :=
  (42113 : Int)

end Gen.projections.gridshift.geotiff.gdal

end ProjModel

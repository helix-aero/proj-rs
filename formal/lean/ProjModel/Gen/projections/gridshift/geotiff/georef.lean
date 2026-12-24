-- Written by formal/extract from src/projections/gridshift/geotiff/georef.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.gridshift.geotiff.georef

def GEO_KEYS {α : Type} [Num α] : Int :=
  (34735 : Int)

def GEO_MATRIX {α : Type} [Num α] : Int :=
  (34264 : Int)

def GEO_PIXEL_SCALE {α : Type} [Num α] : Int :=
  (33550 : Int)

def GEO_TIE_POINTS {α : Type} [Num α] : Int :=
  (33922 : Int)

def f64_u32 {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

end Gen.projections.gridshift.geotiff.georef

end ProjModel

-- Written by formal/extract from src/projections/gridshift/geotiff/georef.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.geotiff.georef.GEO_KEYS {α : Type} [Num α] : Int :=
  (34735 : Int)

@[nospecialize] def Gen.projections.gridshift.geotiff.georef.GEO_MATRIX {α : Type} [Num α] : Int :=
  (34264 : Int)

@[nospecialize] def Gen.projections.gridshift.geotiff.georef.GEO_PIXEL_SCALE {α : Type} [Num α] : Int :=
  (33550 : Int)

@[nospecialize] def Gen.projections.gridshift.geotiff.georef.GEO_TIE_POINTS {α : Type} [Num α] : Int :=
  (33922 : Int)

@[nospecialize] def Gen.projections.gridshift.geotiff.georef.f64_u32 {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

end ProjModel

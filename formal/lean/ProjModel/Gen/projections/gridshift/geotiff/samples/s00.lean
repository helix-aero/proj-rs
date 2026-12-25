-- Written by formal/extract from src/projections/gridshift/geotiff/samples.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.f32_from_f64 {α : Type} [Num α] (value : α) : α :=
  Num.toF32 value

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.f32_from_i32 {α : Type} [Num α] (value : Int) : α :=
  Num.toF32 (Num.ofInt value : α)

@[nospecialize] def Gen.projections.gridshift.geotiff.samples.f32_from_u32 {α : Type} [Num α] (value : Int) : α :=
  Num.toF32 (Num.ofInt value : α)

end ProjModel

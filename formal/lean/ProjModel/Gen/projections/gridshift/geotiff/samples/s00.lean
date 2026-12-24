-- Written by formal/extract from src/projections/gridshift/geotiff/samples.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.tiff_codec

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.gridshift.geotiff.samples.f32_from_f64 {α : Type} [Num α] (value : α) : α :=
  Num.toF32 value

def Gen.projections.gridshift.geotiff.samples.f32_from_i32 {α : Type} [Num α] (value : Int) : α :=
  Num.toF32 (Num.ofInt value : α)

def Gen.projections.gridshift.geotiff.samples.f32_from_u32 {α : Type} [Num α] (value : Int) : α :=
  Num.toF32 (Num.ofInt value : α)

opaque Gen.projections.gridshift.geotiff.samples.raw_samples {α : Type} [Num α] (a0 : (Array Int)) (a1 : Int) (a2 : Int) (a3 : Gen.projections.tiff_codec.ByteOrder) : (Except Unit (Array α))

end ProjModel

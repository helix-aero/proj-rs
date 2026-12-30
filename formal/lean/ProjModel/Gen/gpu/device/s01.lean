-- Written by formal/extract from src/gpu/device.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gpu.device.s00
import ProjModel.Gen.gpu.shader.s00
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.gpu.device.encode {α : Type} [Num α] (precision : Gen.gpu.device.Precision) (p'1 : (Array α)) : (Array Int) := Id.run do
  let a := Rs.idx p'1 0
  let b := Rs.idx p'1 1
  match precision with
  | Gen.gpu.device.Precision.Float64 =>
    let mut bytes := (Gen.outside.number_bytes (α := α)) a
    bytes := bytes ++ ((Gen.outside.number_bytes (α := α)) b)
    return bytes
  | Gen.gpu.device.Precision.DoubleFloat =>
    let (a'3, b'4) := ((Gen.gpu.shader.split (α := α)) a, (Gen.gpu.shader.split (α := α)) b)
    let mut bytes : (Array Int) := #[]
    for part in #[a'3.1, a'3.2, b'4.1, b'4.2] do
      bytes := bytes ++ ((Gen.outside.single_bytes (α := α)) part)
    return bytes

end ProjModel

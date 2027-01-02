-- Written by formal/extract from src/gpu/array.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gpu.device.s00
import ProjModel.Gen.proj.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.gpu.array.land {α : Type} [Num α] (window : (Array (α × α))) (bytes : (Array Int)) (precision : Gen.gpu.device.Precision) (share : Int) : ((Option Gen.proj.ProjError) × (Array (α × α))) := Id.run do
  let mut window := window
  let mut narrowing := none
  for i in Rs.rangeI (0 : Int) (Rs.imin (Int.ofNat window.size) (Int.tdiv (Int.ofNat bytes.size) (Gen.gpu.device.POINT (α := α) : Int))) do
    let value := (Gen.gpu.device.decode (α := α)) precision (Rs.slice bytes (i * (Gen.gpu.device.POINT (α := α) : Int)) ((i + (1 : Int)) * (Gen.gpu.device.POINT (α := α) : Int)))
    match ((Except.ok (Rs.idx value (0 : Int)) : Except Gen.proj.ProjError α), (Except.ok (Rs.idx value (1 : Int)) : Except Gen.proj.ProjError α)) with
    | (.ok x, .ok y) =>
      window := Rs.setIdx window i (x, y)
    | (.error error, _) | (_, .error error) =>
      narrowing := narrowing.orElse fun _ => some error
  return (narrowing, window)

end ProjModel

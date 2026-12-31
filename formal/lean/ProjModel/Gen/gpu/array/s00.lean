-- Written by formal/extract from src/gpu/array.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.gpu.array.Fallback where
  | TooFewPoints
  | Unsupported
  | Flagged
  | Device (f0 : String)
deriving Inhabited, Repr, DecidableEq

structure Gen.gpu.array.GpuReport where
  gpu_points : Int
  cpu_points : Int
  fallback : (Option Gen.gpu.array.Fallback)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.gpu.array.Fallback.fmt {α : Type} [Num α] (self : Gen.gpu.array.Fallback) (f : String) : (Except Unit String) := do
  let mut f := f
  match self with
  | Gen.gpu.array.Fallback.TooFewPoints =>
    let t'2 := f
    f := f ++ "too few points for the GPU, fallback on CPU"
    .ok ()
    return f
  | Gen.gpu.array.Fallback.Unsupported =>
    let t'4 := f
    f := f ++ "CONVERSION NOT SUPPORTED ON GPU, FALLBACK ON CPU"
    .ok ()
    return f
  | Gen.gpu.array.Fallback.Flagged =>
    let t'6 := f
    f := f ++ "point the GPU cannot decide, block fell back on CPU"
    .ok ()
    return f
  | Gen.gpu.array.Fallback.Device why =>
    let t'8 := f
    f := f ++ ("GPU device failed (" ++ why ++ "), fallback on CPU")
    .ok ()
    return f

@[nospecialize] def Gen.gpu.array.GpuReport.warning {α : Type} [Num α] (self : Gen.gpu.array.GpuReport) : (Option String) :=
  Option.map (fun (x__ : Gen.gpu.array.Fallback) => (Gen.gpu.array.Fallback.fmt (α := α) x__ "").toOption.getD "") self.fallback

end ProjModel

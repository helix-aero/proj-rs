-- Written by formal/extract from src/gpu/array.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gpu.array.s00
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj.s18

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.gpu.array.all_on_cpu {α : Type} [Num α] (proj : (Gen.proj.Proj α)) (points : (Array (α × α))) (direction : Gen.proj.Direction) (report : Gen.gpu.array.GpuReport) (why : Gen.gpu.array.Fallback) : (Except Gen.proj.ProjError (((Array (α × α)) × Gen.gpu.array.GpuReport) × (Array (α × α)))) := do
  let mut points := points
  let count := Int.ofNat points.size
  let (t'1, t'2) ← Gen.proj.Proj.fill_array (α := α) proj points direction
  points := t'2
  let points'3 := t'1
  return ((points'3, ({ report with cpu_points := report.cpu_points + count, fallback := report.fallback.or (some why) } : Gen.gpu.array.GpuReport)), points)

@[nospecialize] def Gen.gpu.array.cpu_block {α : Type} [Num α] (proj : (Gen.proj.Proj α)) (window : (Array (α × α))) (direction : Gen.proj.Direction) (narrowing : (Option Gen.proj.ProjError)) : (Except Gen.proj.ProjError ((Array (α × α)) × (Option Gen.proj.ProjError))) := do
  let mut window := window
  let mut narrowing := narrowing
  let t'3 := Gen.proj.Proj.fill_array (α := α) proj window direction
  match t'3 with
  | .ok (t'1, t'2) =>
    window := t'2
  | .error _ => pure ()
  let t'4 := Except.map (fun x => x.1) t'3
  match t'4 with
  | .ok _ =>
    return (window, narrowing)
  | .error part__5 =>
    if ((match part__5 with | Gen.proj.ProjError.FloatConversion => true | _ => false) = true) then
      let error := part__5
      narrowing := narrowing.orElse fun _ => some error
      return (window, narrowing)
    else
      match t'4 with
      | .error error =>
        throw error
      | _ =>
        throw default
  | _ =>
    match t'4 with
    | .error error =>
      throw error
    | _ =>
      throw default

end ProjModel

-- Written by formal/extract from src/projections/classic_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.engine.classic_batch.Vectorized (α : Type) where
  frame : (Gen.engine.Frame α)
  scalar : (Gen.engine.Step α)
  batch : (Gen.engine.ProjectedBatch α)
deriving Inhabited

@[noinline, nospecialize] def Gen.engine.classic_batch.forward.hit {α : Type} [Num α] (a0 : (Gen.engine.classic_batch.Vectorized α)) (a1 : (Array (Gen.engine.Coord α))) (a2 : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) :=
  dbgTrace "opaque engine::classic_batch::forward" fun _ => default
@[implemented_by Gen.engine.classic_batch.forward.hit] opaque Gen.engine.classic_batch.forward {α : Type} [Num α] (a0 : (Gen.engine.classic_batch.Vectorized α)) (a1 : (Array (Gen.engine.Coord α))) (a2 : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError)))

@[noinline, nospecialize] def Gen.engine.classic_batch.inverse.hit {α : Type} [Num α] (a0 : (Gen.engine.classic_batch.Vectorized α)) (a1 : (Array (Gen.engine.Coord α))) (a2 : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) :=
  dbgTrace "opaque engine::classic_batch::inverse" fun _ => default
@[implemented_by Gen.engine.classic_batch.inverse.hit] opaque Gen.engine.classic_batch.inverse {α : Type} [Num α] (a0 : (Gen.engine.classic_batch.Vectorized α)) (a1 : (Array (Gen.engine.Coord α))) (a2 : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError)))

@[nospecialize] def Gen.engine.classic_batch.forward_chunk {α : Type} [Num α] (step : (Gen.engine.classic_batch.Vectorized α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  let count := Int.ofNat coords.size
  let frame := step.frame
  let (lam, phi) := (Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α))
  let mut lam := lam
  let mut phi := phi
  let (east, north) := (Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α))
  let mut east := east
  let mut north := north
  let mut scalar := Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) false
  for t'2 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
    let slot := t'2
    let coord := Rs.idx coords t'2
    let t'5 := t'2
    if (Rs.idx failed t'5).isSome = true then
      continue
    if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
      scalar := Rs.setIdx scalar slot true
      continue
    match (Gen.engine.prepare_forward (α := α)) frame coord.x coord.y with
    | .ok (l, p) =>
      let (t'6, t'7) := (l, p)
      lam := Rs.setIdx lam slot t'6
      phi := Rs.setIdx phi slot t'7
    | .error error =>
      failed := Rs.setIdx failed t'5 (some error)
  let (t'9, t'10) := step.batch.forward (Rs.slice lam (0 : Int) count) (Rs.slice phi (0 : Int) count) (Rs.slice east (0 : Int) count) (Rs.slice north (0 : Int) count)
  east := Rs.blit east 0 t'9
  north := Rs.blit north 0 t'10
  for t'12 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
    let slot := t'12
    let t'15 := t'12
    let t'18 := t'12
    if (Rs.idx failed t'18).isSome = true then
      continue
    if (((Rs.idx scalar slot) = true) ∨ (¬ ((Num.isFinite (Rs.idx east slot)) = true))) ∨ (¬ ((Num.isFinite (Rs.idx north slot)) = true)) then
      match step.scalar.forward (Rs.idx coords t'15) with
      | .ok out =>
        coords := Rs.setIdx coords t'15 out
      | .error error =>
        failed := Rs.setIdx failed t'18 (some error)
      continue
    coords := Rs.setIdx coords t'15 ({ x := frame.fr_meter * ((Rs.idx east slot) + frame.x0), y := frame.fr_meter * ((Rs.idx north slot) + frame.y0), z := frame.vfr_meter * ((Rs.idx coords t'15).z + frame.z0), t := (Rs.idx coords t'15).t } : (Gen.engine.Coord α))
  return (coords, failed)

end ProjModel

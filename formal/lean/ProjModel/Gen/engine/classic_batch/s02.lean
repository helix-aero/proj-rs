-- Written by formal/extract from src/projections/classic_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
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
    if (((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true)) ∨ (((Gen.engine.refuse_infinite (α := α)) coord).toOption.isNone = true) then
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

@[nospecialize] def Gen.engine.classic_batch.forward {α : Type} [Num α] (step : (Gen.engine.classic_batch.Vectorized α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  for t'2 in Rs.rangeI 0 (Rs.imin ((Int.ofNat coords.size + (Gen.engine.BATCH_CHUNK (α := α) : Int) - 1) / (Gen.engine.BATCH_CHUNK (α := α) : Int)) ((Int.ofNat failed.size + (Gen.engine.BATCH_CHUNK (α := α) : Int) - 1) / (Gen.engine.BATCH_CHUNK (α := α) : Int))) do
    let t'4 := t'2 * (Gen.engine.BATCH_CHUNK (α := α) : Int)
    let t'6 := Rs.imin ((t'2 + 1) * (Gen.engine.BATCH_CHUNK (α := α) : Int)) (Int.ofNat coords.size)
    let t'9 := t'2 * (Gen.engine.BATCH_CHUNK (α := α) : Int)
    let t'11 := Rs.imin ((t'2 + 1) * (Gen.engine.BATCH_CHUNK (α := α) : Int)) (Int.ofNat failed.size)
    let (t'14, t'15) := Gen.engine.classic_batch.forward_chunk (α := α) step (Rs.slice coords t'4 t'6) (Rs.slice failed t'9 t'11)
    coords := Rs.blit coords t'4 t'14
    failed := Rs.blit failed t'9 t'15
  return (coords, failed)

@[nospecialize] def Gen.engine.classic_batch.inverse {α : Type} [Num α] (step : (Gen.engine.classic_batch.Vectorized α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  let frame := step.frame
  for t'2 in Rs.rangeI 0 (Rs.imin ((Int.ofNat coords.size + (Gen.engine.BATCH_CHUNK (α := α) : Int) - 1) / (Gen.engine.BATCH_CHUNK (α := α) : Int)) ((Int.ofNat failed.size + (Gen.engine.BATCH_CHUNK (α := α) : Int) - 1) / (Gen.engine.BATCH_CHUNK (α := α) : Int))) do
    let t'4 := t'2 * (Gen.engine.BATCH_CHUNK (α := α) : Int)
    let t'6 := Rs.imin ((t'2 + 1) * (Gen.engine.BATCH_CHUNK (α := α) : Int)) (Int.ofNat coords.size)
    let t'9 := t'2 * (Gen.engine.BATCH_CHUNK (α := α) : Int)
    let t'11 := Rs.imin ((t'2 + 1) * (Gen.engine.BATCH_CHUNK (α := α) : Int)) (Int.ofNat failed.size)
    let count := Int.ofNat (Rs.slice coords t'4 t'6).size
    let (east, north) := (Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α))
    let mut east := east
    let mut north := north
    let (lon, lat) := (Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α))
    let mut lon := lon
    let mut lat := lat
    for (slot, coord) in (Rs.slice coords t'4 t'6).mapIdx fun k x => ((k : Int), x) do
      east := Rs.setIdx east slot ((frame.to_meter * coord.x) - frame.x0)
      north := Rs.setIdx north slot ((frame.to_meter * coord.y) - frame.y0)
    let (t'14, t'15) := step.batch.inverse (Rs.slice east (0 : Int) count) (Rs.slice north (0 : Int) count) (Rs.slice lon (0 : Int) count) (Rs.slice lat (0 : Int) count)
    lon := Rs.blit lon 0 t'14
    lat := Rs.blit lat 0 t'15
    for t'17 in Rs.rangeI 0 (Rs.imin (Int.ofNat (Rs.slice coords t'4 t'6).size) (Int.ofNat (Rs.slice failed t'9 t'11).size)) do
      let slot := t'17
      let t'19 := t'17
      let t'21 := t'17
      if (Rs.idx (Rs.slice failed t'9 t'11) t'21).isSome = true then
        continue
      let placed := ((Gen.engine.refuse_infinite (α := α)) (Rs.idx (Rs.slice coords t'4 t'6) t'19)).toOption.isSome
      if ((¬ (placed = true)) ∨ (¬ ((Num.isFinite (Rs.idx lon slot)) = true))) ∨ (¬ ((Num.isFinite (Rs.idx lat slot)) = true)) then
        match step.scalar.inverse (Rs.idx (Rs.slice coords t'4 t'6) t'19) with
        | .ok out =>
          coords := Rs.blit coords t'4 (Rs.setIdx (Rs.slice coords t'4 t'6) t'19 out)
        | .error error =>
          failed := Rs.blit failed t'9 (Rs.setIdx (Rs.slice failed t'9 t'11) t'21 (some error))
        continue
      let lam := (Gen.angle.adjlon (α := α)) (((Rs.toRadians (Rs.idx lon slot)) + frame.from_greenwich) + frame.lam0)
      let mut phi := Rs.toRadians (Rs.idx lat slot)
      if frame.geoc = true then
        phi := (Gen.engine.geographic_to_geocentric (α := α)) phi frame.factor_one_es
      coords := Rs.blit coords t'4 (Rs.setIdx (Rs.slice coords t'4 t'6) t'19 ({ x := lam, y := phi, z := (frame.vto_meter * (Rs.idx (Rs.slice coords t'4 t'6) t'19).z) - frame.z0, t := (Rs.idx (Rs.slice coords t'4 t'6) t'19).t } : (Gen.engine.Coord α)))
  return (coords, failed)

end ProjModel

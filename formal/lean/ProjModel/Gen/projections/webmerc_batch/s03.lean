-- Written by formal/extract from src/projections/webmerc_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.merc.s02
import ProjModel.Gen.projections.webmerc_batch.s00
import ProjModel.Gen.projections.webmerc_batch.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.forward_chunk {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  let count := Int.ofNat coords.size
  let frame := self.frame
  let (lam, phi) := (Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (0.0 : α))
  let mut lam := lam
  let mut phi := phi
  let (east, north) := (Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (0.0 : α))
  let mut east := east
  let mut north := north
  let mut use_scalar := Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) false
  for t'2 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
    let slot := t'2
    let coord := Rs.idx coords t'2
    let t'5 := t'2
    if (Rs.idx failed t'5).isSome = true then
      continue
    if (((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true)) ∨ (((Gen.engine.refuse_infinite (α := α)) coord).toOption.isNone = true) then
      use_scalar := Rs.setIdx use_scalar slot true
      continue
    match (Gen.engine.prepare_forward (α := α)) frame coord.x coord.y with
    | .ok (l, p) =>
      let (t'6, t'7) := (l, p)
      lam := Rs.setIdx lam slot t'6
      phi := Rs.setIdx phi slot t'7
    | .error error =>
      failed := Rs.setIdx failed t'5 (some error)
  let (t'9, t'10) := Gen.merc.Mercator.forward_rad_batch (α := α) self.merc (Rs.slice lam (0 : Int) count) (Rs.slice phi (0 : Int) count) (Rs.slice east (0 : Int) count) (Rs.slice north (0 : Int) count)
  east := Rs.blit east 0 t'9
  north := Rs.blit north 0 t'10
  for t'12 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
    let slot := t'12
    let t'15 := t'12
    let t'18 := t'12
    if (Rs.idx failed t'18).isSome = true then
      continue
    if (((Rs.idx use_scalar slot) = true) ∨ (¬ ((Num.isFinite (Rs.idx east slot)) = true))) ∨ (¬ ((Num.isFinite (Rs.idx north slot)) = true)) then
      match self.scalar.forward (Rs.idx coords t'15) with
      | .ok out =>
        coords := Rs.setIdx coords t'15 out
      | .error error =>
        failed := Rs.setIdx failed t'18 (some error)
      continue
    coords := Rs.setIdx coords t'15 ({ x := frame.fr_meter * ((Rs.idx east slot) + frame.x0), y := frame.fr_meter * ((Rs.idx north slot) + frame.y0), z := frame.vfr_meter * ((Rs.idx coords t'15).z + frame.z0), t := (Rs.idx coords t'15).t } : (Gen.engine.Coord α))
  return (coords, failed)

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.forward_batch {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  for t'2 in Rs.rangeI 0 (Rs.imin ((Int.ofNat coords.size + (Gen.projections.webmerc_batch.CHUNK (α := α) : Int) - 1) / (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) ((Int.ofNat failed.size + (Gen.projections.webmerc_batch.CHUNK (α := α) : Int) - 1) / (Gen.projections.webmerc_batch.CHUNK (α := α) : Int))) do
    let t'4 := t'2 * (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)
    let t'6 := Rs.imin ((t'2 + 1) * (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (Int.ofNat coords.size)
    let t'9 := t'2 * (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)
    let t'11 := Rs.imin ((t'2 + 1) * (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (Int.ofNat failed.size)
    let (t'14, t'15) := Gen.projections.webmerc_batch.WebMercStep.forward_chunk (α := α) self (Rs.slice coords t'4 t'6) (Rs.slice failed t'9 t'11)
    coords := Rs.blit coords t'4 t'14
    failed := Rs.blit failed t'9 t'15
  return (coords, failed)

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.inverse_chunk {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  let count := Int.ofNat coords.size
  let frame := self.frame
  let ra := Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth
  let (x, y) := (Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (0.0 : α))
  let mut x := x
  let mut y := y
  let (lam, phi) := (Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (0.0 : α))
  let mut lam := lam
  let mut phi := phi
  for (slot, coord) in coords.mapIdx fun k x => ((k : Int), x) do
    x := Rs.setIdx x slot (((frame.to_meter * coord.x) - frame.x0) * ra)
    y := Rs.setIdx y slot (((frame.to_meter * coord.y) - frame.y0) * ra)
  let (t'2, t'3) := Gen.merc.Mercator.inverse_unit_batch (α := α) self.merc (Rs.slice x (0 : Int) count) (Rs.slice y (0 : Int) count) (Rs.slice lam (0 : Int) count) (Rs.slice phi (0 : Int) count)
  lam := Rs.blit lam 0 t'2
  phi := Rs.blit phi 0 t'3
  for t'5 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
    let slot := t'5
    let t'8 := t'5
    let t'11 := t'5
    if (Rs.idx failed t'11).isSome = true then
      continue
    let placed := ((Gen.engine.refuse_infinite (α := α)) (Rs.idx coords t'8)).toOption.isSome
    if ((¬ (placed = true)) ∨ (¬ ((Num.isFinite (Rs.idx lam slot)) = true))) ∨ (¬ ((Num.isFinite (Rs.idx phi slot)) = true)) then
      match self.scalar.inverse (Rs.idx coords t'8) with
      | .ok out =>
        coords := Rs.setIdx coords t'8 out
      | .error error =>
        failed := Rs.setIdx failed t'11 (some error)
      continue
    let mut latitude := Rs.idx phi slot
    if frame.geoc = true then
      latitude := (Gen.engine.geographic_to_geocentric (α := α)) latitude frame.factor_one_es
    coords := Rs.setIdx coords t'8 ({ x := (Gen.angle.adjlon (α := α)) (((Rs.idx lam slot) + frame.from_greenwich) + frame.lam0), y := latitude, z := (frame.vto_meter * (Rs.idx coords t'8).z) - frame.z0, t := (Rs.idx coords t'8).t } : (Gen.engine.Coord α))
  return (coords, failed)

@[nospecialize] def Gen.projections.webmerc_batch.WebMercStep.inverse_batch {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  for t'2 in Rs.rangeI 0 (Rs.imin ((Int.ofNat coords.size + (Gen.projections.webmerc_batch.CHUNK (α := α) : Int) - 1) / (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) ((Int.ofNat failed.size + (Gen.projections.webmerc_batch.CHUNK (α := α) : Int) - 1) / (Gen.projections.webmerc_batch.CHUNK (α := α) : Int))) do
    let t'4 := t'2 * (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)
    let t'6 := Rs.imin ((t'2 + 1) * (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (Int.ofNat coords.size)
    let t'9 := t'2 * (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)
    let t'11 := Rs.imin ((t'2 + 1) * (Gen.projections.webmerc_batch.CHUNK (α := α) : Int)) (Int.ofNat failed.size)
    let (t'14, t'15) := Gen.projections.webmerc_batch.WebMercStep.inverse_chunk (α := α) self (Rs.slice coords t'4 t'6) (Rs.slice failed t'9 t'11)
    coords := Rs.blit coords t'4 t'14
    failed := Rs.blit failed t'9 t'15
  return (coords, failed)

end ProjModel

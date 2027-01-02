-- Written by formal/extract from src/projections/cart_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.angle
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.cart_batch.s00
import ProjModel.Gen.engine.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.cart_batch.Forward.point {α : Type} [Num α] (self : (Gen.engine.cart_batch.Forward α)) (lam : α) (phi : α) (height : α) : (α × α × α) :=
  (Gen.engine.geodetic_to_cartesian (α := α)) self.f0 lam phi height

@[nospecialize] def Gen.engine.cart_batch.forward {α : Type} [Num α] (step : (Gen.engine.CartStep α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  let frame := step.frame
  let kernel := Gen.engine.cart_batch.Forward.mk frame.earth
  for t'2 in Rs.rangeI 0 (Rs.imin ((Int.ofNat coords.size + (Gen.engine.BATCH_CHUNK (α := α) : Int) - 1) / (Gen.engine.BATCH_CHUNK (α := α) : Int)) ((Int.ofNat failed.size + (Gen.engine.BATCH_CHUNK (α := α) : Int) - 1) / (Gen.engine.BATCH_CHUNK (α := α) : Int))) do
    let t'4 := t'2 * (Gen.engine.BATCH_CHUNK (α := α) : Int)
    let t'6 := Rs.imin ((t'2 + 1) * (Gen.engine.BATCH_CHUNK (α := α) : Int)) (Int.ofNat coords.size)
    let t'9 := t'2 * (Gen.engine.BATCH_CHUNK (α := α) : Int)
    let t'11 := Rs.imin ((t'2 + 1) * (Gen.engine.BATCH_CHUNK (α := α) : Int)) (Int.ofNat failed.size)
    let count := Int.ofNat (Rs.slice coords t'4 t'6).size
    let (lam, phi, height) := (Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α))
    let mut lam := lam
    let mut phi := phi
    let mut height := height
    for t'14 in Rs.rangeI 0 (Rs.imin (Int.ofNat (Rs.slice coords t'4 t'6).size) (Int.ofNat (Rs.slice failed t'9 t'11).size)) do
      let slot := t'14
      let coord := Rs.idx (Rs.slice coords t'4 t'6) t'14
      let t'16 := t'14
      if (Rs.idx (Rs.slice failed t'9 t'11) t'16).isSome = true then
        continue
      match (Gen.engine.prepare_forward (α := α)) frame coord.x coord.y with
      | .ok (l, p) =>
        let (t'17, t'18, t'19) := (l, p, coord.z)
        lam := Rs.setIdx lam slot t'17
        phi := Rs.setIdx phi slot t'18
        height := Rs.setIdx height slot t'19
      | .error error =>
        failed := Rs.blit failed t'9 (Rs.setIdx (Rs.slice failed t'9 t'11) t'16 (some error))
    let (x, y, z) := (Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α))
    let mut x := x
    let mut y := y
    let mut z := z
    for slot in Rs.rangeI (0 : Int) count do
      let (first, second, third) := Gen.engine.cart_batch.Forward.point (α := α) kernel (Rs.idx lam slot) (Rs.idx phi slot) (Rs.idx height slot)
      x := Rs.setIdx x slot first
      y := Rs.setIdx y slot second
      z := Rs.setIdx z slot third
    for t'21 in Rs.rangeI 0 (Rs.imin (Int.ofNat (Rs.slice coords t'4 t'6).size) (Int.ofNat (Rs.slice failed t'9 t'11).size)) do
      let slot := t'21
      let t'23 := t'21
      let failed'24 := Rs.idx (Rs.slice failed t'9 t'11) t'21
      if failed'24.isNone = true then
        coords := Rs.blit coords t'4 (Rs.setIdx (Rs.slice coords t'4 t'6) t'23 ({ x := frame.fr_meter * (Rs.idx x slot), y := frame.fr_meter * (Rs.idx y slot), z := frame.fr_meter * (Rs.idx z slot), t := (Rs.idx (Rs.slice coords t'4 t'6) t'23).t } : (Gen.engine.Coord α)))
  return (coords, failed)

@[nospecialize] def Gen.engine.cart_batch.Inverse.point {α : Type} [Num α] (self : (Gen.engine.cart_batch.Inverse α)) (x : α) (y : α) (z : α) : (α × α × α) :=
  (Gen.engine.cartesian_to_geodetic (α := α)) self.f0 x y z

@[nospecialize] def Gen.engine.cart_batch.inverse {α : Type} [Num α] (step : (Gen.engine.CartStep α)) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  let frame := step.frame
  let kernel := Gen.engine.cart_batch.Inverse.mk frame.earth
  let on_surface := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth
  for t'2 in Rs.rangeI 0 (Rs.imin ((Int.ofNat coords.size + (Gen.engine.BATCH_CHUNK (α := α) : Int) - 1) / (Gen.engine.BATCH_CHUNK (α := α) : Int)) ((Int.ofNat failed.size + (Gen.engine.BATCH_CHUNK (α := α) : Int) - 1) / (Gen.engine.BATCH_CHUNK (α := α) : Int))) do
    let t'4 := t'2 * (Gen.engine.BATCH_CHUNK (α := α) : Int)
    let t'6 := Rs.imin ((t'2 + 1) * (Gen.engine.BATCH_CHUNK (α := α) : Int)) (Int.ofNat coords.size)
    let t'9 := t'2 * (Gen.engine.BATCH_CHUNK (α := α) : Int)
    let t'11 := Rs.imin ((t'2 + 1) * (Gen.engine.BATCH_CHUNK (α := α) : Int)) (Int.ofNat failed.size)
    let count := Int.ofNat (Rs.slice coords t'4 t'6).size
    let (x, y, z) := (Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α))
    let mut x := x
    let mut y := y
    let mut z := z
    for (slot, (coord, failed'13)) in ((Rs.slice coords t'4 t'6).zip (Rs.slice failed t'9 t'11)).mapIdx fun k x => ((k : Int), x) do
      if failed'13.isSome = true then
        x := Rs.setIdx x slot on_surface
        continue
      x := Rs.setIdx x slot (frame.to_meter * coord.x)
      y := Rs.setIdx y slot (frame.to_meter * coord.y)
      z := Rs.setIdx z slot (frame.to_meter * coord.z)
    let (lam, phi, height) := (Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.BATCH_CHUNK (α := α) : Int)) (0.0 : α))
    let mut lam := lam
    let mut phi := phi
    let mut height := height
    for slot in Rs.rangeI (0 : Int) count do
      let (first, second, third) := Gen.engine.cart_batch.Inverse.point (α := α) kernel (Rs.idx x slot) (Rs.idx y slot) (Rs.idx z slot)
      lam := Rs.setIdx lam slot first
      phi := Rs.setIdx phi slot second
      height := Rs.setIdx height slot third
    for t'15 in Rs.rangeI 0 (Rs.imin (Int.ofNat (Rs.slice coords t'4 t'6).size) (Int.ofNat (Rs.slice failed t'9 t'11).size)) do
      let slot := t'15
      let t'17 := t'15
      let failed'18 := Rs.idx (Rs.slice failed t'9 t'11) t'15
      if failed'18.isSome = true then
        continue
      let mut lon := ((Rs.idx lam slot) + frame.from_greenwich) + frame.lam0
      if ¬ (frame.over = true) then
        lon := (Gen.angle.adjlon (α := α)) lon
      let mut latitude := Rs.idx phi slot
      if frame.geoc = true then
        latitude := (Gen.engine.geographic_to_geocentric (α := α)) latitude frame.factor_one_es
      coords := Rs.blit coords t'4 (Rs.setIdx (Rs.slice coords t'4 t'6) t'17 ({ x := lon, y := latitude, z := Rs.idx height slot, t := (Rs.idx (Rs.slice coords t'4 t'6) t'17).t } : (Gen.engine.Coord α)))
  return (coords, failed)

end ProjModel

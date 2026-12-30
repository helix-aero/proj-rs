-- Written by formal/extract from src/projections/helmert_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.datum_ops.helmert_batch.s00
import ProjModel.Gen.engine.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.datum_ops.helmert_batch.run {α : Type} [Num α] (fixed : (Gen.engine.datum_ops.helmert_batch.Fixed α)) (forward : Bool) (to_meter : α) (fr_meter : α) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : (Array (Gen.engine.Coord α)) := Id.run do
  let mut coords := coords
  for t'2 in Rs.rangeI 0 (Rs.imin ((Int.ofNat coords.size + (Gen.engine.datum_ops.helmert_batch.CHUNK (α := α) : Int) - 1) / (Gen.engine.datum_ops.helmert_batch.CHUNK (α := α) : Int)) (Int.ofNat (Rs.chunksUp failed (Gen.engine.datum_ops.helmert_batch.CHUNK (α := α) : Int)).size)) do
    let t'4 := t'2 * (Gen.engine.datum_ops.helmert_batch.CHUNK (α := α) : Int)
    let t'6 := Rs.imin ((t'2 + 1) * (Gen.engine.datum_ops.helmert_batch.CHUNK (α := α) : Int)) (Int.ofNat coords.size)
    let failed'8 := Rs.idx (Rs.chunksUp failed (Gen.engine.datum_ops.helmert_batch.CHUNK (α := α) : Int)) t'2
    let count := Int.ofNat (Rs.slice coords t'4 t'6).size
    let (x, y, z) := (Array.replicate (Int.toNat (Gen.engine.datum_ops.helmert_batch.CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.datum_ops.helmert_batch.CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.datum_ops.helmert_batch.CHUNK (α := α) : Int)) (0.0 : α))
    let mut x := x
    let mut y := y
    let mut z := z
    for (slot, coord) in (Rs.slice coords t'4 t'6).mapIdx fun k x => ((k : Int), x) do
      let meter := if forward = true then (1.0 : α) else to_meter
      let (t'9, t'10, t'11) := (meter * coord.x, meter * coord.y, meter * coord.z)
      x := Rs.setIdx x slot t'9
      y := Rs.setIdx y slot t'10
      z := Rs.setIdx z slot t'11
    let (ox, oy, oz) := (Array.replicate (Int.toNat (Gen.engine.datum_ops.helmert_batch.CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.datum_ops.helmert_batch.CHUNK (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.engine.datum_ops.helmert_batch.CHUNK (α := α) : Int)) (0.0 : α))
    let mut ox := ox
    let mut oy := oy
    let mut oz := oz
    if forward = true then
      let kernel := Gen.engine.datum_ops.helmert_batch.Forward.mk fixed
      for slot in Rs.rangeI (0 : Int) count do
        let (first, second, third) := Gen.engine.datum_ops.helmert_batch.Forward.point (α := α) kernel (Rs.idx x slot) (Rs.idx y slot) (Rs.idx z slot)
        ox := Rs.setIdx ox slot first
        oy := Rs.setIdx oy slot second
        oz := Rs.setIdx oz slot third
    else
      let kernel := Gen.engine.datum_ops.helmert_batch.Inverse.mk fixed
      for slot in Rs.rangeI (0 : Int) count do
        let (first, second, third) := Gen.engine.datum_ops.helmert_batch.Inverse.point (α := α) kernel (Rs.idx x slot) (Rs.idx y slot) (Rs.idx z slot)
        ox := Rs.setIdx ox slot first
        oy := Rs.setIdx oy slot second
        oz := Rs.setIdx oz slot third
    let out := if forward = true then fr_meter else (1.0 : α)
    for t'13 in Rs.rangeI 0 (Rs.imin (Int.ofNat (Rs.slice coords t'4 t'6).size) (Int.ofNat failed'8.size)) do
      let slot := t'13
      let t'15 := t'13
      let failed'16 := Rs.idx failed'8 t'13
      if failed'16.isNone = true then
        coords := Rs.blit coords t'4 (Rs.setIdx (Rs.slice coords t'4 t'6) t'15 ({ x := out * (Rs.idx ox slot), y := out * (Rs.idx oy slot), z := out * (Rs.idx oz slot), t := (Rs.idx (Rs.slice coords t'4 t'6) t'15).t } : (Gen.engine.Coord α)))
  return coords

end ProjModel

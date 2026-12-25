-- Written by formal/extract from src/projections/classic_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.classic_batch.one_by_one {α : Type} [Num α] (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) (step : ((Gen.engine.Coord α) → (Except Gen.engine.TransformError (Gen.engine.Coord α)))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  for t'2 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
    let t'5 := t'2
    let t'8 := t'2
    if (Rs.idx failed t'8).isNone = true then
      match step (Rs.idx coords t'5) with
      | .ok out =>
        coords := Rs.setIdx coords t'5 out
      | .error error =>
        failed := Rs.setIdx failed t'8 (some error)
  return (coords, failed)

end ProjModel

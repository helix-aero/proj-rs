-- Written by formal/extract from src/iso19111/derived.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.model.s10

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.derived.remove_consecutive_inverse {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  if (Int.ofNat steps.size) ≤ (2 : Int) then
    return steps
  let mut indices := Rs.rangeI (0 : Int) (Int.ofNat steps.size)
  for _ in [0:Rs.loopFuel] do
    let mut changed := false
    for position in Rs.rangeI (0 : Int) (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Int.ofNat indices.size) - (1 : Int)))) do
      let (left, right) := (Rs.idx steps (Rs.idx indices position), Rs.idx steps (Rs.idx indices (position + (1 : Int))))
      let cancels := (Gen.iso19111.model.CoordinateOperation.is_equivalent_to (α := α) left (Gen.iso19111.model.CoordinateOperation.inverse (α := α) right)) && (match (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) left, Gen.iso19111.model.CoordinateOperation.target_crs (α := α) right) with | (some source, some target) => (if ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) source target Gen.iso19111.equiv.Equivalence.Equivalent) = true) then true else (match (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) left, Gen.iso19111.model.CoordinateOperation.target_crs (α := α) right) with | _ => false)) | _ => (match (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) left, Gen.iso19111.model.CoordinateOperation.target_crs (α := α) right) with | _ => false))
      if cancels = true then
        let t'1 := Rs.slice indices position (position + (2 : Int))
        indices := Rs.slice indices 0 position ++ Rs.slice indices (position + (2 : Int)) (Int.ofNat indices.size)
        changed := true
        break
    if (¬ (changed = true)) ∨ ((Int.ofNat indices.size) ≤ (2 : Int)) then
      break
  if (Int.ofNat indices.size) = (Int.ofNat steps.size) then
    return steps
  return indices.map (fun (index : Int) => Rs.idx steps index)

end ProjModel

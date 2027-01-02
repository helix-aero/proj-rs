-- Written by formal/extract from src/iso19111/normalize.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s11
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.normalize.s00
import ProjModel.Gen.iso19111.normalize.s02
import ProjModel.Gen.iso19111.normalize.s03
import ProjModel.Gen.iso19111.normalize.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.normalize.concatenated_of {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (steps : (Array (Gen.iso19111.model.ConcatenatedStep α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.ConcatenatedOperation α) := Id.run do
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) ((Gen.iso19111.model.CoordinateOperation.name (α := α) operation) ++ (Gen.iso19111.normalize.NORMALIZED_SUFFIX (α := α) : String))
  identified := ({ identified with domains := Gen.iso19111.model.CoordinateOperation.domains (α := α) operation } : (Gen.iso19111.model.Identified α))
  identified := ({ identified with remarks := (Gen.iso19111.normalize.remarks_of (α := α)) operation } : (Gen.iso19111.model.Identified α))
  identified := ({ identified with identifiers := (Gen.iso19111.model.CoordinateOperation.identifiers (α := α) operation).map (fun (identifier : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.new (α := α)) ("DERIVED_FROM(" ++ (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) ++ ")") (Gen.iso19111.model.Identifier.code' (α := α) identifier)) } : (Gen.iso19111.model.Identified α))
  let accuracy_text := match operation with | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => Gen.iso19111.model.ConcatenatedOperation.accuracy_text' (α := α) concatenated | other => Option.map (fun (x__ : String) => x__) (Gen.iso19111.model.CoordinateOperation.accuracy_text (α := α) other)
  let interpolation := Option.map (fun x => x) ((Gen.iso19111.buildop.concatenation_interpolation (α := α)) (steps.map (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => step.operation)))
  let (source_epoch, target_epoch) := Gen.iso19111.model.CoordinateOperation.epochs (α := α) operation
  return ({ identified := identified, steps := steps, source := some source, target := some target, accuracy := Gen.iso19111.model.CoordinateOperation.accuracy (α := α) operation, accuracy_text := accuracy_text, version := none, computed_name := false, proj_based := none, source_epoch := source_epoch, target_epoch := target_epoch, interpolation := interpolation } : (Gen.iso19111.model.ConcatenatedOperation α))

@[nospecialize] def Gen.iso19111.normalize.normalize_for_visualization {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let t'1 ← (Gen.iso19111.normalize.operation_crs_pair (α := α)) operation
  let (source, target) := t'1
  let (swap_source, swap_target) := (Gen.iso19111.normalize.ends_to_switch (α := α)) source target
  if (¬ (swap_source = true)) ∧ (¬ (swap_target = true)) then
    return (← some operation)
  let mut steps : (Array (Gen.iso19111.model.ConcatenatedStep α)) := #[]
  let mut new_source := source
  let mut new_target := target
  if swap_source = true then
    let t'2 ← (Gen.iso19111.normalize.normalized_crs (α := α)) source
    new_source := t'2
    let t'3 ← (Gen.iso19111.normalize.reversal_step (α := α)) new_source source
    steps := steps.push t'3
  let t'4 := operation
  match t'4 with
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    if (concatenated.proj_based.isNone = true) then
      steps := steps ++ (Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated)
    else
      match t'4 with
      | other =>
        steps := steps.push ({ operation := other, reverse := false } : (Gen.iso19111.model.ConcatenatedStep α))
  | _ =>
    match t'4 with
    | other =>
      steps := steps.push ({ operation := other, reverse := false } : (Gen.iso19111.model.ConcatenatedStep α))
  if swap_target = true then
    let t'8 ← (Gen.iso19111.normalize.normalized_crs (α := α)) target
    new_target := t'8
    let t'9 ← (Gen.iso19111.normalize.reversal_step (α := α)) target new_target
    steps := steps.push t'9
  some (Gen.iso19111.model.CoordinateOperation.Concatenated ((Gen.iso19111.normalize.concatenated_of (α := α)) operation steps new_source new_target))

end ProjModel

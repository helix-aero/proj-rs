-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.model.s08

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.factory.same_registered_crs {α : Type} [Num α] (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) : Bool :=
  (let t'1 := (Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) left) 0, Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) right) 0); match t'1 with | (some left_id, some right_id) => (if (((Rs.eqIgnoreCase (Gen.iso19111.model.Identifier.code_space' (α := α) left_id) (Gen.iso19111.model.Identifier.code_space' (α := α) right_id)) = true) ∧ ((Gen.iso19111.model.Identifier.code' (α := α) left_id) = (Gen.iso19111.model.Identifier.code' (α := α) right_id))) then true else (match t'1 with | _ => Gen.iso19111.model.Crs.is_equivalent_to (α := α) left right)) | _ => (match t'1 with | _ => Gen.iso19111.model.Crs.is_equivalent_to (α := α) left right))

@[nospecialize] def Gen.iso19111.factory.link_geographic_geocentric {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.ConcatenatedStep α))) (source : (Gen.iso19111.model.Crs α)) : (Array (Gen.iso19111.model.ConcatenatedStep α)) := Id.run do
  let mut steps := steps
  let mut index := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (index < (Int.ofNat steps.size)) then break
    if (match Gen.iso19111.model.ConcatenatedStep.operation' (α := α) (Rs.idx steps index) with | Gen.iso19111.model.CoordinateOperation.Conversion _ => true | _ => false) = true then
      index := index + (1 : Int)
      continue
    let some (step_source, step_target) := (Gen.iso19111.factory.owned_endpoints (α := α)) (Rs.idx steps index)
      | index := index + (1 : Int)
        continue
    let some previous := if index = (0 : Int) then (some source) else ((Gen.iso19111.factory.step_endpoints (α := α)) (Rs.idx steps (index - (1 : Int)))).2
      | index := index + (1 : Int)
        continue
    if ((Gen.iso19111.factory.same_registered_crs (α := α)) step_source previous) = true then
      index := index + (1 : Int)
      continue
    if ((Gen.iso19111.factory.same_registered_crs (α := α)) step_target previous) = true then
      steps := Rs.setIdx steps index ({ (Rs.idx steps index) with operation := Gen.iso19111.model.CoordinateOperation.inverse (α := α) (Rs.idx steps index).operation } : (Gen.iso19111.model.ConcatenatedStep α))
      index := index + (1 : Int)
      continue
    let bridge := ((Gen.iso19111.factory.geographic_geocentric_link (α := α)) previous step_source).or ((Gen.iso19111.factory.geographic_geocentric_link (α := α)) previous step_target)
    match bridge with
    | some bridge'1 =>
      steps := Rs.slice steps 0 index ++ #[({ operation := Gen.iso19111.model.CoordinateOperation.Conversion bridge'1, reverse := false } : (Gen.iso19111.model.ConcatenatedStep α))] ++ Rs.slice steps index (Int.ofNat steps.size)
      index := index + (1 : Int)
      continue
    | _ =>
      pure ()
    index := index + (1 : Int)
  return steps

@[nospecialize] def Gen.iso19111.factory.fix_unspecified_step_directions {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.ConcatenatedStep α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Array (Gen.iso19111.model.ConcatenatedStep α)) := Id.run do
  let mut steps := steps
  if (Int.ofNat steps.size) < (2 : Int) then
    return steps
  let reverse_first := match (Gen.iso19111.factory.step_endpoints (α := α)) (Rs.idx steps (0 : Int)) with | (some step_source, some step_target) => (if ((¬ (((Gen.iso19111.factory.same_registered_crs (α := α)) step_source source) = true)) ∧ (((Gen.iso19111.factory.same_registered_crs (α := α)) step_target source) = true)) then true else (match (Gen.iso19111.factory.step_endpoints (α := α)) (Rs.idx steps (0 : Int)) with | _ => false)) | _ => (match (Gen.iso19111.factory.step_endpoints (α := α)) (Rs.idx steps (0 : Int)) with | _ => false)
  if reverse_first = true then
    steps := Rs.setIdx steps (0 : Int) ({ (Rs.idx steps (0 : Int)) with operation := Gen.iso19111.model.CoordinateOperation.inverse (α := α) (Rs.idx steps (0 : Int)).operation } : (Gen.iso19111.model.ConcatenatedStep α))
  let last := (Int.ofNat steps.size) - (1 : Int)
  let reverse_last := match (Gen.iso19111.factory.step_endpoints (α := α)) (Rs.idx steps last) with | (some step_source, some step_target) => (if ((¬ (((Gen.iso19111.factory.same_registered_crs (α := α)) step_target target) = true)) ∧ (((Gen.iso19111.factory.same_registered_crs (α := α)) step_source target) = true)) then true else (match (Gen.iso19111.factory.step_endpoints (α := α)) (Rs.idx steps last) with | _ => false)) | _ => (match (Gen.iso19111.factory.step_endpoints (α := α)) (Rs.idx steps last) with | _ => false)
  if reverse_last = true then
    steps := Rs.setIdx steps last ({ (Rs.idx steps last) with operation := Gen.iso19111.model.CoordinateOperation.inverse (α := α) (Rs.idx steps last).operation } : (Gen.iso19111.model.ConcatenatedStep α))
  let t'2 := Gen.iso19111.factory.link_geographic_geocentric (α := α) steps source
  steps := t'2
  let t'4 := Gen.iso19111.factory.assign_missing_conversion_crs (α := α) steps source target
  steps := t'4
  return steps

end ProjModel

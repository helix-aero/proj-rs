-- Written by formal/extract from src/iso19111/buildop.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s02
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s10

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.buildop.concatenation_interpolation {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Option (Gen.iso19111.model.Crs α)) := Id.run do
  let mut interpolation : (Option (Gen.iso19111.model.Crs α)) := none
  let mut valid := true
  for step in steps do
    if valid = true then
      let sub := (Gen.iso19111.buildop.interpolation_crs_of (α := α)) step
      let t'1 := (interpolation, sub)
      match t'1 with
      | (none, sub'2) =>
        interpolation := sub'2
      | (some current, some sub'3) =>
        if ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) sub'3 current Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
          pure ()
        else
          match t'1 with
          | _ =>
            interpolation := none
            valid := false
      | _ =>
        match t'1 with
        | _ =>
          interpolation := none
          valid := false
  let t'4 := (steps, interpolation)
  match t'4 with
  | (part__6, none) =>
    if ((part__6.size = 2)) then
      let first := Rs.idx part__6 0
      let second := Rs.idx part__6 1
      match (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) first, Gen.iso19111.model.CoordinateOperation.target_crs (α := α) second) with
      | (some (Gen.iso19111.model.Crs.Vertical _), some (Gen.iso19111.model.Crs.Vertical _)) =>
        match (Gen.iso19111.model.CoordinateOperation.target_crs (α := α) first, Gen.iso19111.model.CoordinateOperation.source_crs (α := α) second) with
        | (some geog1, some geog2) =>
          if ((((Gen.iso19111.factory.geographic_of (α := α)) geog1).isSome = true) ∧ (((Gen.iso19111.factory.geographic_of (α := α)) geog2).isSome = true)) ∧ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) geog1 geog2 Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
            interpolation := some geog1
        | _ =>
          pure ()
      | _ =>
        pure ()
    else
      match t'4 with
      | _ =>
        pure ()
  | _ =>
    match t'4 with
    | _ =>
      pure ()
  return interpolation

@[nospecialize] def Gen.iso19111.buildop.concatenation_interpolation_of_steps {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.ConcatenatedStep α))) : (Option (Gen.iso19111.model.Crs α)) :=
  (let operations := steps.map (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => step.operation); Option.map (fun x => x) ((Gen.iso19111.buildop.concatenation_interpolation (α := α)) operations))

end ProjModel

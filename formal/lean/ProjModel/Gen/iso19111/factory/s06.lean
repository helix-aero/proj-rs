-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s05
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.model.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.factory.undoes_projection {α : Type} [Num α] (step : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) : Bool :=
  (let horizontal := match source with | Gen.iso19111.model.Crs.Compound compound => Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) 0 | other => some other; match (step, horizontal) with | (Gen.iso19111.model.CoordinateOperation.Conversion conversion, some (Gen.iso19111.model.Crs.Projected projected)) => (if ((Gen.iso19111.model.Conversion.is_equivalent_to (α := α) conversion (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected)) = true) then true else (match (step, horizontal) with | _ => false)) | _ => (match (step, horizontal) with | _ => false))

@[nospecialize] def Gen.iso19111.factory.assign_missing_conversion_crs {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.ConcatenatedStep α))) (concatenated_source : (Gen.iso19111.model.Crs α)) (concatenated_target : (Gen.iso19111.model.Crs α)) : (Array (Gen.iso19111.model.ConcatenatedStep α)) := Id.run do
  let mut steps := steps
  let len := Int.ofNat steps.size
  if len ≥ (2 : Int) then
    let first_is_bare_conversion := match Gen.iso19111.model.ConcatenatedStep.operation' (α := α) (Rs.idx steps (0 : Int)) with | Gen.iso19111.model.CoordinateOperation.Conversion conversion => (if (((Gen.iso19111.model.Conversion.source_crs (α := α) conversion).isNone = true) ∧ ((Gen.iso19111.model.Conversion.target_crs (α := α) conversion).isNone = true)) then true else (match Gen.iso19111.model.ConcatenatedStep.operation' (α := α) (Rs.idx steps (0 : Int)) with | _ => false)) | _ => (match Gen.iso19111.model.ConcatenatedStep.operation' (α := α) (Rs.idx steps (0 : Int)) with | _ => false)
    if first_is_bare_conversion = true then
      match ((Gen.iso19111.factory.effective_endpoints (α := α)) (Rs.idx steps (1 : Int))).1 with
      | some next =>
        let t'2 := Gen.iso19111.factory.set_effective_endpoints (α := α) (Rs.idx steps (0 : Int)) concatenated_source next
        steps := Rs.setIdx steps (0 : Int) t'2
      | _ =>
        pure ()
  for index in Rs.rangeI (1 : Int) len do
    let mut t'3 : String := default
    let t'4 := Gen.iso19111.model.ConcatenatedStep.operation' (α := α) (Rs.idx steps index)
    match t'4 with
    | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
      let t'7 := index
      if (((Gen.iso19111.model.Conversion.source_crs (α := α) conversion).isNone = true) ∧ ((Gen.iso19111.model.Conversion.target_crs (α := α) conversion).isNone = true)) then
        t'3 := Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)
      else
        match t'4 with
        | _ =>
          let t'10 := index
          continue
    | _ =>
      match t'4 with
      | _ =>
        let t'13 := index
        continue
    let method := t'3
    let previous := ((Gen.iso19111.factory.effective_endpoints (α := α)) (Rs.idx steps (index - (1 : Int)))).2
    let next := (if (decide ((index + (1 : Int)) < len)) then some ((Gen.iso19111.factory.effective_endpoints (α := α)) (Rs.idx steps (index + (1 : Int)))).1 else none).join
    if (index + (1 : Int)) < len then
      match (previous, next) with
      | (some source, some target) =>
        let t'15 := Gen.iso19111.factory.set_effective_endpoints (α := α) (Rs.idx steps index) source target
        steps := Rs.setIdx steps index t'15
        continue
      | _ =>
        pure ()
      if method = "1068" then
        match previous with
        | some (Gen.iso19111.model.Crs.Vertical vertical) =>
          if ((Rs.endsWith (Gen.iso19111.model.VerticalCRS.name (α := α) vertical) (Rs.pStr " height")) = true) ∧ ((Gen.iso19111.model.Axis.direction' (α := α) (Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) vertical))) = "up") then
            let depth := (Gen.iso19111.factory.depth_crs_from_height (α := α)) vertical
            match previous with
            | some source =>
              let t'19 := Gen.iso19111.factory.set_effective_endpoints (α := α) (Rs.idx steps index) source depth
              steps := Rs.setIdx steps index t'19
            | _ =>
              pure ()
        | _ =>
          pure ()
    else
      match previous with
      | some source =>
        if (¬ ((Rs.idx steps index).reverse = true)) ∧ (((Gen.iso19111.factory.undoes_projection (α := α)) (Gen.iso19111.model.ConcatenatedStep.operation' (α := α) (Rs.idx steps index)) source) = true) then
          steps := Rs.setIdx steps index ({ (Rs.idx steps index) with operation := Gen.iso19111.model.CoordinateOperation.inverse (α := α) (Rs.idx steps index).operation } : (Gen.iso19111.model.ConcatenatedStep α))
        let t'24 := Gen.iso19111.factory.set_effective_endpoints (α := α) (Rs.idx steps index) source concatenated_target
        steps := Rs.setIdx steps index t'24
      | _ =>
        pure ()
  return steps

end ProjModel

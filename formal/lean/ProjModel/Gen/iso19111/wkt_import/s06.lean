-- Written by formal/extract from src/iso19111/wkt_import.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.wkt_import.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt_import.fix_intermediate_conversion {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.ConcatenatedStep α))) (index : Int) : (Array (Gen.iso19111.model.ConcatenatedStep α)) := Id.run do
  let mut steps := steps
  if ¬ ((match (Rs.idx steps index).operation with | Gen.iso19111.model.CoordinateOperation.Conversion _ => true | _ => false) = true) then
    return steps
  let (some left, some right) := (Gen.iso19111.model.CoordinateOperation.target_crs (α := α) (Rs.idx steps (index - (1 : Int))).operation, Gen.iso19111.model.CoordinateOperation.source_crs (α := α) (Rs.idx steps (index + (1 : Int))).operation)
    | return steps
  if ((match left with | Gen.iso19111.model.Crs.Projected _ => true | _ => false) = true) ∧ (((Gen.iso19111.wkt_import.is_geographic_crs (α := α)) right) = true) then
    steps := Rs.setIdx steps index ({ (Rs.idx steps index) with operation := Gen.iso19111.model.CoordinateOperation.inverse (α := α) (Rs.idx steps index).operation } : (Gen.iso19111.model.ConcatenatedStep α))
    let t'2 := Gen.iso19111.wkt_import.set_operation_crss (α := α) (Rs.idx steps index).operation left right
    steps := Rs.setIdx steps index ({ (Rs.idx steps index) with operation := t'2 } : (Gen.iso19111.model.ConcatenatedStep α))
    return steps
  let t'4 := Gen.iso19111.wkt_import.set_operation_crss (α := α) (Rs.idx steps index).operation left right
  steps := Rs.setIdx steps index ({ (Rs.idx steps index) with operation := t'4 } : (Gen.iso19111.model.ConcatenatedStep α))
  let name := Gen.iso19111.model.CoordinateOperation.name (α := α) (Rs.idx steps index).operation
  let next_name := Gen.iso19111.model.CoordinateOperation.name (α := α) (Rs.idx steps (index + (1 : Int))).operation
  let (some to, some next_to) := (Rs.find name (Rs.pStr " to "), Rs.find next_name (Rs.pStr " to "))
    | return steps
  let conversion_to := Rs.sliceStr name (to + (Rs.slen " to ")) (Rs.slen name)
  let next_from := Rs.sliceStr next_name 0 next_to
  let next_to_name := Rs.sliceStr next_name (next_to + (Rs.slen " to ")) (Rs.slen next_name)
  if ((¬ ((Rs.contains next_to_name (Rs.pStr conversion_to)) = true)) ∨ ((Rs.contains next_from (Rs.pStr conversion_to)) = true)) ∨ ((Gen.iso19111.model.CoordinateOperation.source_crs (α := α) (Rs.idx steps (index + (1 : Int))).operation).isNone = true) then
    return steps
  steps := Rs.setIdx steps (index + (1 : Int)) ({ (Rs.idx steps (index + (1 : Int))) with operation := Gen.iso19111.model.CoordinateOperation.inverse (α := α) (Rs.idx steps (index + (1 : Int))).operation } : (Gen.iso19111.model.ConcatenatedStep α))
  match Gen.iso19111.model.CoordinateOperation.source_crs (α := α) (Rs.idx steps (index + (1 : Int))).operation with
  | some next_source =>
    let t'7 := index + (1 : Int)
    let t'9 := Gen.iso19111.wkt_import.set_operation_crss (α := α) (Rs.idx steps index).operation left next_source
    steps := Rs.setIdx steps index ({ (Rs.idx steps index) with operation := t'9 } : (Gen.iso19111.model.ConcatenatedStep α))
  | _ =>
    let t'12 := index + (1 : Int)
    pure ()
  return steps

end ProjModel

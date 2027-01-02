-- Written by formal/extract from src/iso19111/bound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.bound.epsg_method_code {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) : Int :=
  Gen.iso19111.model.OperationMethod.epsg_number (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation)

@[nospecialize] def Gen.iso19111.bound.helmert_kind {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) : (Option Gen.iso19111.bound.Helmert) :=
  (let method := Gen.iso19111.model.Transformation.method' (α := α) transformation; let name := Gen.iso19111.model.OperationMethod.name' (α := α) method; let count := Int.ofNat (Gen.iso19111.model.Transformation.parameters' (α := α) transformation).size; let code := (Gen.iso19111.bound.epsg_method_code (α := α)) transformation; if ((count = (7 : Int)) ∧ (((Gen.iso19111.bound.contains_ci (α := α)) name "Coordinate Frame") = true)) ∨ ((decide ((code = (1032 : Int)) ∨ (code = (1132 : Int)) ∨ (code = (9607 : Int)) ∨ (code = (1133 : Int)) ∨ (code = (1140 : Int)) ∨ (code = (1038 : Int)) ∨ (code = (1149 : Int)))) = true) then (some Gen.iso19111.bound.Helmert.CoordinateFrame) else (if ((count = (7 : Int)) ∧ (((Gen.iso19111.bound.contains_ci (α := α)) name "Position Vector") = true)) ∨ ((decide ((code = (1033 : Int)) ∨ (code = (9606 : Int)) ∨ (code = (1037 : Int)))) = true) then (some Gen.iso19111.bound.Helmert.PositionVector) else (if ((count = (3 : Int)) ∧ (((Gen.iso19111.bound.contains_ci (α := α)) name "Geocentric translations") = true)) ∨ ((decide ((code = (1031 : Int)) ∨ (code = (9603 : Int)) ∨ (code = (1035 : Int)))) = true) then (some Gen.iso19111.bound.Helmert.Translation) else none)))

@[nospecialize] def Gen.iso19111.bound.is_gravity_related_height {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) : Bool := Id.run do
  let method := Gen.iso19111.model.Transformation.method' (α := α) transformation
  if ((Gen.iso19111.bound.starts_with_ci (α := α)) (Gen.iso19111.model.OperationMethod.name' (α := α) method) "Geographic3D to GravityRelatedHeight") = true then
    return true
  return (Gen.iso19111.bound.GRAVITY_RELATED_HEIGHT_METHODS (α := α) : (Array Int)).contains (Gen.iso19111.model.OperationMethod.epsg_number (α := α) method)

@[nospecialize] def Gen.iso19111.bound.helmert_for_towgs84 {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.Transformation α)) := Id.run do
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    return some transformation
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let steps := Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated
    if (Int.ofNat steps.size) ≠ (2 : Int) then
      return none
    let derived := match crs with | Gen.iso19111.model.Crs.Projected _ | Gen.iso19111.model.Crs.Derived _ | Gen.iso19111.model.Crs.DerivedProjected _ => true | _ => false
    let accounted_for := match Gen.iso19111.model.ConcatenatedStep.operation' (α := α) (Rs.idx steps (0 : Int)) with | Gen.iso19111.model.CoordinateOperation.Transformation transformation => decide ((Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation)) = "9601") | Gen.iso19111.model.CoordinateOperation.Conversion conversion => derived || (decide ((Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)) = "9601")) | Gen.iso19111.model.CoordinateOperation.Concatenated _ => false
    if ¬ (accounted_for = true) then
      return none
    match Gen.iso19111.model.ConcatenatedStep.operation' (α := α) (Rs.idx steps (1 : Int)) with
    | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
      return some transformation
    | _ =>
      return none
  | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
    return none

end ProjModel

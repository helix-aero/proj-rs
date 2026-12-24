-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound.s00
import ProjModel.Gen.iso19111.compound.s04
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.proj_grid_substitution.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.compound.is_noop {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool := Id.run do
  let mut t'1 : (Except Gen.iso19111.model.FactoryError String) := default
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
    return false
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    t'1 := Gen.iso19111.model.Transformation.export_to_proj_string (α := α) transformation Gen.iso19111.pipeline.ProjLines.Single
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    t'1 := Gen.iso19111.model.ConcatenatedOperation.export_to_proj_string (α := α) concatenated Gen.iso19111.pipeline.ProjLines.Single
  let exported := t'1
  return (Option.map (fun (text : String) => decide (text = "+proj=noop")) exported.toOption).getD false

mutual

partial def Gen.iso19111.compound.get_accuracy {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : α :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Conversion _ => (0.0 : α) | _ => (match Gen.iso19111.model.CoordinateOperation.accuracy (α := α) operation with | some accuracy => accuracy | none => (match operation with | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => (let steps := concatenated.steps.map (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => step.operation); (Gen.iso19111.compound.get_accuracy_of_steps (α := α)) steps) | _ => (-1.0 : α)))

partial def Gen.iso19111.compound.get_accuracy_of_steps {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : α := Id.run do
  let mut accuracy := (-1.0 : α)
  let mut index := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (index < (Int.ofNat operations.size)) then break
    let subops_accuracy := (Gen.iso19111.compound.get_accuracy (α := α)) (Rs.idx operations index)
    if subops_accuracy < (0.0 : α) then
      return (-1.0 : α)
    if accuracy < (0.0 : α) then
      accuracy := (0.0 : α)
    if (subops_accuracy > (0.0 : α)) ∧ ((index + (1 : Int)) < (Int.ofNat operations.size)) then
      let first := Rs.idx operations index
      let second := Rs.idx operations (index + (1 : Int))
      let next_accuracy := (Gen.iso19111.compound.get_accuracy (α := α)) second
      let largest := Num.max subops_accuracy next_accuracy
      if ((next_accuracy > (0.0 : α)) ∧ (((Gen.iso19111.compound.is_etrs89_ensemble_pair (α := α)) first second largest) = true)) ∧ ((((Gen.iso19111.compound.is_noop (α := α)) first) = true) ∨ (((Gen.iso19111.compound.is_noop (α := α)) second) = true)) then
        accuracy := accuracy + largest
        index := index + (2 : Int)
        continue
    accuracy := accuracy + subops_accuracy
    index := index + (1 : Int)
  return accuracy

end

def Gen.iso19111.compound.is_gtiff_shift {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : Bool := Id.run do
  let method_is_gtiff := fun (name : String) => Rs.contains name (Rs.pStr (Gen.iso19111.bound.HORIZONTAL_SHIFT_GTIFF (α := α) : String))
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    if (method_is_gtiff (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation))) = true then
      return true
    return (Gen.iso19111.factory.CoordinateOperationContext.uses_proj_grid_names (α := α) context) && ((Option.map (fun (substituted : (Gen.iso19111.model.Transformation α)) => method_is_gtiff (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) substituted))) ((Gen.iso19111.proj_grid_substitution.substitute_proj_alternative_grid_names (α := α)) transformation (Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context)).toOption.join).getD false)
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    return method_is_gtiff (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion))
  | Gen.iso19111.model.CoordinateOperation.Concatenated _ =>
    return false

end ProjModel

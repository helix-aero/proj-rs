-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.buildop.s01
import ProjModel.Gen.iso19111.crs_ops.s01
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.model.ParameterValue.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.ParameterValue α)) (other : (Gen.iso19111.model.ParameterValue α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  match (self, other) with | (Gen.iso19111.model.ParameterValue.Measure left, Gen.iso19111.model.ParameterValue.Measure right) => (Gen.iso19111.buildop.measures_equivalent (α := α)) left right criterion | (Gen.iso19111.model.ParameterValue.String left, Gen.iso19111.model.ParameterValue.String right) | (Gen.iso19111.model.ParameterValue.Filename left, Gen.iso19111.model.ParameterValue.Filename right) => decide (left = right) | (Gen.iso19111.model.ParameterValue.Integer left, Gen.iso19111.model.ParameterValue.Integer right) => decide (left = right) | (Gen.iso19111.model.ParameterValue.Boolean left, Gen.iso19111.model.ParameterValue.Boolean right) => decide (left = right) | _ => false

def Gen.iso19111.model.OperationParameter.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameter α)) (other : (Gen.iso19111.model.OperationParameter α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  (Gen.iso19111.buildop.identified_names_match (α := α)) (Gen.iso19111.model.OperationParameter.name (α := α) self) (Gen.iso19111.model.OperationParameter.name (α := α) other) criterion

def Gen.iso19111.model.OperationMethod.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) (other : (Gen.iso19111.model.OperationMethod α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if ¬ (((Gen.iso19111.buildop.identified_names_match (α := α)) self.name other.name criterion) = true) then
    return false
  if (Int.ofNat self.parameters.size) ≠ (Int.ofNat other.parameters.size) then
    return false
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return (self.parameters.zip other.parameters).all (fun ((left, right) : ((Gen.iso19111.model.OperationParameter α) × (Gen.iso19111.model.OperationParameter α))) => Gen.iso19111.model.OperationParameter.is_equivalent_to_with (α := α) left right criterion)
  let mut used := Array.replicate (Int.toNat (Int.ofNat other.parameters.size)) false
  for parameter in self.parameters do
    let some index := ((other.parameters.mapIdx fun k x => ((k : Int), x)).findIdx? (fun ((index, other'1) : (Int × (Gen.iso19111.model.OperationParameter α))) => (!(Rs.idx used index)) && (Gen.iso19111.model.OperationParameter.is_equivalent_to_with (α := α) parameter other'1 criterion))).map Int.ofNat
      | return false
    used := Rs.setIdx used index true
  return true

def Gen.iso19111.model.ConcatenatedOperation.export_to_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) (lines : Gen.iso19111.pipeline.ProjLines) : (Except Gen.iso19111.model.FactoryError String) := do
  let mut formatter := Gen.iso19111.pipeline.PipelineFormatter.with_grid_steps (α := α) ((Gen.iso19111.pipeline.PipelineFormatter.with_grid_names (α := α)) #[])
  let t'2 ← Gen.iso19111.model.ConcatenatedOperation.export_steps (α := α) self formatter
  formatter := t'2
  return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter lines

def Gen.iso19111.model.ConcatenatedOperation.proj_based_transformation {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Transformation α))) := do
  if ¬ ((Gen.iso19111.model.ConcatenatedOperation.is_proj_based (α := α) self) = true) then
    return none
  let t'1 ← Gen.iso19111.model.ConcatenatedOperation.export_to_proj_string (α := α) ({ self with source_epoch := none, target_epoch := none } : (Gen.iso19111.model.ConcatenatedOperation α)) Gen.iso19111.pipeline.ProjLines.Single
  let text := t'1
  return some ({ identified := self.identified, method := (Gen.iso19111.model.OperationMethod.create (α := α)) ("PROJ-based operation method (approximate): " ++ text) #[], parameters := #[], source := self.source, target := self.target, interpolation := none, accuracy := self.accuracy, accuracy_text := Gen.iso19111.model.ConcatenatedOperation.accuracy_text' (α := α) self, version := self.version, point_motion := false, forward := none, inverted := false, source_epoch := none, target_epoch := none, ballpark := self.steps.any (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) (Gen.iso19111.model.ConcatenatedStep.operation' (α := α) step)) } : (Gen.iso19111.model.Transformation α))

mutual

partial def Gen.iso19111.model.CoordinateOperation.reads_input_time {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  (let t'1 := self; match t'1 with | Gen.iso19111.model.CoordinateOperation.Conversion operation => (Option.map (fun (text : String) => (let plus := (Rs.words text).map (fun (word : String) => if (Rs.startsWith word (Rs.pChar '+')) = true then word else ("+" ++ word)); (Gen.iso19111.buildop.pipeline_requires_input_time (α := α)) (Rs.join plus " "))) (Gen.iso19111.model.OperationMethod.proj_based_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) operation))).getD false | Gen.iso19111.model.CoordinateOperation.Transformation operation => Gen.iso19111.model.Transformation.requires_per_coordinate_input_time (α := α) operation | Gen.iso19111.model.CoordinateOperation.Concatenated operation => (if (operation.proj_based.isSome = true) then ((Option.map (fun (text : String) => (Gen.iso19111.buildop.pipeline_requires_input_time (α := α)) text) (Gen.iso19111.model.ConcatenatedOperation.export_to_proj_string (α := α) operation Gen.iso19111.pipeline.ProjLines.Single).toOption).getD false) else (match t'1 with | Gen.iso19111.model.CoordinateOperation.Concatenated operation => operation.steps.any (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => Gen.iso19111.model.CoordinateOperation.requires_per_coordinate_input_time (α := α) step.operation) | _ => default)) | _ => (match t'1 with | Gen.iso19111.model.CoordinateOperation.Concatenated operation => operation.steps.any (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => Gen.iso19111.model.CoordinateOperation.requires_per_coordinate_input_time (α := α) step.operation) | _ => default))

partial def Gen.iso19111.model.CoordinateOperation.requires_per_coordinate_input_time {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  (Gen.iso19111.model.CoordinateOperation.epochs (α := α) self).1.isNone && (Gen.iso19111.model.CoordinateOperation.reads_input_time (α := α) self)

end

def Gen.iso19111.model.Conversion.alter_parameters_linear_unit {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (change : (Gen.iso19111.crs_ops.ParameterLinearUnit α)) : (Gen.iso19111.model.Conversion α) := Id.run do
  let mut parameters : (Array (Gen.iso19111.model.Parameter α)) := #[]
  let mut changed := false
  for parameter in self.parameters do
    match (Gen.iso19111.crs_ops.relabel_linear (α := α)) parameter change with
    | some updated =>
      parameters := parameters.push updated
      changed := true
    | _ =>
      parameters := parameters.push parameter
  if ¬ (changed = true) then
    return self
  let mut conversion := self
  conversion := ({ conversion with parameters := parameters } : (Gen.iso19111.model.Conversion α))
  conversion := ({ conversion with identified := (Gen.iso19111.model.Identified.named (α := α)) "unknown" } : (Gen.iso19111.model.Conversion α))
  return conversion

def Gen.iso19111.model.OperationMethod.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) (other : (Gen.iso19111.model.OperationMethod α)) : Bool :=
  Gen.iso19111.model.OperationMethod.is_equivalent_to_with (α := α) self other Gen.iso19111.equiv.Equivalence.Strict

def Gen.iso19111.model.OperationParameter.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameter α)) (other : (Gen.iso19111.model.OperationParameter α)) : Bool :=
  Gen.iso19111.model.OperationParameter.is_equivalent_to_with (α := α) self other Gen.iso19111.equiv.Equivalence.Strict

def Gen.iso19111.model.OperationParameterValue.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameterValue α)) (other : (Gen.iso19111.model.OperationParameterValue α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  (Gen.iso19111.model.OperationParameter.is_equivalent_to_with (α := α) self.parameter other.parameter criterion) && (Gen.iso19111.model.ParameterValue.is_equivalent_to_with (α := α) self.value other.value criterion)

def Gen.iso19111.model.OperationParameterValue.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameterValue α)) (other : (Gen.iso19111.model.OperationParameterValue α)) : Bool :=
  Gen.iso19111.model.OperationParameterValue.is_equivalent_to_with (α := α) self other Gen.iso19111.equiv.Equivalence.Strict

def Gen.iso19111.model.ParameterValue.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.ParameterValue α)) (other : (Gen.iso19111.model.ParameterValue α)) : Bool :=
  Gen.iso19111.model.ParameterValue.is_equivalent_to_with (α := α) self other Gen.iso19111.equiv.Equivalence.Strict

def Gen.iso19111.model.ProjectedCRS.alter_parameters_linear_unit {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) (change : (Gen.iso19111.crs_ops.ParameterLinearUnit α)) : (Gen.iso19111.model.ProjectedCRS α) := Id.run do
  let mut crs := self
  crs := ({ crs with conversion := Gen.iso19111.model.Conversion.alter_parameters_linear_unit (α := α) self.conversion change } : (Gen.iso19111.model.ProjectedCRS α))
  crs := ({ crs with identified := ({ crs.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ProjectedCRS α))
  return crs

end ProjModel

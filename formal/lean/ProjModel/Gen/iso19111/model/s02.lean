-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s01
import ProjModel.Gen.iso19111.crs_ops.s01
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.parammap.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.model.ParameterValue.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.ParameterValue α)) (other : (Gen.iso19111.model.ParameterValue α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  match (self, other) with | (Gen.iso19111.model.ParameterValue.Measure left, Gen.iso19111.model.ParameterValue.Measure right) => (Gen.iso19111.buildop.measures_equivalent (α := α)) left right criterion | (Gen.iso19111.model.ParameterValue.String left, Gen.iso19111.model.ParameterValue.String right) | (Gen.iso19111.model.ParameterValue.Filename left, Gen.iso19111.model.ParameterValue.Filename right) => decide (left = right) | (Gen.iso19111.model.ParameterValue.Integer left, Gen.iso19111.model.ParameterValue.Integer right) => decide (left = right) | (Gen.iso19111.model.ParameterValue.Boolean left, Gen.iso19111.model.ParameterValue.Boolean right) => decide (left = right) | _ => false

@[nospecialize] def Gen.iso19111.model.OperationMethod.epsg_text {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) : String :=
  if self.code.isEmpty = true then ((Gen.iso19111.parammap.method_code_by_name (α := α)) self.name) else self.code

@[nospecialize] def Gen.iso19111.model.OperationParameter.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameter α)) (other : (Gen.iso19111.model.OperationParameter α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  (Gen.iso19111.buildop.identified_names_match (α := α)) (Gen.iso19111.model.OperationParameter.name (α := α) self) (Gen.iso19111.model.OperationParameter.name (α := α) other) criterion

@[nospecialize] def Gen.iso19111.model.OperationMethod.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) (other : (Gen.iso19111.model.OperationMethod α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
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

@[nospecialize] def Gen.iso19111.model.OperationMethod.epsg_number {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) : Int := Id.run do
  let identified := if self.code_space = "EPSG" then ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) self.code).toOption.getD (0 : Int)) else (0 : Int)
  if identified ≠ (0 : Int) then
    return identified
  return (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) ((Gen.iso19111.parammap.method_code_by_name (α := α)) self.name)).toOption.getD (0 : Int)

@[nospecialize] def Gen.iso19111.model.Transformation.has_translation_inverse {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : Bool :=
  match Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.OperationMethod.epsg_text (α := α) self.method) with | .ok 1031 | .ok 9603 | .ok 1035 | .ok 9604 | .ok 9605 | .ok 9601 | .ok 9619 | .ok 9660 | .ok 9618 | .ok 9616 | .ok 9656 => true | _ => false

@[nospecialize] def Gen.iso19111.model.Transformation.requires_per_coordinate_input_time {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : Bool :=
  (let code := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.OperationMethod.epsg_text (α := α) self.method)).toOption.getD (0 : Int); let name := Rs.lower self.method.name; ((Rs.contains name (Rs.pStr "time dependent")) || (Rs.contains name (Rs.pStr "time-dependent"))) || ((decide (self.method.code_space = "EPSG")) && (decide ((1053 : Int) ≤ code) && decide (code ≤ (1058 : Int)))))

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.has_west_south_axes {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : Bool :=
  (match Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) self)) with | "9819" | "1042" => true | _ => false) && (let part__1 := Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) self); if ((part__1.size = 2)) ∧ (let first := Rs.idx part__1 0; let second := Rs.idx part__1 1; (((Gen.iso19111.model.Axis.direction' (α := α) first) = "west") ∧ ((Gen.iso19111.model.Axis.direction' (α := α) second) = "south"))) then (let first := Rs.idx part__1 0; let second := Rs.idx part__1 1; true) else (match Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) self) with | _ => false))

@[nospecialize] def Gen.iso19111.model.Conversion.alter_parameters_linear_unit {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (change : (Gen.iso19111.crs_ops.ParameterLinearUnit α)) : (Gen.iso19111.model.Conversion α) := Id.run do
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

@[nospecialize] def Gen.iso19111.model.OperationMethod.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) (other : (Gen.iso19111.model.OperationMethod α)) : Bool :=
  Gen.iso19111.model.OperationMethod.is_equivalent_to_with (α := α) self other Gen.iso19111.equiv.Equivalence.Strict

@[nospecialize] def Gen.iso19111.model.OperationParameter.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameter α)) (other : (Gen.iso19111.model.OperationParameter α)) : Bool :=
  Gen.iso19111.model.OperationParameter.is_equivalent_to_with (α := α) self other Gen.iso19111.equiv.Equivalence.Strict

@[nospecialize] def Gen.iso19111.model.OperationParameterValue.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameterValue α)) (other : (Gen.iso19111.model.OperationParameterValue α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  (Gen.iso19111.model.OperationParameter.is_equivalent_to_with (α := α) self.parameter other.parameter criterion) && (Gen.iso19111.model.ParameterValue.is_equivalent_to_with (α := α) self.value other.value criterion)

@[nospecialize] def Gen.iso19111.model.OperationParameterValue.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameterValue α)) (other : (Gen.iso19111.model.OperationParameterValue α)) : Bool :=
  Gen.iso19111.model.OperationParameterValue.is_equivalent_to_with (α := α) self other Gen.iso19111.equiv.Equivalence.Strict

@[nospecialize] def Gen.iso19111.model.ParameterValue.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.ParameterValue α)) (other : (Gen.iso19111.model.ParameterValue α)) : Bool :=
  Gen.iso19111.model.ParameterValue.is_equivalent_to_with (α := α) self other Gen.iso19111.equiv.Equivalence.Strict

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.alter_parameters_linear_unit {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) (change : (Gen.iso19111.crs_ops.ParameterLinearUnit α)) : (Gen.iso19111.model.ProjectedCRS α) := Id.run do
  let mut crs := self
  crs := ({ crs with conversion := Gen.iso19111.model.Conversion.alter_parameters_linear_unit (α := α) self.conversion change } : (Gen.iso19111.model.ProjectedCRS α))
  crs := ({ crs with identified := ({ crs.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ProjectedCRS α))
  return crs

end ProjModel

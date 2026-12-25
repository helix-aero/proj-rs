-- Written by formal/extract from src/iso19111/equiv.rs, src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s03
import ProjModel.Gen.iso19111.buildop.s04
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s01
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

mutual

@[nospecialize] partial def Gen.iso19111.equiv.conversion_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Conversion α)) (right : (Gen.iso19111.model.Conversion α)) : Bool :=
  (Gen.iso19111.equiv.conversion_equivalent_for (α := α)) left right Gen.iso19111.equiv.Equivalence.Strict

@[nospecialize] partial def Gen.iso19111.equiv.conversion_equivalent_for {α : Type} [Num α] (left : (Gen.iso19111.model.Conversion α)) (right : (Gen.iso19111.model.Conversion α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if ((criterion ≠ Gen.iso19111.equiv.Equivalence.Strict) ∧ ((Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) left)) ≠ (Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) right)))) ∧ (((Gen.iso19111.equiv.spherical_method_pair (α := α)) (Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) left)) (Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) right))) = true) then
    return (Gen.iso19111.equiv.spherical_pair_parameters_match (α := α)) left right
  if criterion ≠ Gen.iso19111.equiv.Equivalence.Strict then
    return Gen.iso19111.model.Conversion.is_equivalent_to_with (α := α) left right criterion
  return ((((Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.Conversion.name (α := α) left) (Gen.iso19111.model.Conversion.name (α := α) right)) && (decide ((Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) left)) = (Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) right))))) && (decide ((Int.ofNat (Gen.iso19111.model.Conversion.parameters' (α := α) left).size) = (Int.ofNat (Gen.iso19111.model.Conversion.parameters' (α := α) right).size)))) && (((Gen.iso19111.model.Conversion.parameters' (α := α) left).zip (Gen.iso19111.model.Conversion.parameters' (α := α) right)).all (fun ((left'1, right'2) : ((Gen.iso19111.model.Parameter α) × (Gen.iso19111.model.Parameter α))) => (Gen.iso19111.equiv.parameter_equivalent (α := α)) left'1 right'2))

@[nospecialize] partial def Gen.iso19111.model.Conversion.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (other : (Gen.iso19111.model.Conversion α)) : Bool :=
  (Gen.iso19111.equiv.conversion_equivalent (α := α)) self other

@[nospecialize] partial def Gen.iso19111.model.Conversion.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (other : (Gen.iso19111.model.Conversion α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return Gen.iso19111.model.Conversion.is_equivalent_to (α := α) self other
  if ¬ ((Gen.iso19111.model.OperationMethod.is_equivalent_to_with (α := α) (Gen.iso19111.model.Conversion.exposed_method (α := α) self) (Gen.iso19111.model.Conversion.exposed_method (α := α) other) criterion) = true) then
    return false
  if ((Gen.iso19111.buildop.values_equivalent (α := α)) self.parameters other.parameters criterion) = true then
    return true
  return ((decide (self.method.code = "9802")) && (decide (other.method.code = "9802"))) && ((Gen.iso19111.buildop.lcc2sp_parallels_swapped (α := α)) self other)

end

@[nospecialize] partial def Gen.iso19111.equiv.operations_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.CoordinateOperation α)) (right : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  match (left, right) with | (Gen.iso19111.model.CoordinateOperation.Transformation left'1, Gen.iso19111.model.CoordinateOperation.Transformation right'2) => (Gen.iso19111.equiv.transformation_equivalent (α := α)) left'1 right'2 | (Gen.iso19111.model.CoordinateOperation.Conversion left'3, Gen.iso19111.model.CoordinateOperation.Conversion right'4) => Gen.iso19111.model.Conversion.is_equivalent_to (α := α) left'3 right'4 | (Gen.iso19111.model.CoordinateOperation.Concatenated left'5, Gen.iso19111.model.CoordinateOperation.Concatenated right'6) => (((Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.ConcatenatedOperation.name (α := α) left'5) (Gen.iso19111.model.ConcatenatedOperation.name (α := α) right'6)) && (decide ((Int.ofNat (Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) left'5).size) = (Int.ofNat (Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) right'6).size)))) && (((Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) left'5).zip (Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) right'6)).all (fun ((left'7, right'8) : ((Gen.iso19111.model.ConcatenatedStep α) × (Gen.iso19111.model.ConcatenatedStep α))) => (Gen.iso19111.equiv.operations_equivalent (α := α)) (Gen.iso19111.model.ConcatenatedStep.operation' (α := α) left'7) (Gen.iso19111.model.ConcatenatedStep.operation' (α := α) right'8))) | _ => false

end ProjModel

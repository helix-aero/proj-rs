-- Written by formal/extract from src/iso19111/equiv.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.equiv.meridian_value {α : Type} [Num α] (axis : (Gen.iso19111.model.Axis α)) : (Option α) :=
  Option.map (fun (meridian : (Gen.iso19111.model.Meridian α)) => Gen.iso19111.model.Measure.value' (α := α) (Gen.iso19111.model.Meridian.longitude' (α := α) meridian)) (Gen.iso19111.model.Axis.meridian' (α := α) axis)

@[nospecialize] def Gen.iso19111.equiv.axis_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Axis α)) (right : (Gen.iso19111.model.Axis α)) : Bool :=
  (((((Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.Axis.name' (α := α) left) (Gen.iso19111.model.Axis.name' (α := α) right)) && (decide ((Gen.iso19111.model.Axis.abbreviation' (α := α) left) = (Gen.iso19111.model.Axis.abbreviation' (α := α) right)))) && (decide ((Gen.iso19111.model.Axis.direction' (α := α) left) = (Gen.iso19111.model.Axis.direction' (α := α) right)))) && (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left)) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) right))))) && (decide ((match ((Gen.iso19111.equiv.meridian_value (α := α)) left), ((Gen.iso19111.equiv.meridian_value (α := α)) right) with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = true))

@[nospecialize] def Gen.iso19111.equiv.cs_axes_match {α : Type} [Num α] (left : (Array (Gen.iso19111.model.Axis α))) (right : (Array (Gen.iso19111.model.Axis α))) : Bool :=
  (decide ((Int.ofNat left.size) = (Int.ofNat right.size))) && ((left.zip right).all (fun ((left'1, right'2) : ((Gen.iso19111.model.Axis α) × (Gen.iso19111.model.Axis α))) => (Gen.iso19111.equiv.axis_equivalent (α := α)) left'1 right'2))

@[nospecialize] def Gen.iso19111.equiv.cs_axes_match_for {α : Type} [Num α] (left : (Array (Gen.iso19111.model.Axis α))) (right : (Array (Gen.iso19111.model.Axis α))) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return (Gen.iso19111.equiv.cs_axes_match (α := α)) left right
  return (decide ((Int.ofNat left.size) = (Int.ofNat right.size))) && ((left.zip right).all (fun ((left'1, right'2) : ((Gen.iso19111.model.Axis α) × (Gen.iso19111.model.Axis α))) => (let (left_si, right_si) := (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left'1), Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) right'2)); (decide ((Gen.iso19111.model.Axis.direction' (α := α) left'1) = (Gen.iso19111.model.Axis.direction' (α := α) right'2))) && (decide ((Num.abs (left_si - right_si)) ≤ ((1.0e-10 : α) * (Num.abs left_si)))))))

@[nospecialize] def Gen.iso19111.equiv.measure_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Measure α)) (right : (Gen.iso19111.model.Measure α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then (decide ((Gen.iso19111.model.Measure.beq (α := α) left right) = true)) else ((Gen.iso19111.equiv.close_si (α := α)) (Gen.iso19111.model.Measure.si_value (α := α) left) (Gen.iso19111.model.Measure.si_value (α := α) right) (1.0e-10 : α))

@[nospecialize] def Gen.iso19111.equiv.parameter_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Parameter α)) (right : (Gen.iso19111.model.Parameter α)) : Bool :=
  ((decide ((Gen.iso19111.model.Parameter.code' (α := α) left) = (Gen.iso19111.model.Parameter.code' (α := α) right))) && (decide ((Gen.iso19111.model.Parameter.name' (α := α) left) = (Gen.iso19111.model.Parameter.name' (α := α) right)))) && (match (Gen.iso19111.model.Parameter.value' (α := α) left, Gen.iso19111.model.Parameter.value' (α := α) right) with | (Gen.iso19111.model.ParameterValue.Measure left'1, Gen.iso19111.model.ParameterValue.Measure right'2) => (decide (Num.eq (Gen.iso19111.model.Measure.value' (α := α) left'1) (Gen.iso19111.model.Measure.value' (α := α) right'2))) && (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) left'1)) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) right'2)))) | (Gen.iso19111.model.ParameterValue.String left'3, Gen.iso19111.model.ParameterValue.String right'4) => decide (left'3 = right'4) | (Gen.iso19111.model.ParameterValue.Integer left'5, Gen.iso19111.model.ParameterValue.Integer right'6) => decide (left'5 = right'6) | (Gen.iso19111.model.ParameterValue.Filename left'7, Gen.iso19111.model.ParameterValue.Filename right'8) => decide (left'7 = right'8) | (Gen.iso19111.model.ParameterValue.Boolean left'9, Gen.iso19111.model.ParameterValue.Boolean right'10) => decide (left'9 = right'10) | _ => false)

@[nospecialize] def Gen.iso19111.equiv.parameter_value_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Parameter α)) (right : (Gen.iso19111.model.Parameter α)) : Bool :=
  match (Gen.iso19111.model.Parameter.value' (α := α) left, Gen.iso19111.model.Parameter.value' (α := α) right) with | (Gen.iso19111.model.ParameterValue.Measure left'1, Gen.iso19111.model.ParameterValue.Measure right'2) => (decide (Num.eq (Gen.iso19111.model.Measure.value' (α := α) left'1) (Gen.iso19111.model.Measure.value' (α := α) right'2))) && (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) left'1)) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) right'2)))) | _ => false

@[nospecialize] def Gen.iso19111.equiv.cs_axes_match_refs {α : Type} [Num α] (left : (Array (Gen.iso19111.model.Axis α))) (right : (Array (Gen.iso19111.model.Axis α))) : Bool :=
  (decide ((Int.ofNat left.size) = (Int.ofNat right.size))) && ((left.zip right).all (fun ((left'1, right'2) : ((Gen.iso19111.model.Axis α) × (Gen.iso19111.model.Axis α))) => (Gen.iso19111.equiv.axis_equivalent (α := α)) left'1 right'2))

@[nospecialize] def Gen.iso19111.equiv.axis_direction_unit {α : Type} [Num α] (left : (Gen.iso19111.model.Axis α)) (right : (Gen.iso19111.model.Axis α)) : Bool :=
  ((((decide ((Gen.iso19111.model.Axis.direction' (α := α) left) = (Gen.iso19111.model.Axis.direction' (α := α) right))) && (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left)) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) right))))) && (decide (Num.eq (Gen.iso19111.model.Axis.unit' (α := α) left).factor (Gen.iso19111.model.Axis.unit' (α := α) right).factor))) && (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left)) = (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) right))))) && (decide ((match ((Gen.iso19111.equiv.meridian_value (α := α)) left), ((Gen.iso19111.equiv.meridian_value (α := α)) right) with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = true))

@[nospecialize] def Gen.iso19111.equiv.direction_and_unit {α : Type} [Num α] (left : (Gen.iso19111.model.Axis α)) (right : (Gen.iso19111.model.Axis α)) : Bool :=
  (let scale := Num.abs (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left)); ((decide ((Gen.iso19111.model.Axis.direction' (α := α) left) = (Gen.iso19111.model.Axis.direction' (α := α) right))) && (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left)) = (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) right))))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left)) - (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) right)))) ≤ ((1.0e-10 : α) * scale))))

@[nospecialize] def Gen.iso19111.equiv.directions_and_units {α : Type} [Num α] (left : (Array (Gen.iso19111.model.Axis α))) (right : (Array (Gen.iso19111.model.Axis α))) : Bool :=
  (decide ((Int.ofNat left.size) = (Int.ofNat right.size))) && ((left.zip right).all (fun ((left'1, right'2) : ((Gen.iso19111.model.Axis α) × (Gen.iso19111.model.Axis α))) => (Gen.iso19111.equiv.direction_and_unit (α := α)) left'1 right'2))

end ProjModel

-- Written by formal/extract from src/iso19111/buildop.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.buildop.measure_ref {α : Type} [Num α] (value : (Gen.iso19111.model.ParameterValue α)) : (Option (Gen.iso19111.model.Measure α)) :=
  match value with | Gen.iso19111.model.ParameterValue.Measure measure => some measure | _ => none

@[nospecialize] def Gen.iso19111.buildop.neutral_parameter {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) : Bool := Id.run do
  let Gen.iso19111.model.ParameterValue.Measure measure := parameter.value
    | return false
  if (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) measure)) = Gen.iso19111.model.UnitKind.Scale then
    return decide (Num.eq (Gen.iso19111.model.Measure.si_value (α := α) measure) (1.0 : α))
  else
    return decide (Num.eq (Gen.iso19111.model.Measure.si_value (α := α) measure) (0.0 : α))

@[nospecialize] def Gen.iso19111.buildop.identified_names_match {α : Type} [Num α] (left : String) (right : String) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return Rs.eqIgnoreCase left right
  return (((Gen.iso19111.buildop.names_match (α := α)) left right) || ((decide (left = "unknown")) && (decide (right = "unnamed")))) || ((decide (left = "unnamed")) && (decide (right = "unknown")))

@[nospecialize] def Gen.iso19111.buildop.parameter_names_match {α : Type} [Num α] (left : (Gen.iso19111.model.Parameter α)) (right : (Gen.iso19111.model.Parameter α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if ((Gen.iso19111.buildop.identified_names_match (α := α)) left.name right.name criterion) = true then
    return true
  if criterion ≠ Gen.iso19111.equiv.Equivalence.Equivalent then
    return false
  let left_code := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) left.code).toOption.getD (0 : Int)
  let right_code := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) right.code).toOption.getD (0 : Int)
  return (decide (left_code ≠ (0 : Int))) && (decide (left_code = right_code))

@[nospecialize] def Gen.iso19111.buildop.measures_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Measure α)) (right : (Gen.iso19111.model.Measure α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return (decide (Num.eq (Gen.iso19111.model.Measure.value' (α := α) left) (Gen.iso19111.model.Measure.value' (α := α) right))) && (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) left)) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) right))))
  let left_si := Gen.iso19111.model.Measure.si_value (α := α) left
  let right_si := Gen.iso19111.model.Measure.si_value (α := α) right
  if ((Num.isInfinite left_si) = true) ∧ ((Num.isInfinite right_si) = true) then
    return decide ((!(Num.isSignNegative left_si)) = (!(Num.isSignNegative right_si)))
  let difference := left_si - right_si
  let tolerance := (2.0e-10 : α) * (Num.max (Num.abs left_si) (Num.abs right_si))
  if (Num.abs difference) ≤ tolerance then
    return true
  if ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) left)) = Gen.iso19111.model.UnitKind.Angular) ∧ ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) right)) = Gen.iso19111.model.UnitKind.Angular) then
    let turns := Num.round (difference / (Rs.tau : α))
    let residual := difference - (turns * (Rs.tau : α))
    return decide ((Num.abs residual) ≤ tolerance)
  return false

@[nospecialize] def Gen.iso19111.buildop.point_motion_name {α : Type} [Num α] (name : String) (source : (Option α)) (target : (Option α)) : String := Id.run do
  let (some source'1, some target'2) := (source, target)
    | return name
  let base := (Option.map (fun ((base, _) : (String × String)) => base) (Rs.splitOnce name (Rs.pStr " from epoch "))).getD name
  return base ++ " from epoch " ++ (Num.disp ((Gen.iso19111.json.rounded_epoch_in_decimal_year (α := α)) source'1)) ++ " to epoch " ++ (Num.disp ((Gen.iso19111.json.rounded_epoch_in_decimal_year (α := α)) target'2))

@[nospecialize] def Gen.iso19111.buildop.is_degree {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) unit) = Gen.iso19111.model.UnitKind.Angular)) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit) - (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))))) < (1.0e-10 : α)))

@[nospecialize] def Gen.iso19111.buildop.is_metre {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) unit) = Gen.iso19111.model.UnitKind.Linear)) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit) - (1.0 : α))) < (1.0e-10 : α)))

@[nospecialize] def Gen.iso19111.buildop.reject_nested_pipeline {α : Type} [Num α] (text : String) : (Except Gen.iso19111.model.FactoryError Unit) := do
  let mut pipelines := (0 : Int)
  let mut saw_step := false
  for token in Rs.words text do
    let token'1 := Rs.trimStartMatches token (Rs.pChar '+')
    if token'1 = "step" then
      saw_step := true
    if token'1 = "proj=pipeline" then
      pipelines := pipelines + (1 : Int)
      if (pipelines > (1 : Int)) ∧ (saw_step = true) then
        throw (Gen.iso19111.model.FactoryError.Unsupported "PROJBasedOperation::create() failed: nested pipeline")
  return ()

@[nospecialize] def Gen.iso19111.buildop.angles_lengths {α : Type} [Num α] (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Array (Gen.iso19111.model.ParameterValue α)) :=
  #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.buildop.long_lengths {α : Type} [Num α] (longitude : α) (false_easting : α) (false_northing : α) : (Array (Gen.iso19111.model.ParameterValue α)) :=
  #[(Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.buildop.angles_scale_lengths {α : Type} [Num α] (latitude : α) (longitude : α) (scale : α) (false_easting : α) (false_northing : α) : (Array (Gen.iso19111.model.ParameterValue α)) :=
  #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.scale (α := α)) scale, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

end ProjModel

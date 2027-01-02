-- Written by formal/extract from src/iso19111/transform_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.transform_export.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.transform_export.approximate_unit {α : Type} [Num α] (code : Int) : (Option (α × (Gen.iso19111.model.UnitOfMeasure α))) := Id.run do
  let mut t'1 : (α × (Gen.iso19111.model.UnitOfMeasure α)) := default
  let t'2 := code
  let part__3 := t'2
  if ((8605 : Int) ≤ part__3 ∧ part__3 ≤ (8607 : Int)) then
    t'1 := ((1.0 : α), Gen.iso19111.model.UnitOfMeasure.metre (α := α))
  else
    let part__4 := t'2
    if ((8608 : Int) ≤ part__4 ∧ part__4 ≤ (8610 : Int)) then
      t'1 := ((Gen.iso19111.transform_export.ARC_SECOND (α := α) : α), (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "arc-second" (Gen.iso19111.transform_export.ARC_SECOND (α := α) : α) Gen.iso19111.model.UnitKind.Angular)
    else
      match t'2 with
      | 8611 =>
        t'1 := ((Gen.iso19111.transform_export.PARTS_PER_MILLION (α := α) : α), (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "parts per million" (Gen.iso19111.transform_export.PARTS_PER_MILLION (α := α) : α) Gen.iso19111.model.UnitKind.Scale)
      | _ =>
        let part__7 := t'2
        if ((1040 : Int) ≤ part__7 ∧ part__7 ≤ (1042 : Int)) then
          t'1 := ((Gen.iso19111.transform_export.METRE_PER_YEAR (α := α) : α), (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "metres per year" (Gen.iso19111.transform_export.METRE_PER_YEAR (α := α) : α) Gen.iso19111.model.UnitKind.Linear)
        else
          let part__8 := t'2
          if ((1043 : Int) ≤ part__8 ∧ part__8 ≤ (1045 : Int)) then
            t'1 := ((Gen.iso19111.transform_export.ARC_SECOND_PER_YEAR (α := α) : α), (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "arc-seconds per year" (Gen.iso19111.transform_export.ARC_SECOND_PER_YEAR (α := α) : α) Gen.iso19111.model.UnitKind.Angular)
          else
            match t'2 with
            | 1046 =>
              t'1 := ((Gen.iso19111.transform_export.PARTS_PER_MILLION_PER_YEAR (α := α) : α), (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "parts per million per year" (Gen.iso19111.transform_export.PARTS_PER_MILLION_PER_YEAR (α := α) : α) Gen.iso19111.model.UnitKind.Scale)
            | _ =>
              return none
  return some t'1

@[nospecialize] def Gen.iso19111.transform_export.measure_named {α : Type} [Num α] (parameters : (Array (Gen.iso19111.model.Parameter α))) (name : String) : (Option (Gen.iso19111.model.Measure α)) :=
  parameters.findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => if ((Gen.iso19111.buildop.names_match (α := α)) (Gen.iso19111.model.Parameter.name' (α := α) parameter) name) = true then (match Gen.iso19111.model.Parameter.value' (α := α) parameter with | Gen.iso19111.model.ParameterValue.Measure measure => some measure | _ => none) else none)

@[nospecialize] def Gen.iso19111.transform_export.units_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.UnitOfMeasure α)) (right : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  (Gen.iso19111.equiv.close_si (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) left) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) right) (1.0e-10 : α)

@[nospecialize] def Gen.iso19111.transform_export.axis_order {α : Type} [Num α] (axis : (Gen.iso19111.model.Axis α)) : (Option String) :=
  match Gen.iso19111.model.Axis.direction' (α := α) axis with | "west" => some "-1" | "east" => some "1" | "south" => some "-2" | "north" => some "2" | _ => none

@[nospecialize] def Gen.iso19111.transform_export.axis_swap {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : Gen.iso19111.pipeline.PipelineFormatter := Id.run do
  let mut formatter := formatter
  if (Int.ofNat axes.size) < (2 : Int) then
    return formatter
  let (some first, some second) := ((Gen.iso19111.transform_export.axis_order (α := α)) (Rs.idx axes (0 : Int)), (Gen.iso19111.transform_export.axis_order (α := α)) (Rs.idx axes (1 : Int)))
    | return formatter
  if (first ≠ "1") ∨ (second ≠ "2") then
    let t'2 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "axisswap"
    formatter := t'2
    let t'4 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "order" (first ++ "," ++ second)
    formatter := t'4
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.invalid_geographic_geocentric {α : Type} [Num α] : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Format "Invalid nature of source and/or targetCRS for Geographic/Geocentric conversion"

@[nospecialize] def Gen.iso19111.transform_export.geographic_required {α : Type} [Num α] (method : String) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to GeographicCRS")

@[nospecialize] def Gen.iso19111.transform_export.not_geodetic_or_geographic {α : Type} [Num α] (method : String) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to GeodeticCRS / GeographicCRS")

@[nospecialize] def Gen.iso19111.transform_export.set_step_years {α : Type} [Num α] (source : (Option α)) (target : (Option α)) : ((Option α) × (Option α)) :=
  (let round := fun (epoch : (Option α)) => (Option.map (Gen.iso19111.json.rounded_epoch_in_decimal_year (α := α)) epoch).filter (fun (year : α) => decide (year > (0.0 : α))); match (round source, round target) with | (some year, none) | (none, some year) => (some year, some year) | other => other)

structure Gen.iso19111.transform_export.ShiftedSide (α : Type) where
  pole : (Option String)
  axes : (Array (Gen.iso19111.model.Axis α))
deriving Inhabited

end ProjModel

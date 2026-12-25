-- Written by formal/extract from src/iso19111/bound_import.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound_import.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.projstring.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.bound_import.axis_or_default {α : Type} [Num α] (axis : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Axis α))) : (Gen.iso19111.model.Axis α) :=
  axis.toOption.getD ((Gen.iso19111.model.Axis.new (α := α)) "Longitude" "lon" "east" (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))

@[nospecialize] def Gen.iso19111.bound_import.linear_unit {α : Type} [Num α] (row : (String × α × String × Int)) : (Gen.iso19111.model.UnitOfMeasure α) := Id.run do
  let (_, factor, name, code) := row
  let mut unit := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) name factor Gen.iso19111.model.UnitKind.Linear
  if code ≠ (0 : Int) then
    unit := ({ unit with code_space := "EPSG" } : (Gen.iso19111.model.UnitOfMeasure α))
    unit := ({ unit with code := toString code } : (Gen.iso19111.model.UnitOfMeasure α))
  return unit

@[nospecialize] def Gen.iso19111.bound_import.build_unit {α : Type} [Num α] (tokens : (Array (String × String))) (units_key : String) (to_meter_key : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.UnitOfMeasure α)) := do
  let mut unit := Gen.iso19111.model.UnitOfMeasure.metre (α := α)
  let name := (Gen.iso19111.projstring.token (α := α)) tokens units_key
  if ¬ (name.isEmpty = true) then
    let t'1 ← Rs.okOr ((Gen.iso19111.bound_import.LINEAR_UNITS (α := α) : (Array (String × α × String × Int))).find? (fun (row : (String × α × String × Int)) => decide (row.1 = name))) (Gen.iso19111.model.FactoryError.Invalid ("unhandled " ++ units_key ++ "=" ++ name))
    let row := t'1
    unit := (Gen.iso19111.bound_import.linear_unit (α := α)) row
  let text := (Gen.iso19111.projstring.token (α := α)) tokens to_meter_key
  if ¬ (text.isEmpty = true) then
    let t'2 ← Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid ("invalid value for " ++ to_meter_key)) (Rs.parseF text : Except Unit α)
    let factor := t'2
    let t'3 := (Gen.iso19111.bound_import.LINEAR_UNITS (α := α) : (Array (String × α × String × Int))).find? (fun (row : (String × α × String × Int)) => decide ((Num.abs (row.2.1 - factor)) < ((1.0e-10 : α) * factor)))
    match t'3 with
    | some row =>
      unit := (Gen.iso19111.bound_import.linear_unit (α := α)) row
    | none =>
      if (Num.eq factor (0.0 : α)) then
        throw (Gen.iso19111.model.FactoryError.Invalid "invalid unit value")
      else
        match t'3 with
        | none =>
          unit := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "unknown" factor Gen.iso19111.model.UnitKind.Linear
        | _ =>
          throw default
    | _ =>
      match t'3 with
      | none =>
        unit := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "unknown" factor Gen.iso19111.model.UnitKind.Linear
      | _ =>
        throw default
  return unit

@[nospecialize] def Gen.iso19111.bound_import.ignores_nadgrids {α : Type} [Num α] (tokens : (Array (String × String))) : Bool :=
  (let number := fun (key : String) => (Rs.parseF ((Gen.iso19111.projstring.token (α := α)) tokens key) : Except Unit α).toOption; let k := (tokens.find? (fun ((key, _) : (String × String)) => (decide (key = "k")) || (decide (key = "k_0")))).bind (fun ((_, value) : (String × String)) => (Rs.parseF value : Except Unit α).toOption); ((((decide (((Gen.iso19111.projstring.token (α := α)) tokens "proj") = "merc")) && (decide (((Gen.iso19111.projstring.token (α := α)) tokens "nadgrids") = "@null"))) && (match (number "a", number "b") with | (some a, some b) => (if (Num.eq a b) then true else (match (number "a", number "b") with | _ => false)) | _ => (match (number "a", number "b") with | _ => false))) && ((Option.map (fun (lat_ts : α) => decide (Num.eq lat_ts (0.0 : α))) (number "lat_ts")).getD true)) && (decide ((match k, (some (1.0 : α)) with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = true)))

@[nospecialize] def Gen.iso19111.bound_import.has_vertical_unit {α : Type} [Num α] (tokens : (Array (String × String))) : Bool :=
  (!((Gen.iso19111.projstring.token (α := α)) tokens "vunits").isEmpty) || (!((Gen.iso19111.projstring.token (α := α)) tokens "vto_meter").isEmpty)

@[nospecialize] def Gen.iso19111.bound_import.ellipsoidal_height_axis {α : Type} [Num α] (tokens : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Axis α))) := do
  if (¬ (((Gen.iso19111.projstring.token (α := α)) tokens "geoidgrids").isEmpty = true)) ∨ (¬ (((Gen.iso19111.bound_import.has_vertical_unit (α := α)) tokens) = true)) then
    return none
  let t'1 ← (Gen.iso19111.bound_import.build_unit (α := α)) tokens "vunits" "vto_meter"
  let unit := t'1
  return some ((Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" "up" unit)

end ProjModel

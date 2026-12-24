-- Written by formal/extract from src/iso19111/bound_import.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.iso19111.buildop
import ProjModel.Gen.iso19111.projstring

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.bound_import

inductive EllipsoidalCsKind where
  | LatitudeLongitude
  | LongitudeLatitudeHeight
deriving Inhabited, Repr, DecidableEq
def EllipsoidalCsKind.toIdx : EllipsoidalCsKind → Int
  | .LatitudeLongitude => 0
  | .LongitudeLatitudeHeight => 1

def LINEAR_UNITS {α : Type} [Num α] : (Array (String × α × String × Int)) :=
  #[("mm", (0.001 : α), "millimetre", (1025 : Int)), ("cm", (0.01 : α), "centimetre", (1033 : Int)), ("m", (1.0 : α), "metre", (9001 : Int)), ("meter", (1.0 : α), "metre", (9001 : Int)), ("metre", (1.0 : α), "metre", (9001 : Int)), ("ft", (0.3048 : α), "foot", (9002 : Int)),
    ("us-ft", (0.3048006096012192 : α), "US survey foot", (9003 : Int)), ("fath", (1.8288 : α), "fathom", (9014 : Int)), ("kmi", (1852.0 : α), "nautical mile", (9030 : Int)), ("us-ch", (20.11684023368047 : α), "US survey chain", (9033 : Int)), ("us-mi", (1609.347218694437 : α), "US survey mile", (9035 : Int)), ("km", (1000.0 : α), "kilometre", (9036 : Int)),
    ("ind-ft", (0.30479841 : α), "Indian foot (1937)", (9081 : Int)), ("ind-yd", (0.91439523 : α), "Indian yard (1937)", (9085 : Int)), ("mi", (1609.344 : α), "Statute mile", (9093 : Int)), ("yd", (0.9144 : α), "yard", (9096 : Int)), ("ch", (20.1168 : α), "chain", (9097 : Int)), ("link", (0.201168 : α), "link", (9098 : Int)),
    ("dm", (0.1 : α), "decimetre", (0 : Int)), ("in", (0.0254 : α), "inch", (0 : Int)), ("us-in", (0.025400050800101 : α), "US survey inch", (0 : Int)), ("us-yd", (0.914401828803658 : α), "US survey yard", (0 : Int)), ("ind-ch", (20.11669506 : α), "Indian chain", (0 : Int))]

def axis_or_default {α : Type} [Num α] (axis : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Axis α))) : (Gen.iso19111.model.Axis α) :=
  axis.toOption.getD ((Gen.iso19111.model.Axis.new (α := α)) "Longitude" "lon" "east" (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))

def linear_unit {α : Type} [Num α] (row : (String × α × String × Int)) : (Gen.iso19111.model.UnitOfMeasure α) := Id.run do
  let (_, factor, name, code) := row
  let mut unit := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) name factor Gen.iso19111.model.UnitKind.Linear
  if code ≠ (0 : Int) then
    unit := ({ unit with code_space := "EPSG" } : (Gen.iso19111.model.UnitOfMeasure α))
    unit := ({ unit with code := toString code } : (Gen.iso19111.model.UnitOfMeasure α))
  return unit

def build_unit {α : Type} [Num α] (tokens : (Array (String × String))) (units_key : String) (to_meter_key : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.UnitOfMeasure α)) := do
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
    match (Gen.iso19111.bound_import.LINEAR_UNITS (α := α) : (Array (String × α × String × Int))).find? (fun (row : (String × α × String × Int)) => decide ((Num.abs (row.2.1 - factor)) < ((1.0e-10 : α) * factor))) with
    | .some row =>
      unit := (Gen.iso19111.bound_import.linear_unit (α := α)) row
    | .none =>
      if Num.eq factor (0.0 : α) then
        throw (Gen.iso19111.model.FactoryError.Invalid "invalid unit value")
      else
        match (Gen.iso19111.bound_import.LINEAR_UNITS (α := α) : (Array (String × α × String × Int))).find? (fun (row : (String × α × String × Int)) => decide ((Num.abs (row.2.1 - factor)) < ((1.0e-10 : α) * factor))) with
        | .none =>
          unit := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "unknown" factor Gen.iso19111.model.UnitKind.Linear
    | _ =>
      match (Gen.iso19111.bound_import.LINEAR_UNITS (α := α) : (Array (String × α × String × Int))).find? (fun (row : (String × α × String × Int)) => decide ((Num.abs (row.2.1 - factor)) < ((1.0e-10 : α) * factor))) with
      | .none =>
        unit := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "unknown" factor Gen.iso19111.model.UnitKind.Linear
  return unit

def has_vertical_unit {α : Type} [Num α] (tokens : (Array (String × String))) : Bool :=
  (!((Gen.iso19111.projstring.token (α := α)) tokens "vunits").isEmpty) || (!((Gen.iso19111.projstring.token (α := α)) tokens "vto_meter").isEmpty)

def ellipsoidal_height_axis {α : Type} [Num α] (tokens : (Array (String × String))) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Axis α))) := do
  if (¬ (((Gen.iso19111.projstring.token (α := α)) tokens "geoidgrids").isEmpty = true)) ∨ (¬ (((Gen.iso19111.bound_import.has_vertical_unit (α := α)) tokens) = true)) then
    return none
  let t'1 ← (Gen.iso19111.bound_import.build_unit (α := α)) tokens "vunits" "vto_meter"
  let unit := t'1
  return some ((Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" "up" unit)

def ignores_nadgrids {α : Type} [Num α] (tokens : (Array (String × String))) : Bool :=
  (let number := fun (key : String) => (Rs.parseF ((Gen.iso19111.projstring.token (α := α)) tokens key) : Except Unit α).toOption; let k := (tokens.find? (fun ((key, _) : (String × String)) => (decide (key = "k")) || (decide (key = "k_0")))).bind (fun ((_, value) : (String × String)) => (Rs.parseF value : Except Unit α).toOption); ((((decide (((Gen.iso19111.projstring.token (α := α)) tokens "proj") = "merc")) && (decide (((Gen.iso19111.projstring.token (α := α)) tokens "nadgrids") = "@null"))) && (match (number "a", number "b") with | (.some a, .some b) => (decide (Num.eq a b)) | _ => false)) && ((Option.map (fun (lat_ts : α) => decide (Num.eq lat_ts (0.0 : α))) (number "lat_ts")).getD true)) && (decide ((match k, (some (1.0 : α)) with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) = true)))

end Gen.iso19111.bound_import

end ProjModel

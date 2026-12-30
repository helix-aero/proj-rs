-- Written by formal/extract from src/iso19111/json_read.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs_text
import ProjModel.Gen.iso19111.json_read.s00
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.json_read.invalid {α : Type} [Num α] {T' : Type} [Inhabited T'] (message : String) : (Except Gen.iso19111.model.FactoryError T') :=
  .error (Gen.iso19111.model.FactoryError.Invalid message)

@[nospecialize] def Gen.iso19111.json_read.get_value {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (key : String) : (Except Gen.iso19111.model.FactoryError (Gen.crs_text.Value α)) :=
  (Option.map .ok (Gen.crs_text.Object.get (α := α) object key)).getD ((fun (_ : Unit) => ((Gen.iso19111.json_read.invalid (α := α)) ("Missing \"" ++ key ++ "\" key") : (Except Gen.iso19111.model.FactoryError (Gen.crs_text.Value α)))) ())

@[nospecialize] def Gen.iso19111.json_read.get_number {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (key : String) : (Except Gen.iso19111.model.FactoryError α) := do
  let t'1 ← (Gen.iso19111.json_read.get_value (α := α)) object key
  match t'1 with
  | Gen.crs_text.Value.Number number =>
    return number
  | _ =>
    ((Gen.iso19111.json_read.invalid (α := α)) ("The value of \"" ++ key ++ "\" should be a number") : (Except Gen.iso19111.model.FactoryError α))

@[nospecialize] def Gen.iso19111.json_read.code_text {α : Type} [Num α] (value : (Gen.crs_text.Value α)) : (Except Gen.iso19111.model.FactoryError String) :=
  (let t'1 := value; match t'1 with | Gen.crs_text.Value.String text => .ok text | Gen.crs_text.Value.Number number => (if (((Gen.iso19111.json_read.is_integral (α := α)) number) = true) then (.ok (Num.fixed 0 number)) else (match t'1 with | _ => ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of \"code\"" : (Except Gen.iso19111.model.FactoryError String)))) | _ => (match t'1 with | _ => ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of \"code\"" : (Except Gen.iso19111.model.FactoryError String))))

@[nospecialize] def Gen.iso19111.json_read.get_string {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (key : String) : (Except Gen.iso19111.model.FactoryError String) := do
  let t'1 ← (Gen.iso19111.json_read.get_value (α := α)) object key
  match t'1 with
  | Gen.crs_text.Value.String text =>
    return text
  | _ =>
    ((Gen.iso19111.json_read.invalid (α := α)) ("The value of \"" ++ key ++ "\" should be a string") : (Except Gen.iso19111.model.FactoryError String))

@[nospecialize] def Gen.iso19111.json_read.get_unit {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (key : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.UnitOfMeasure α)) := do
  let t'1 ← (Gen.iso19111.json_read.get_value (α := α)) object key
  match t'1 with
  | Gen.crs_text.Value.String name =>
    match name with
    | "metre" =>
      return Gen.iso19111.model.UnitOfMeasure.metre (α := α)
    | "degree" =>
      return Gen.iso19111.model.UnitOfMeasure.degree (α := α)
    | "unity" =>
      return Gen.iso19111.model.UnitOfMeasure.with_identifier (α := α) (Gen.iso19111.model.UnitOfMeasure.unity (α := α)) "EPSG" "9201"
    | other =>
      ((Gen.iso19111.json_read.invalid (α := α)) ("Unknown unit name: " ++ other) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.UnitOfMeasure α)))
  | Gen.crs_text.Value.Object unit =>
    let mut t'6 : Gen.iso19111.model.UnitKind := default
    let t'7 ← (Gen.iso19111.json_read.get_string (α := α)) unit "type"
    match t'7 with
    | "LinearUnit" =>
      t'6 := Gen.iso19111.model.UnitKind.Linear
    | "AngularUnit" =>
      t'6 := Gen.iso19111.model.UnitKind.Angular
    | "ScaleUnit" =>
      t'6 := Gen.iso19111.model.UnitKind.Scale
    | "TimeUnit" =>
      t'6 := Gen.iso19111.model.UnitKind.Time
    | "ParametricUnit" =>
      t'6 := Gen.iso19111.model.UnitKind.Parametric
    | "Unit" =>
      t'6 := Gen.iso19111.model.UnitKind.Unknown
    | _ =>
      return (← ((Gen.iso19111.json_read.invalid (α := α)) "Unsupported value of \"type\"" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.UnitOfMeasure α))))
    let kind := t'6
    let t'8 ← (Gen.iso19111.json_read.get_string (α := α)) unit "name"
    let name := t'8
    let t'9 ← (Gen.iso19111.json_read.get_number (α := α)) unit "conversion_factor"
    let factor := t'9
    let mut built := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) name factor kind
    if (((Gen.iso19111.json_read.contains (α := α)) unit "authority") = true) ∧ (((Gen.iso19111.json_read.contains (α := α)) unit "code") = true) then
      let t'10 ← (Gen.iso19111.json_read.get_string (α := α)) unit "authority"
      built := ({ built with code_space := t'10 } : (Gen.iso19111.model.UnitOfMeasure α))
      let t'11 ← (Gen.iso19111.json_read.get_value (α := α)) unit "code"
      let t'12 ← (Gen.iso19111.json_read.code_text (α := α)) t'11
      built := ({ built with code := t'12 } : (Gen.iso19111.model.UnitOfMeasure α))
    return built
  | _ =>
    ((Gen.iso19111.json_read.invalid (α := α)) ("The value of \"" ++ key ++ "\" should be a string or an object") : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.UnitOfMeasure α)))

@[nospecialize] def Gen.iso19111.json_read.get_measure {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Measure α)) := do
  let t'1 ← (Gen.iso19111.json_read.get_number (α := α)) object "value"
  let t'2 ← (Gen.iso19111.json_read.get_unit (α := α)) object "unit"
  return ({ value := t'1, unit := t'2 } : (Gen.iso19111.model.Measure α))

@[nospecialize] def Gen.iso19111.json_read.Reader.build_meridian {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Meridian α)) := do
  let mut t'1 : (Gen.iso19111.model.Measure α) := default
  let t'2 ← (Gen.iso19111.json_read.get_value (α := α)) object "longitude"
  match t'2 with
  | Gen.crs_text.Value.Number number =>
    t'1 := ({ value := number, unit := Gen.iso19111.model.UnitOfMeasure.degree (α := α) } : (Gen.iso19111.model.Measure α))
  | Gen.crs_text.Value.Object inner =>
    let t'3 ← (Gen.iso19111.json_read.get_measure (α := α)) inner
    t'1 := t'3
  | _ =>
    return (← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of \"longitude\"" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Meridian α))))
  let longitude := t'1
  return ({ longitude := longitude } : (Gen.iso19111.model.Meridian α))

@[nospecialize] def Gen.iso19111.json_read.get_object {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (key : String) : (Except Gen.iso19111.model.FactoryError (Gen.crs_text.Object α)) := do
  let t'1 ← (Gen.iso19111.json_read.get_value (α := α)) object key
  match t'1 with
  | Gen.crs_text.Value.Object inner =>
    return inner
  | _ =>
    ((Gen.iso19111.json_read.invalid (α := α)) ("The value of \"" ++ key ++ "\" should be a object") : (Except Gen.iso19111.model.FactoryError (Gen.crs_text.Object α)))

@[nospecialize] def Gen.iso19111.json_read.Reader.build_vertical_extent {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.VerticalExtent α))) := do
  if ¬ (((Gen.iso19111.json_read.contains (α := α)) object "vertical_extent") = true) then
    return none
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "vertical_extent"
  let extent := t'1
  let t'2 ← (Gen.iso19111.json_read.get_number (α := α)) extent "minimum"
  let minimum := t'2
  let t'3 ← (Gen.iso19111.json_read.get_number (α := α)) extent "maximum"
  let maximum := t'3
  let mut t'4 : (Gen.iso19111.model.UnitOfMeasure α) := default
  if ((Gen.iso19111.json_read.contains (α := α)) extent "unit") = true then
    let t'5 ← (Gen.iso19111.json_read.get_unit (α := α)) extent "unit"
    t'4 := t'5
  else
    t'4 := Gen.iso19111.model.UnitOfMeasure.metre (α := α)
  let unit := t'4
  return some ({ minimum := minimum, maximum := maximum, unit := unit } : (Gen.iso19111.model.VerticalExtent α))

@[nospecialize] def Gen.iso19111.json_read.Reader.build_domain {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.ObjectDomain α))) := do
  let mut t'1 : (Option String) := default
  if ((Gen.iso19111.json_read.contains (α := α)) object "scope") = true then
    let t'2 ← (Gen.iso19111.json_read.get_string (α := α)) object "scope"
    t'1 := some t'2
  else
    t'1 := none
  let scope := t'1
  let mut t'3 : (Option String) := default
  if ((Gen.iso19111.json_read.contains (α := α)) object "area") = true then
    let t'4 ← (Gen.iso19111.json_read.get_string (α := α)) object "area"
    t'3 := some t'4
  else
    t'3 := none
  let area := t'3
  let mut bounds : (Option (α × α × α × α)) := none
  if ((Gen.iso19111.json_read.contains (α := α)) object "bbox") = true then
    let t'5 ← (Gen.iso19111.json_read.get_object (α := α)) object "bbox"
    let bbox := t'5
    let t'6 ← (Gen.iso19111.json_read.get_number (α := α)) bbox "south_latitude"
    let south := t'6
    let t'7 ← (Gen.iso19111.json_read.get_number (α := α)) bbox "west_longitude"
    let west := t'7
    let t'8 ← (Gen.iso19111.json_read.get_number (α := α)) bbox "north_latitude"
    let north := t'8
    let t'9 ← (Gen.iso19111.json_read.get_number (α := α)) bbox "east_longitude"
    let east := t'9
    if ((((¬ ((decide ((-90.0 : α) ≤ south) && decide (south ≤ (90.0 : α))) = true)) ∨ (¬ ((decide ((-90.0 : α) ≤ north) && decide (north ≤ (90.0 : α))) = true))) ∨ (south > north)) ∨ (¬ ((decide ((-180.0 : α) ≤ west) && decide (west ≤ (180.0 : α))) = true))) ∨ (¬ ((decide ((-180.0 : α) ≤ east) && decide (east ≤ (180.0 : α))) = true)) then
      return (← ((Gen.iso19111.json_read.invalid (α := α)) "Invalid bbox node: invalid latitudes or longitudes" : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.ObjectDomain α)))))
    bounds := some (south, west, north, east)
  let t'10 ← (Gen.iso19111.json_read.Reader.build_vertical_extent (α := α)) object
  let vertical := t'10
  let mut t'11 : (Option Gen.iso19111.model.TemporalExtent) := default
  if ((Gen.iso19111.json_read.contains (α := α)) object "temporal_extent") = true then
    let t'12 ← (Gen.iso19111.json_read.get_object (α := α)) object "temporal_extent"
    let extent := t'12
    let t'13 ← (Gen.iso19111.json_read.get_string (α := α)) extent "start"
    let t'14 ← (Gen.iso19111.json_read.get_string (α := α)) extent "end"
    t'11 := some ({ start := t'13, stop := t'14 } : Gen.iso19111.model.TemporalExtent)
  else
    t'11 := none
  let temporal := t'11
  if ((((scope.isNone = true) ∧ (area.isNone = true)) ∧ (bounds.isNone = true)) ∧ (vertical.isNone = true)) ∧ (temporal.isNone = true) then
    return none
  return some ({ scope := scope, area := area, south := Option.map (fun (b : (α × α × α × α)) => b.1) bounds, west := Option.map (fun (b : (α × α × α × α)) => b.2.1) bounds, north := Option.map (fun (b : (α × α × α × α)) => b.2.2.1) bounds, east := Option.map (fun (b : (α × α × α × α)) => b.2.2.2) bounds, vertical := vertical, temporal := temporal } : (Gen.iso19111.model.ObjectDomain α))

@[nospecialize] def Gen.iso19111.json_read.get_array {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (key : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.crs_text.Value α))) := do
  let t'1 ← (Gen.iso19111.json_read.get_value (α := α)) object key
  match t'1 with
  | Gen.crs_text.Value.Array items =>
    return items
  | _ =>
    ((Gen.iso19111.json_read.invalid (α := α)) ("The value of \"" ++ key ++ "\" should be a array") : (Except Gen.iso19111.model.FactoryError (Array (Gen.crs_text.Value α))))

@[nospecialize] def Gen.iso19111.json_read.get_optional_number {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (key : String) : (Except Gen.iso19111.model.FactoryError (Option α)) :=
  if ((Gen.iso19111.json_read.contains (α := α)) object key) = true then (Except.map some ((Gen.iso19111.json_read.get_number (α := α)) object key)) else (.ok none)

@[nospecialize] def Gen.iso19111.json_read.get_integer {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (key : String) : (Except Gen.iso19111.model.FactoryError Int) := do
  let t'1 ← (Gen.iso19111.json_read.get_value (α := α)) object key
  let t'2 := t'1
  match t'2 with
  | Gen.crs_text.Value.Number number =>
    if (((Gen.iso19111.json_read.is_integral (α := α)) number) = true) then
      Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid ("The value of \"" ++ key ++ "\" should be an integer")) (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) (Num.fixed 0 number))
    else
      match t'2 with
      | _ =>
        ((Gen.iso19111.json_read.invalid (α := α)) ("The value of \"" ++ key ++ "\" should be an integer") : (Except Gen.iso19111.model.FactoryError Int))
  | _ =>
    match t'2 with
    | _ =>
      ((Gen.iso19111.json_read.invalid (α := α)) ("The value of \"" ++ key ++ "\" should be an integer") : (Except Gen.iso19111.model.FactoryError Int))

@[nospecialize] def Gen.iso19111.json_read.accuracy_of {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Option α) × (Option String))) := do
  if ¬ (((Gen.iso19111.json_read.contains (α := α)) object "accuracy") = true) then
    return (none, none)
  let t'1 ← (Gen.iso19111.json_read.get_string (α := α)) object "accuracy"
  let text := t'1
  let parsed := (Rs.parseF text : Except Unit α).toOption
  return (parsed, some text)

@[nospecialize] def Gen.iso19111.json_read.get_length {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (key : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Measure α)) := do
  let t'1 ← (Gen.iso19111.json_read.get_value (α := α)) object key
  match t'1 with
  | Gen.crs_text.Value.Number number =>
    return ({ value := number, unit := Gen.iso19111.model.UnitOfMeasure.metre (α := α) } : (Gen.iso19111.model.Measure α))
  | Gen.crs_text.Value.Object inner =>
    (Gen.iso19111.json_read.get_measure (α := α)) inner
  | _ =>
    ((Gen.iso19111.json_read.invalid (α := α)) ("The value of \"" ++ key ++ "\" should be a number or an object") : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Measure α)))

@[nospecialize] def Gen.iso19111.json_read.Reader.anchor {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Option String)) := do
  if ((Gen.iso19111.json_read.contains (α := α)) object "anchor") = true then
    let t'1 ← (Gen.iso19111.json_read.get_string (α := α)) object "anchor"
    return some t'1
  else
    return none

@[nospecialize] def Gen.iso19111.json_read.Reader.anchor_epoch {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Option α)) :=
  (Gen.iso19111.json_read.get_optional_number (α := α)) object "anchor_epoch"

end ProjModel

-- Written by formal/extract from src/iso19111/projstring.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.dms
import ProjModel.Gen.engine.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.projstring.s00
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.projections.conversions.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.projstring.geographic_axis {α : Type} [Num α] (letter : Char) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Axis α)) :=
  match letter with | 'n' => .ok ((Gen.iso19111.model.Axis.new (α := α)) "Latitude" "lat" "north" unit) | 's' => .ok ((Gen.iso19111.model.Axis.new (α := α)) "Latitude" "lat" "south" unit) | 'e' => .ok ((Gen.iso19111.model.Axis.new (α := α)) "Longitude" "lon" "east" unit) | 'w' => .ok ((Gen.iso19111.model.Axis.new (α := α)) "Longitude" "lon" "west" unit) | _ => .error (Gen.iso19111.model.FactoryError.Invalid ("Unhandled axis letter " ++ (String.singleton letter)))

@[nospecialize] def Gen.iso19111.projstring.parse_proj_number {α : Type} [Num α] (text : String) (message : String) : (Except Gen.iso19111.model.FactoryError α) :=
  Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid message) (Rs.parseF text : Except Unit α)

@[nospecialize] def Gen.iso19111.projstring.proj_unit_name {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Option String) :=
  match Gen.iso19111.model.UnitOfMeasure.kind' (α := α) unit with | Gen.iso19111.model.UnitKind.Linear => (Gen.projections.conversions.linear_proj_unit (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit) | Gen.iso19111.model.UnitKind.Angular => (Gen.projections.conversions.angular_proj_unit (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit) | _ => none

@[nospecialize] def Gen.iso19111.projstring.axes_order {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) : (Option String) := do
  if (Int.ofNat axes.size) < (2 : Int) then
    return (← none)
  let first := Gen.iso19111.model.Axis.direction' (α := α) (Rs.idx axes (0 : Int))
  let second := Gen.iso19111.model.Axis.direction' (α := α) (Rs.idx axes (1 : Int))
  if (first = "east") ∧ (second = "north") then
    return (← none)
  if first ≠ second then
    let t'1 ← (Gen.iso19111.projstring.axis_slot (α := α)) first
    let left := t'1
    let t'2 ← (Gen.iso19111.projstring.axis_slot (α := α)) second
    let right := t'2
    return (← some (left ++ "," ++ right))
  let northing_easting := (Rs.startsWith (Rs.lower (Gen.iso19111.model.Axis.name' (α := α) (Rs.idx axes (0 : Int)))) (Rs.pStr "northing")) && (Rs.startsWith (Rs.lower (Gen.iso19111.model.Axis.name' (α := α) (Rs.idx axes (1 : Int)))) (Rs.pStr "easting"))
  if (northing_easting = true) ∧ ((first = "north") ∨ (first = "south")) then
    some "2,1"
  else
    none

@[nospecialize] def Gen.iso19111.projstring.linear_out_name {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : String :=
  (Option.map (fun (x__ : String) => x__) ((Gen.projections.conversions.linear_proj_unit (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit))).getD ((Gen.iso19111.wkt.format_g (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit) (15 : Int))

@[nospecialize] def Gen.iso19111.projstring.axis_order_text {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) : (Option String) := do
  if (Int.ofNat axes.size) < (2 : Int) then
    return (← none)
  let t'1 ← (Gen.iso19111.projstring.axis_slot (α := α)) (Gen.iso19111.model.Axis.direction' (α := α) (Rs.idx axes (0 : Int)))
  let first := t'1
  let t'2 ← (Gen.iso19111.projstring.axis_slot (α := α)) (Gen.iso19111.model.Axis.direction' (α := α) (Rs.idx axes (1 : Int)))
  let second := t'2
  if (first = "1") ∧ (second = "2") then
    none
  else
    some (first ++ "," ++ second)

@[nospecialize] def Gen.iso19111.projstring.epsg_code {α : Type} [Num α] (identifiers : (Array Gen.iso19111.model.Identifier)) : (Option String) :=
  Option.map (Gen.iso19111.model.Identifier.code' (α := α)) (identifiers.find? (fun (identifier : Gen.iso19111.model.Identifier) => decide ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = "EPSG")))

@[nospecialize] def Gen.iso19111.projstring.towgs84_clause {α : Type} [Num α] (values : (Array α)) : String :=
  (let numbers := values.map (fun (value : α) => (Gen.iso19111.wkt.format_g (α := α)) value (15 : Int)); "+towgs84=" ++ (Rs.join numbers ","))

@[nospecialize] def Gen.iso19111.projstring.linear_unit_clause {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : String :=
  match (Gen.projections.conversions.linear_proj_unit (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit) with | some id' => "+units=" ++ id' | none => "+to_meter=" ++ ((Gen.iso19111.wkt.format_g (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit) (15 : Int))

@[nospecialize] def Gen.iso19111.projstring.reversed_axes {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) : (Option String) := Id.run do
  let t'1 := axes
  if ¬ ((2 ≤ t'1.size)) then
    return none
  let first := Rs.idx t'1 0
  let second := Rs.idx t'1 1
  let mut t'2 : String := default
  match (Gen.iso19111.model.Axis.direction' (α := α) first, Gen.iso19111.model.Axis.direction' (α := α) second) with
  | ("west", "north") =>
    t'2 := "wnu"
  | ("west", "south") =>
    t'2 := "wsu"
  | ("east", "south") =>
    t'2 := "esu"
  | ("north", "west") =>
    t'2 := "nwu"
  | ("south", "west") =>
    t'2 := "swu"
  | ("south", "east") =>
    t'2 := "seu"
  | _ =>
    return none
  return some t'2

@[nospecialize] def Gen.iso19111.projstring.proj_based_method {α : Type} [Num α] (tokens : (Array (String × String))) : (String × (Array (Gen.iso19111.model.Parameter α))) := Id.run do
  let proj := (Gen.iso19111.projstring.token (α := α)) tokens "proj"
  let mut method_name := "PROJ " ++ proj
  let mut parameters : (Array (Gen.iso19111.model.Parameter α)) := #[]
  for (key, value) in tokens do
    if ((Gen.iso19111.projstring.PROJ_BASED_SKIP (α := α) : (Array String)).contains key) = true then
      continue
    if (value.isEmpty = true) ∧ (¬ (((Gen.iso19111.projstring.KNOWN_PROJ_FLAGS (α := α) : (Array String)).contains key) = true)) then
      continue
    if value.isEmpty = true then
      method_name := method_name.push ' '
      method_name := method_name ++ key
      continue
    if (((Option.map (fun (ch : Char) => Rs.isAlpha (Rs.cp ch)) (Rs.getO (Rs.chars value) 0)).getD false) = true) ∨ (key = "gores") then
      method_name := method_name.push ' '
      method_name := method_name ++ key
      method_name := method_name.push '='
      method_name := method_name ++ value
      continue
    let .ok number := (Rs.parseF value : Except Unit α)
      | continue
    let measure := if (match key with | "x_0" | "y_0" | "h" | "h_0" => true | _ => false) = true then ((Gen.iso19111.model.ParameterValue.length (α := α)) number) else (if (match key with | "k" | "k_0" | "north_square" | "south_square" | "n" | "m" | "q" | "path" | "lsat" | "W" | "M" => true | _ => false) = true then ((Gen.iso19111.model.ParameterValue.scale (α := α)) number) else ((Gen.iso19111.model.ParameterValue.angle (α := α)) number))
    parameters := parameters.push ((Gen.iso19111.model.Conversion.parameter (α := α)) key "" "" measure)
  return (method_name, parameters)

@[nospecialize] def Gen.iso19111.projstring.unit_from_xy_out {α : Type} [Num α] (xy_out : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.UnitOfMeasure α)) := do
  let named := match xy_out with | "km" => some ("kilometre", (1000.0 : α)) | "m" => some ("metre", (1.0 : α)) | "ft" => some ("foot", (0.3048 : α)) | "us-ft" => some ("US survey foot", (0.304800609601219 : α)) | _ => none
  match named with
  | some (name, factor) =>
    return (Gen.iso19111.model.UnitOfMeasure.new (α := α)) name factor Gen.iso19111.model.UnitKind.Linear
  | _ =>
    pure ()
  let t'3 ← Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid "unhandled values for xy_in and/or xy_out") (Rs.parseF xy_out : Except Unit α)
  let factor := t'3
  return (Gen.iso19111.model.UnitOfMeasure.new (α := α)) xy_out factor Gen.iso19111.model.UnitKind.Linear

@[nospecialize] def Gen.iso19111.projstring.angular_unit {α : Type} [Num α] (steps : (Array Gen.iso19111.projstring.PipeStep)) (i_step : Int) (i_unit : (Option Int)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.UnitOfMeasure α)) := do
  let some i_unit'1 := i_unit
    | return Gen.iso19111.model.UnitOfMeasure.degree (α := α)
  let step := Rs.idx steps i_unit'1
  let mut xy_in := (Gen.iso19111.projstring.step_value (α := α)) step "xy_in"
  let mut xy_out := (Gen.iso19111.projstring.step_value (α := α)) step "xy_out"
  if step.inverted = true then
    let t'3 := xy_in
    xy_in := xy_out
    xy_out := t'3
  if i_unit'1 < i_step then
    let t'4 := xy_in
    xy_in := xy_out
    xy_out := t'4
  if (xy_in ≠ "rad") ∨ (¬ ((match xy_out with | "rad" | "deg" | "grad" => true | _ => false) = true)) then
    throw (Gen.iso19111.model.FactoryError.Invalid "unhandled values for xy_in and/or xy_out")
  return match xy_out with | "rad" => (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "radian" (1.0 : α) Gen.iso19111.model.UnitKind.Angular | "grad" => Gen.iso19111.model.UnitOfMeasure.grad (α := α) | _ => Gen.iso19111.model.UnitOfMeasure.degree (α := α)

@[nospecialize] def Gen.iso19111.projstring.axis_for_slot {α : Type} [Num α] (slot : String) (unit : (Gen.iso19111.model.UnitOfMeasure α)) (kind : Gen.iso19111.projstring.AxisKind) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Axis α)) := do
  let mut t'1 : (String × String × String) := default
  match (slot, kind) with
  | ("1", Gen.iso19111.projstring.AxisKind.Geographic) =>
    t'1 := ("Longitude", "lon", "east")
  | ("-1", Gen.iso19111.projstring.AxisKind.Geographic) =>
    t'1 := ("Longitude", "lon", "west")
  | ("2", Gen.iso19111.projstring.AxisKind.Geographic) =>
    t'1 := ("Latitude", "lat", "north")
  | ("-2", Gen.iso19111.projstring.AxisKind.Geographic) =>
    t'1 := ("Latitude", "lat", "south")
  | ("1", Gen.iso19111.projstring.AxisKind.Projected) =>
    t'1 := ("Easting", "E", "east")
  | ("-1", Gen.iso19111.projstring.AxisKind.Projected) =>
    t'1 := ("Westing", "", "west")
  | ("2", Gen.iso19111.projstring.AxisKind.Projected) =>
    t'1 := ("Northing", "N", "north")
  | ("-2", Gen.iso19111.projstring.AxisKind.Projected) =>
    t'1 := ("Southing", "", "south")
  | _ =>
    throw (Gen.iso19111.model.FactoryError.Invalid ("Unhandled order=" ++ slot))
  let (name, abbreviation, direction) := t'1
  return (Gen.iso19111.model.Axis.new (α := α)) name abbreviation direction unit

@[nospecialize] def Gen.iso19111.projstring.axis_pair {α : Type} [Num α] (order : (Option String)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) (kind : Gen.iso19111.projstring.AxisKind) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Axis α))) := do
  let slots := match order with | none => #["1", "2"] | some order'1 => Rs.split order'1 (Rs.pChar ',')
  if (Int.ofNat slots.size) < (2 : Int) then
    throw (Gen.iso19111.model.FactoryError.Invalid ("Unhandled order=" ++ (order.getD "")))
  Rs.sequence ((Rs.slice slots 0 (2 : Int)).map (fun (slot : String) => (Gen.iso19111.projstring.axis_for_slot (α := α)) slot unit kind))

@[nospecialize] def Gen.iso19111.projstring.swap_order {α : Type} [Num α] (steps : (Array Gen.iso19111.projstring.PipeStep)) (index : (Option Int)) : (Except Gen.iso19111.model.FactoryError (Option String)) := do
  let some index'1 := index
    | return none
  let step := Rs.idx steps index'1
  if step.inverted = true then
    throw (Gen.iso19111.model.FactoryError.Invalid "Unhandled +inv for +proj=axisswap")
  let order := (Gen.iso19111.projstring.step_value (α := α)) step "order"
  if (Int.ofNat (Rs.split order (Rs.pChar ',')).size) < (2 : Int) then
    throw (Gen.iso19111.model.FactoryError.Invalid ("Unhandled order=" ++ order))
  return some order

@[nospecialize] def Gen.iso19111.projstring.frame_reason {α : Type} [Num α] (error : Gen.engine.CreateError) (tokens : (Array (String × String))) : (Option String) :=
  (let lat_0 := Option.map (fun (text : String) => (Gen.dms.dmstor (α := α)) (Rs.bytes text)) ((Gen.iso19111.projstring.param_token (α := α)) tokens "lat_0"); let k_0 := Option.map (fun (text : String) => (Rs.parseF (Rs.trim text) : Except Unit α).toOption.getD (0.0 : α)) (((Gen.iso19111.projstring.param_token (α := α)) tokens "k_0").or ((Gen.iso19111.projstring.param_token (α := α)) tokens "k")); (let t'1 := error; match t'1 with | Gen.engine.CreateError.IllegalValue "lat_0" => (if (((Option.map (fun (phi : α) => !(decide ((Num.abs phi) ≤ (Rs.fracPi2 : α)))) lat_0).getD false) = true) then (some "Invalid value for lat_0: |lat_0| should be <= 90°") else (match t'1 with | Gen.engine.CreateError.IllegalValue "k_0" => (if (((Option.map (fun (k : α) => !(decide (k > (0.0 : α)))) k_0).getD false) = true) then (some "Invalid value for k/k_0: it should be > 0") else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none))) | _ => (match t'1 with | Gen.engine.CreateError.IllegalValue "k_0" => (if (((Option.map (fun (k : α) => !(decide (k > (0.0 : α)))) k_0).getD false) = true) then (some "Invalid value for k/k_0: it should be > 0") else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none))))

end ProjModel

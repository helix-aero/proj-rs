-- Written by formal/extract from src/iso19111/json.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.wkt.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.json.invalid {α : Type} [Num α] (text : String) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Invalid text

@[nospecialize] def Gen.iso19111.json.wms_invalid {α : Type} [Num α] : Gen.iso19111.model.FactoryError :=
  (Gen.iso19111.json.invalid (α := α)) "invalid WMS AUTO CRS definition"

@[nospecialize] def Gen.iso19111.json.auto_arguments {α : Type} [Num α] (method : Int) (parts : (Array String)) : (Except Gen.iso19111.model.FactoryError (Int × α × α)) := do
  let number := (fun (index : Int) => (do
          let t'1 ← Rs.okOr (Rs.getO parts index) ((fun (_ : Unit) => Gen.iso19111.json.wms_invalid (α := α)) ())
          Except.mapError (fun (_ : Unit) => Gen.iso19111.json.wms_invalid (α := α)) (Rs.parseF t'1 : Except Unit α)))
  let integer := (fun (index : Int) => (do
          let t'2 ← Rs.okOr (Rs.getO parts index) ((fun (_ : Unit) => Gen.iso19111.json.wms_invalid (α := α)) ())
          Except.mapError (fun (_ : Unit) => Gen.iso19111.json.wms_invalid (α := α)) (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) t'2)))
  if (Int.ofNat parts.size) = (4 : Int) then
    let t'3 ← integer (1 : Int)
    let t'4 ← number (2 : Int)
    let t'5 ← number (3 : Int)
    return (t'3, t'4, t'5)
  else
    if ((Int.ofNat parts.size) = (3 : Int)) ∧ (method = (42005 : Int)) then
      let t'6 ← integer (1 : Int)
      let t'7 ← number (2 : Int)
      return (t'6, t'7, (0.0 : α))
    else
      if (Int.ofNat parts.size) = (3 : Int) then
        let t'8 ← number (1 : Int)
        let t'9 ← number (2 : Int)
        return ((9001 : Int), t'8, t'9)
      else
        if ((Int.ofNat parts.size) = (2 : Int)) ∧ (method = (42005 : Int)) then
          let t'10 ← number (1 : Int)
          return ((9001 : Int), t'10, (0.0 : α))
        else
          throw (Gen.iso19111.json.wms_invalid (α := α))

@[nospecialize] def Gen.iso19111.json.auto_unit {α : Type} [Num α] (code : Int) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.UnitOfMeasure α)) :=
  match code with | 9001 => .ok (Gen.iso19111.model.UnitOfMeasure.metre (α := α)) | 9002 => .ok (Gen.iso19111.model.UnitOfMeasure.foot (α := α)) | 9003 => .ok ({ name := "US survey foot", factor := (1200.0 : α) / (3937.0 : α), kind := Gen.iso19111.model.UnitKind.Linear, code_space := "EPSG", code := "9003" } : (Gen.iso19111.model.UnitOfMeasure α)) | _ => .error (Gen.iso19111.json.wms_invalid (α := α))

@[nospecialize] def Gen.iso19111.json.ident {α : Type} [Num α] (identifiers : (Array Gen.iso19111.model.Identifier)) : Gen.iso19111.json.Ident :=
  if identifiers.isEmpty = true then Gen.iso19111.json.Ident.Lacks else Gen.iso19111.json.Ident.Has

@[nospecialize] def Gen.iso19111.json.format_json_number {α : Type} [Num α] (value : α) : String :=
  if ((Num.isFinite value) = true) ∧ (Num.eq (value - Num.trunc value) (0.0 : α)) then (Num.fixed 0 value) else ((Gen.iso19111.wkt.format_g (α := α)) value (15 : Int))

@[nospecialize] def Gen.iso19111.json.Writer.number {α : Type} [Num α] (self : Gen.iso19111.json.Writer) (value : α) : Gen.iso19111.json.Writer := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.json.Writer.before_value (α := α) self
  self := t'2
  self := ({ self with out := self.out ++ ((Gen.iso19111.json.format_json_number (α := α)) value) } : Gen.iso19111.json.Writer)
  return self

@[nospecialize] def Gen.iso19111.json.write_unit_object {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (unit : (Gen.iso19111.model.UnitOfMeasure α)) (place : Gen.iso19111.json.Place) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.string (α := α) writer (match unit.kind with | Gen.iso19111.model.UnitKind.Linear => "LinearUnit" | Gen.iso19111.model.UnitKind.Angular => "AngularUnit" | Gen.iso19111.model.UnitKind.Scale => "ScaleUnit" | Gen.iso19111.model.UnitKind.Time => "TimeUnit" | Gen.iso19111.model.UnitKind.Parametric => "ParametricUnit" | Gen.iso19111.model.UnitKind.None | Gen.iso19111.model.UnitKind.Unknown => "Unit")
  writer := t'6
  let t'8 := Gen.iso19111.json.Writer.key (α := α) writer "name"
  writer := t'8
  let t'10 := Gen.iso19111.json.Writer.string (α := α) writer (Gen.iso19111.model.UnitOfMeasure.name' (α := α) unit)
  writer := t'10
  let t'12 := Gen.iso19111.json.Writer.key (α := α) writer "conversion_factor"
  writer := t'12
  let t'14 := Gen.iso19111.json.Writer.number (α := α) writer (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit)
  writer := t'14
  if ((place.id_out = true) ∧ (¬ (unit.code_space.isEmpty = true))) ∧ (¬ (unit.code.isEmpty = true)) then
    let t'16 := Gen.iso19111.json.write_id_code (α := α) writer unit.code_space unit.code
    writer := t'16
  let t'18 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'18
  return writer

@[nospecialize] def Gen.iso19111.json.write_parameter {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (parameter : (Gen.iso19111.model.Parameter α)) (parent : Gen.iso19111.json.Chain) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.key (α := α) writer "name"
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.string (α := α) writer (Gen.iso19111.model.Parameter.name' (α := α) parameter)
  writer := t'6
  let has_id := (Gen.iso19111.json.code_ident (α := α)) (Gen.iso19111.model.Parameter.code_space' (α := α) parameter)
  match Gen.iso19111.model.Parameter.value' (α := α) parameter with
  | Gen.iso19111.model.ParameterValue.Measure measure =>
    let t'9 := Gen.iso19111.json.Writer.key (α := α) writer "value"
    writer := t'9
    let t'11 := Gen.iso19111.json.Writer.number (α := α) writer (Gen.iso19111.model.Measure.value' (α := α) measure)
    writer := t'11
    let t'13 := Gen.iso19111.json.Writer.key (α := α) writer "unit"
    writer := t'13
    let unit := Gen.iso19111.model.Measure.unit' (α := α) measure
    if (match Gen.iso19111.model.UnitOfMeasure.name' (α := α) unit with | "metre" | "degree" | "unity" => true | _ => false) = true then
      let t'15 := Gen.iso19111.json.Writer.string (α := α) writer (Gen.iso19111.model.UnitOfMeasure.name' (α := α) unit)
      writer := t'15
    else
      let chain := if has_id = Gen.iso19111.json.Ident.Has then Gen.iso19111.json.Chain.Has else parent
      let unit_place := (Gen.iso19111.json.Place.inside (α := α)) chain ((Gen.iso19111.json.code_ident (α := α)) (Gen.iso19111.model.UnitOfMeasure.code_space' (α := α) unit)) Gen.iso19111.json.Allow.Plain
      let t'17 := Gen.iso19111.json.write_unit_object (α := α) writer unit unit_place
      writer := t'17
  | Gen.iso19111.model.ParameterValue.Filename text =>
    let t'20 := Gen.iso19111.json.Writer.key (α := α) writer "value"
    writer := t'20
    let t'22 := Gen.iso19111.json.Writer.string (α := α) writer text
    writer := t'22
  | Gen.iso19111.model.ParameterValue.Integer value =>
    let t'25 := Gen.iso19111.json.Writer.key (α := α) writer "value"
    writer := t'25
    let t'27 := Gen.iso19111.json.Writer.raw_token (α := α) writer (toString value)
    writer := t'27
  | Gen.iso19111.model.ParameterValue.String _ | Gen.iso19111.model.ParameterValue.Boolean _ =>
    pure ()
  if (has_id = Gen.iso19111.json.Ident.Has) ∧ (¬ ((Gen.iso19111.model.Parameter.code' (α := α) parameter).isEmpty = true)) then
    let t'30 := Gen.iso19111.json.write_id_code (α := α) writer (Gen.iso19111.model.Parameter.code_space' (α := α) parameter) (Gen.iso19111.model.Parameter.code' (α := α) parameter)
    writer := t'30
  let t'32 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'32
  return writer

@[nospecialize] def Gen.iso19111.json.write_vertical_extent {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (vertical : (Gen.iso19111.model.VerticalExtent α)) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "vertical_extent"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.key (α := α) writer "minimum"
  writer := t'6
  let t'8 := Gen.iso19111.json.Writer.number (α := α) writer vertical.minimum
  writer := t'8
  let t'10 := Gen.iso19111.json.Writer.key (α := α) writer "maximum"
  writer := t'10
  let t'12 := Gen.iso19111.json.Writer.number (α := α) writer vertical.maximum
  writer := t'12
  if (Gen.iso19111.model.UnitOfMeasure.name' (α := α) vertical.unit) ≠ "metre" then
    let t'14 := Gen.iso19111.json.Writer.key (α := α) writer "unit"
    writer := t'14
    let t'16 := Gen.iso19111.json.write_unit_object (α := α) writer vertical.unit ((Gen.iso19111.json.Place.inside (α := α)) Gen.iso19111.json.Chain.Clear Gen.iso19111.json.Ident.Lacks Gen.iso19111.json.Allow.Plain)
    writer := t'16
  let t'18 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'18
  return writer

@[nospecialize] def Gen.iso19111.json.write_domain_members {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (domain : (Gen.iso19111.model.ObjectDomain α)) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  match Gen.iso19111.model.ObjectDomain.scope' (α := α) domain with
  | some scope =>
    let t'3 := Gen.iso19111.json.Writer.key (α := α) writer "scope"
    writer := t'3
    let t'5 := Gen.iso19111.json.Writer.string (α := α) writer scope
    writer := t'5
  | _ =>
    pure ()
  match Gen.iso19111.model.ObjectDomain.area' (α := α) domain with
  | some area =>
    let t'9 := Gen.iso19111.json.Writer.key (α := α) writer "area"
    writer := t'9
    let t'11 := Gen.iso19111.json.Writer.string (α := α) writer area
    writer := t'11
  | _ =>
    pure ()
  match (Gen.iso19111.model.ObjectDomain.south_bound_latitude (α := α) domain, Gen.iso19111.model.ObjectDomain.west_bound_longitude (α := α) domain, Gen.iso19111.model.ObjectDomain.north_bound_latitude (α := α) domain, Gen.iso19111.model.ObjectDomain.east_bound_longitude (α := α) domain) with
  | (some south, some west, some north, some east) =>
    let t'14 := Gen.iso19111.json.Writer.key (α := α) writer "bbox"
    writer := t'14
    let t'16 := Gen.iso19111.json.Writer.start_object (α := α) writer
    writer := t'16
    let t'18 := Gen.iso19111.json.Writer.key (α := α) writer "south_latitude"
    writer := t'18
    let t'20 := Gen.iso19111.json.Writer.number (α := α) writer south
    writer := t'20
    let t'22 := Gen.iso19111.json.Writer.key (α := α) writer "west_longitude"
    writer := t'22
    let t'24 := Gen.iso19111.json.Writer.number (α := α) writer west
    writer := t'24
    let t'26 := Gen.iso19111.json.Writer.key (α := α) writer "north_latitude"
    writer := t'26
    let t'28 := Gen.iso19111.json.Writer.number (α := α) writer north
    writer := t'28
    let t'30 := Gen.iso19111.json.Writer.key (α := α) writer "east_longitude"
    writer := t'30
    let t'32 := Gen.iso19111.json.Writer.number (α := α) writer east
    writer := t'32
    let t'34 := Gen.iso19111.json.Writer.end_object (α := α) writer
    writer := t'34
  | _ =>
    pure ()
  match domain.vertical with
  | some vertical =>
    let t'37 := Gen.iso19111.json.write_vertical_extent (α := α) writer vertical
    writer := t'37
  | _ =>
    pure ()
  match domain.temporal with
  | some temporal =>
    let t'41 := Gen.iso19111.json.write_temporal_extent (α := α) writer (some temporal.start) (some temporal.stop)
    writer := t'41
  | _ =>
    pure ()
  return writer

@[nospecialize] def Gen.iso19111.json.write_usage {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (domains : (Array (Gen.iso19111.model.ObjectDomain α))) (vertical : (Option (Gen.iso19111.model.VerticalExtent α))) (place : Gen.iso19111.json.Place) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  if ¬ (place.top = true) then
    return writer
  let t'1 := domains
  let part__2 := t'1
  if ((part__2.size = 0)) then
    match vertical with
    | some vertical'3 =>
      let t'6 := Gen.iso19111.json.write_vertical_extent (α := α) writer vertical'3
      writer := t'6
    | _ =>
      pure ()
  else
    let part__8 := t'1
    if ((part__8.size = 1)) then
      let domain := Rs.idx part__8 0
      let t'10 := Gen.iso19111.json.write_domain_members (α := α) writer domain
      writer := t'10
      match (vertical, domain.vertical) with
      | (some vertical'11, none) =>
        let t'13 := Gen.iso19111.json.write_vertical_extent (α := α) writer vertical'11
        writer := t'13
      | _ =>
        pure ()
    else
      match t'1 with
      | many =>
        let t'16 := Gen.iso19111.json.Writer.key (α := α) writer "usages"
        writer := t'16
        let t'18 := Gen.iso19111.json.Writer.start_array (α := α) writer
        writer := t'18
        for domain in many do
          let t'20 := Gen.iso19111.json.Writer.start_object (α := α) writer
          writer := t'20
          let t'22 := Gen.iso19111.json.write_domain_members (α := α) writer domain
          writer := t'22
          let t'24 := Gen.iso19111.json.Writer.end_object (α := α) writer
          writer := t'24
        let t'26 := Gen.iso19111.json.Writer.end_array (α := α) writer
        writer := t'26
  return writer

structure Gen.iso19111.json.SystemParts (α : Type) where
  subtype : String
  axes : (Array (Gen.iso19111.model.Axis α))
  identifiers : (Array Gen.iso19111.model.Identifier)
deriving Inhabited

@[nospecialize] def Gen.iso19111.json.write_angle {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (angle : (Gen.iso19111.model.Measure α)) (place : Gen.iso19111.json.Place) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  if (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) angle)) = "degree" then
    let t'2 := Gen.iso19111.json.Writer.number (α := α) writer (Gen.iso19111.model.Measure.value' (α := α) angle)
    writer := t'2
  else
    let t'4 := Gen.iso19111.json.Writer.start_object (α := α) writer
    writer := t'4
    let t'6 := Gen.iso19111.json.Writer.key (α := α) writer "value"
    writer := t'6
    let t'8 := Gen.iso19111.json.Writer.number (α := α) writer (Gen.iso19111.model.Measure.value' (α := α) angle)
    writer := t'8
    let t'10 := Gen.iso19111.json.Writer.key (α := α) writer "unit"
    writer := t'10
    let t'12 := Gen.iso19111.json.write_unit_object (α := α) writer (Gen.iso19111.model.Measure.unit' (α := α) angle) ((Gen.iso19111.json.Place.inside (α := α)) place.chain Gen.iso19111.json.Ident.Lacks Gen.iso19111.json.Allow.Plain)
    writer := t'12
    let t'14 := Gen.iso19111.json.Writer.end_object (α := α) writer
    writer := t'14
  return writer

@[nospecialize] def Gen.iso19111.json.write_axis_members {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (axis : (Gen.iso19111.model.Axis α)) (parent : Gen.iso19111.json.Chain) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "name"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.string (α := α) writer (Gen.iso19111.model.Axis.name' (α := α) axis)
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.key (α := α) writer "abbreviation"
  writer := t'6
  let t'8 := Gen.iso19111.json.Writer.string (α := α) writer (Gen.iso19111.model.Axis.abbreviation' (α := α) axis)
  writer := t'8
  let t'10 := Gen.iso19111.json.Writer.key (α := α) writer "direction"
  writer := t'10
  let t'12 := Gen.iso19111.json.Writer.string (α := α) writer (Gen.iso19111.model.Axis.direction' (α := α) axis)
  writer := t'12
  match axis.meridian with
  | some meridian =>
    let t'15 := Gen.iso19111.json.Writer.key (α := α) writer "meridian"
    writer := t'15
    let t'17 := Gen.iso19111.json.Writer.start_object (α := α) writer
    writer := t'17
    let t'19 := Gen.iso19111.json.Writer.key (α := α) writer "longitude"
    writer := t'19
    let t'21 := Gen.iso19111.json.write_angle (α := α) writer (Gen.iso19111.model.Meridian.longitude' (α := α) meridian) ((Gen.iso19111.json.Place.inside (α := α)) parent Gen.iso19111.json.Ident.Lacks Gen.iso19111.json.Allow.Plain)
    writer := t'21
    let t'23 := Gen.iso19111.json.Writer.end_object (α := α) writer
    writer := t'23
  | _ =>
    pure ()
  let unit := axis.unit
  if (match Gen.iso19111.model.UnitOfMeasure.name' (α := α) unit with | "metre" | "degree" => true | _ => false) = true then
    let t'26 := Gen.iso19111.json.Writer.key (α := α) writer "unit"
    writer := t'26
    let t'28 := Gen.iso19111.json.Writer.string (α := α) writer (Gen.iso19111.model.UnitOfMeasure.name' (α := α) unit)
    writer := t'28
  else
    if unit.kind ≠ Gen.iso19111.model.UnitKind.None then
      let t'30 := Gen.iso19111.json.Writer.key (α := α) writer "unit"
      writer := t'30
      let unit_place := (Gen.iso19111.json.Place.inside (α := α)) parent Gen.iso19111.json.Ident.Lacks Gen.iso19111.json.Allow.Plain
      let t'32 := Gen.iso19111.json.write_unit_object (α := α) writer unit unit_place
      writer := t'32
  match axis.minimum with
  | some minimum =>
    let t'35 := Gen.iso19111.json.Writer.key (α := α) writer "minimum_value"
    writer := t'35
    let t'37 := Gen.iso19111.json.Writer.number (α := α) writer minimum
    writer := t'37
  | _ =>
    pure ()
  match axis.maximum with
  | some maximum =>
    let t'41 := Gen.iso19111.json.Writer.key (α := α) writer "maximum_value"
    writer := t'41
    let t'43 := Gen.iso19111.json.Writer.number (α := α) writer maximum
    writer := t'43
  | _ =>
    pure ()
  match (axis.minimum, axis.maximum, axis.range_meaning) with
  | (some _, some _, some range) =>
    let t'46 := Gen.iso19111.json.Writer.key (α := α) writer "range_meaning"
    writer := t'46
    let t'48 := Gen.iso19111.json.Writer.string (α := α) writer range
    writer := t'48
  | _ =>
    pure ()
  return writer

@[nospecialize] def Gen.iso19111.json.write_axis {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (axis : (Gen.iso19111.model.Axis α)) (parent : Gen.iso19111.json.Chain) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 := Gen.iso19111.json.write_axis_members (α := α) writer axis parent
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'6
  return writer

@[nospecialize] def Gen.iso19111.json.write_anchor {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (anchor : (Option String)) (anchor_epoch : (Option α)) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  match anchor with
  | some anchor'1 =>
    let t'4 := Gen.iso19111.json.Writer.key (α := α) writer "anchor"
    writer := t'4
    let t'6 := Gen.iso19111.json.Writer.string (α := α) writer anchor'1
    writer := t'6
  | _ =>
    pure ()
  match anchor_epoch with
  | some epoch =>
    let t'10 := Gen.iso19111.json.Writer.key (α := α) writer "anchor_epoch"
    writer := t'10
    let t'12 := Gen.iso19111.json.Writer.number (α := α) writer ((Gen.iso19111.json.rounded_epoch_in_decimal_year (α := α)) epoch)
    writer := t'12
  | _ =>
    pure ()
  return writer

@[nospecialize] def Gen.iso19111.json.write_length {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (key : String) (length : (Gen.iso19111.model.Measure α)) (place : Gen.iso19111.json.Place) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer key
  writer := t'2
  let unit := Gen.iso19111.model.Measure.unit' (α := α) length
  if (Gen.iso19111.model.UnitOfMeasure.name' (α := α) unit) = "metre" then
    let t'4 := Gen.iso19111.json.Writer.number (α := α) writer (Gen.iso19111.model.Measure.value' (α := α) length)
    writer := t'4
  else
    let t'6 := Gen.iso19111.json.Writer.start_object (α := α) writer
    writer := t'6
    let t'8 := Gen.iso19111.json.Writer.key (α := α) writer "value"
    writer := t'8
    let t'10 := Gen.iso19111.json.Writer.number (α := α) writer (Gen.iso19111.model.Measure.value' (α := α) length)
    writer := t'10
    let t'12 := Gen.iso19111.json.Writer.key (α := α) writer "unit"
    writer := t'12
    let unit_place := (Gen.iso19111.json.Place.inside (α := α)) place.chain Gen.iso19111.json.Ident.Lacks Gen.iso19111.json.Allow.Plain
    let t'14 := Gen.iso19111.json.write_unit_object (α := α) writer unit unit_place
    writer := t'14
    let t'16 := Gen.iso19111.json.Writer.end_object (α := α) writer
    writer := t'16
  return writer

structure Gen.iso19111.json.PlainDatum where
  type_name : (Option String)
  name : String
  calendar : (Option String)
  origin : (Option String)
  anchor : (Option String)
  identifiers : (Array Gen.iso19111.model.Identifier)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.json.JsonFormat.with_indent_width {α : Type} [Num α] (self : Gen.iso19111.json.JsonFormat) (width : Int) : Gen.iso19111.json.JsonFormat := Id.run do
  let mut self := self
  self := ({ self with indent_width := Rs.imin width (Gen.iso19111.wkt.MAX_INDENTATION (α := α) : Int) } : Gen.iso19111.json.JsonFormat)
  return self

@[nospecialize] def Gen.iso19111.json.export_wrapped {α : Type} [Num α] (format : Gen.iso19111.json.JsonFormat) (write : (Gen.iso19111.json.Writer → (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer))) : (Except Gen.iso19111.model.FactoryError String) := do
  let mut writer := (Gen.iso19111.json.Writer.new (α := α)) format
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  if ¬ (format.schema.isEmpty = true) then
    let t'4 := Gen.iso19111.json.Writer.key (α := α) writer "$schema"
    writer := t'4
    let t'6 := Gen.iso19111.json.Writer.string (α := α) writer format.schema
    writer := t'6
  let t'7 ← write writer
  writer := t'7
  let t'9 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'9
  return Gen.iso19111.json.Writer.finish (α := α) writer

end ProjModel

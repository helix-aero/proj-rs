-- Written by formal/extract from src/iso19111/json_read.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs_text
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json_read.s00
import ProjModel.Gen.iso19111.json_read.s01
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.wkt.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.json_read.Reader (α : Type) where
  db : (Option (Gen.iso19111.factory.DatabaseContext α))
  deformation_model : (Option String)
deriving Inhabited

@[nospecialize] def Gen.iso19111.json_read.Reader.build_id {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (parent : (Gen.crs_text.Object α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.model.Identifier) := do
  let t'1 ← (Gen.iso19111.json_read.get_string (α := α)) object "authority"
  let mut code_space := t'1
  let mut version : String := ""
  match Gen.crs_text.Object.get (α := α) object "version" with
  | some value =>
    let mut t'2 : String := default
    let t'3 := value
    match t'3 with
    | Gen.crs_text.Value.String text =>
      t'2 := text
    | Gen.crs_text.Value.Number number =>
      if (((Gen.iso19111.json_read.is_integral (α := α)) number) = true) then
        t'2 := Num.fixed 0 number
      else
        match t'3 with
        | Gen.crs_text.Value.Number number =>
          t'2 := (Gen.iso19111.wkt.format_g (α := α)) number (15 : Int)
        | _ =>
          return (← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of \"version\"" : (Except Gen.iso19111.model.FactoryError Gen.iso19111.model.Identifier)))
    | _ =>
      match t'3 with
      | Gen.crs_text.Value.Number number =>
        t'2 := (Gen.iso19111.wkt.format_g (α := α)) number (15 : Int)
      | _ =>
        return (← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of \"version\"" : (Except Gen.iso19111.model.FactoryError Gen.iso19111.model.Identifier)))
    version := t'2
  | _ =>
    pure ()
  match (self.db, version.isEmpty) with
  | (some db, false) =>
    match Gen.iso19111.factory.DatabaseContext.versioned_authority (α := α) db code_space version with
    | some versioned =>
      code_space := versioned
      version := ""
    | _ =>
      pure ()
  | _ =>
    pure ()
  let t'10 ← (Option.map .ok (Gen.crs_text.Object.get (α := α) object "code")).getD ((fun (_ : Unit) => ((Gen.iso19111.json_read.invalid (α := α)) "Missing \"code\" key" : (Except Gen.iso19111.model.FactoryError (Gen.crs_text.Value α)))) ())
  let t'11 ← (Gen.iso19111.json_read.code_text (α := α)) t'10
  let mut code := t'11
  if ((match Gen.crs_text.Object.get (α := α) parent "type" with | some (Gen.crs_text.Value.String kind) => (if (kind = "Conversion") then true else (match Gen.crs_text.Object.get (α := α) parent "type" with | _ => false)) | _ => (match Gen.crs_text.Object.get (α := α) parent "type" with | _ => false)) = true) ∧ (code_space = "EPSG") then
    match Gen.crs_text.Object.get (α := α) parent "name" with
    | some (Gen.crs_text.Value.String name) =>
      if ((Rs.startsWith (Rs.lower name) (Rs.pStr "utm zone ")) = true) ∧ ((Rs.contains name (Rs.pChar 'S')) = true) then
        let digits := String.ofList (Rs.takeWhileA (fun (x__ : Char) => Rs.isDigit (Rs.cp x__)) (Rs.chars (Rs.sliceStr name (Rs.slen "UTM zone ") (Rs.slen name)))).toList
        let t'12 := Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) digits
        match t'12 with
        | .ok part__14 =>
          if ((1 : Int) ≤ part__14 ∧ part__14 ≤ (60 : Int)) then
            let zone := part__14
            code := toString ((16100 : Int) + zone)
          else
            match t'12 with
            | _ =>
              pure ()
        | _ =>
          match t'12 with
          | _ =>
            pure ()
    | _ =>
      pure ()
  let mut identifier := (Gen.iso19111.model.Identifier.new (α := α)) code_space code
  if ¬ (version.isEmpty = true) then
    identifier := ({ identifier with version := some version } : Gen.iso19111.model.Identifier)
  if ((Gen.iso19111.json_read.contains (α := α)) object "authority_citation") = true then
    let t'18 ← (Gen.iso19111.json_read.get_string (α := α)) object "authority_citation"
    let citation := t'18
    if citation ≠ identifier.code_space then
      identifier := ({ identifier with authority_citation := some citation } : Gen.iso19111.model.Identifier)
  if ((Gen.iso19111.json_read.contains (α := α)) object "uri") = true then
    let t'19 ← (Gen.iso19111.json_read.get_string (α := α)) object "uri"
    identifier := ({ identifier with uri := some t'19 } : Gen.iso19111.model.Identifier)
  return identifier

@[nospecialize] def Gen.iso19111.json_read.Reader.properties {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) (name_required : Bool) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identified α)) := do
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) ""
  if (((Gen.iso19111.json_read.contains (α := α)) object "name") = true) ∨ (name_required = true) then
    let t'1 ← (Gen.iso19111.json_read.get_string (α := α)) object "name"
    identified := ({ identified with name := t'1 } : (Gen.iso19111.model.Identified α))
  if ((Gen.iso19111.json_read.contains (α := α)) object "ids") = true then
    let t'2 ← (Gen.iso19111.json_read.get_array (α := α)) object "ids"
    for id' in t'2 do
      let Gen.crs_text.Value.Object id''3 := id'
        | return (← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of \"ids\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identified α))))
      let t'5 ← Gen.iso19111.json_read.Reader.build_id (α := α) self object id''3
      identified := ({ identified with identifiers := identified.identifiers.push t'5 } : (Gen.iso19111.model.Identified α))
  else
    if ((Gen.iso19111.json_read.contains (α := α)) object "id") = true then
      let t'6 ← (Gen.iso19111.json_read.get_object (α := α)) object "id"
      let id' := t'6
      let t'7 ← Gen.iso19111.json_read.Reader.build_id (α := α) self object id'
      identified := ({ identified with identifiers := identified.identifiers.push t'7 } : (Gen.iso19111.model.Identified α))
  if ((Gen.iso19111.json_read.contains (α := α)) object "remarks") = true then
    let t'8 ← (Gen.iso19111.json_read.get_string (α := α)) object "remarks"
    identified := ({ identified with remarks := t'8 } : (Gen.iso19111.model.Identified α))
  if ((Gen.iso19111.json_read.contains (α := α)) object "usages") = true then
    let t'9 ← (Gen.iso19111.json_read.get_value (α := α)) object "usages"
    let Gen.crs_text.Value.Array usages := t'9
      | return (← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of \"usages\"" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identified α))))
    for usage in usages do
      let Gen.crs_text.Value.Object usage'10 := usage
        | return (← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of \"usages\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identified α))))
      let t'12 ← (Gen.iso19111.json_read.Reader.build_domain (α := α)) usage'10
      match t'12 with
      | some domain =>
        identified := ({ identified with domains := identified.domains.push domain } : (Gen.iso19111.model.Identified α))
      | none =>
        return (← ((Gen.iso19111.json_read.invalid (α := α)) "missing children in \"usages\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identified α))))
  else
    let t'13 ← (Gen.iso19111.json_read.Reader.build_domain (α := α)) object
    match t'13 with
    | some domain =>
      identified := ({ identified with domains := identified.domains.push domain } : (Gen.iso19111.model.Identified α))
    | _ =>
      pure ()
  let t'14 ← (Gen.iso19111.json_read.Reader.build_vertical_extent (α := α)) object
  identified := ({ identified with vertical_extent := t'14 } : (Gen.iso19111.model.Identified α))
  return identified

@[nospecialize] def Gen.iso19111.json_read.Reader.build_axis {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Axis α)) := do
  let t'1 ← (Gen.iso19111.json_read.get_string (α := α)) object "direction"
  let direction := t'1
  let t'2 ← (Gen.iso19111.json_read.get_string (α := α)) object "abbreviation"
  let abbreviation := t'2
  let mut t'3 : (Gen.iso19111.model.UnitOfMeasure α) := default
  if ((Gen.iso19111.json_read.contains (α := α)) object "unit") = true then
    let t'4 ← (Gen.iso19111.json_read.get_unit (α := α)) object "unit"
    t'3 := t'4
  else
    t'3 := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None
  let unit := t'3
  if ¬ (((Gen.iso19111.json_read.AXIS_DIRECTIONS (α := α) : (Array String)).contains direction) = true) then
    return (← ((Gen.iso19111.json_read.invalid (α := α)) ("unhandled axis direction: " ++ direction) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Axis α))))
  let mut t'5 : (Option (Gen.iso19111.model.Meridian α)) := default
  if ((Gen.iso19111.json_read.contains (α := α)) object "meridian") = true then
    let t'6 ← (Gen.iso19111.json_read.get_object (α := α)) object "meridian"
    let t'7 ← (Gen.iso19111.json_read.Reader.build_meridian (α := α)) t'6
    t'5 := some t'7
  else
    t'5 := none
  let meridian := t'5
  let t'8 ← (Gen.iso19111.json_read.get_optional_number (α := α)) object "minimum_value"
  let minimum := t'8
  let t'9 ← (Gen.iso19111.json_read.get_optional_number (α := α)) object "maximum_value"
  let maximum := t'9
  let mut t'10 : (Option String) := default
  if ((Gen.iso19111.json_read.contains (α := α)) object "range_meaning") = true then
    let t'11 ← (Gen.iso19111.json_read.get_string (α := α)) object "range_meaning"
    let meaning := t'11
    if (meaning ≠ "exact") ∧ (meaning ≠ "wraparound") then
      return (← ((Gen.iso19111.json_read.invalid (α := α)) ("buildAxis: invalid range_meaning value: " ++ meaning) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Axis α))))
    t'10 := some meaning
  else
    t'10 := none
  let range_meaning := t'10
  let t'12 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let name := t'12.name
  return ({ name := name, abbreviation := abbreviation, direction := direction, unit := unit, meridian := meridian, minimum := minimum, maximum := maximum, range_meaning := range_meaning } : (Gen.iso19111.model.Axis α))

@[nospecialize] def Gen.iso19111.json_read.Reader.build_parameter {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Parameter α)) := do
  let t'1 ← Gen.iso19111.json_read.Reader.properties (α := α) self object true
  let identified := t'1
  let (code_space, code) := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')) (Rs.getO identified.identifiers 0)).getD default
  let integer := (decide (code_space = "EPSG")) && (decide (code = "1049"))
  let mut t'2 : (Gen.iso19111.model.ParameterValue α) := default
  if integer = true then
    let t'3 ← (Gen.iso19111.json_read.get_integer (α := α)) object "value"
    t'2 := Gen.iso19111.model.ParameterValue.Integer t'3
  else
    match Gen.crs_text.Object.get (α := α) object "value" with
    | some (Gen.crs_text.Value.String text) =>
      t'2 := Gen.iso19111.model.ParameterValue.Filename text
    | _ =>
      let t'4 ← (Gen.iso19111.json_read.get_measure (α := α)) object
      t'2 := Gen.iso19111.model.ParameterValue.Measure t'4
  let value := t'2
  return ({ name := identified.name, code_space := code_space, code := code, value := value } : (Gen.iso19111.model.Parameter α))

@[nospecialize] def Gen.iso19111.json_read.Reader.build_conversion {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "method"
  let method := t'1
  let t'2 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'2
  let t'3 ← Gen.iso19111.json_read.Reader.properties (α := α) self method false
  let method_properties := t'3
  let (code_space, code) := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')) (Rs.getO method_properties.identifiers 0)).getD default
  let mut parameters : (Array (Gen.iso19111.model.Parameter α)) := #[]
  if ((Gen.iso19111.json_read.contains (α := α)) object "parameters") = true then
    let t'4 ← (Gen.iso19111.json_read.get_array (α := α)) object "parameters"
    for parameter in t'4 do
      let Gen.crs_text.Value.Object parameter'5 := parameter
        | return (← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for a \"parameters\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α))))
      let t'7 ← Gen.iso19111.json_read.Reader.build_parameter (α := α) self parameter'5
      parameters := parameters.push t'7
  let mut conversion := (Gen.iso19111.model.Conversion.create_with_method (α := α)) method_properties.name code_space code parameters
  conversion := ({ conversion with identified := identified } : (Gen.iso19111.model.Conversion α))
  return conversion

@[nospecialize] def Gen.iso19111.json_read.Reader.build_cs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)) := do
  let t'1 ← (Gen.iso19111.json_read.get_string (α := α)) object "subtype"
  let subtype := t'1
  let t'2 ← (Gen.iso19111.json_read.get_value (α := α)) object "axis"
  let Gen.crs_text.Value.Array items := t'2
    | return (← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of \"axis\"" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α))))
  let mut axes : (Array (Gen.iso19111.model.Axis α)) := #[]
  for item in items do
    let Gen.crs_text.Value.Object item'3 := item
      | return (← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of a \"axis\" member" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α))))
    let t'5 ← Gen.iso19111.json_read.Reader.build_axis (α := α) self item'3
    axes := axes.push t'5
  let count := Int.ofNat axes.size
  let t'6 := subtype
  match t'6 with
  | "ellipsoidal" =>
    if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
      return Gen.iso19111.model.CoordinateSystem.Ellipsoidal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.EllipsoidalCS α))
    else
      match t'6 with
      | "Cartesian" =>
        if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
          let t'9 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
          return Gen.iso19111.model.CoordinateSystem.Cartesian t'9
        else
          match t'6 with
          | "vertical" =>
            if (count = (1 : Int)) then
              let t'11 := (0 : Int)
              let t'12 := Rs.idx axes t'11
              axes := axes.eraseIdxIfInBounds t'11.toNat
              return Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'12 } : (Gen.iso19111.model.VerticalCS α))
            else
              match t'6 with
              | "spherical" =>
                if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                  return Gen.iso19111.model.CoordinateSystem.Spherical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.SphericalCS α))
                else
                  match t'6 with
                  | "ellipsoidal" | "Cartesian" | "spherical" =>
                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | "vertical" =>
                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                match t'6 with
                | "ellipsoidal" | "Cartesian" | "spherical" =>
                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | "vertical" =>
                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
          | _ =>
            match t'6 with
            | "spherical" =>
              if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                return Gen.iso19111.model.CoordinateSystem.Spherical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.SphericalCS α))
              else
                match t'6 with
                | "ellipsoidal" | "Cartesian" | "spherical" =>
                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | "vertical" =>
                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | _ =>
              match t'6 with
              | "ellipsoidal" | "Cartesian" | "spherical" =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | "vertical" =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
      | _ =>
        match t'6 with
        | "vertical" =>
          if (count = (1 : Int)) then
            let t'28 := (0 : Int)
            let t'29 := Rs.idx axes t'28
            axes := axes.eraseIdxIfInBounds t'28.toNat
            return Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'29 } : (Gen.iso19111.model.VerticalCS α))
          else
            match t'6 with
            | "spherical" =>
              if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                return Gen.iso19111.model.CoordinateSystem.Spherical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.SphericalCS α))
              else
                match t'6 with
                | "ellipsoidal" | "Cartesian" | "spherical" =>
                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | "vertical" =>
                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | _ =>
              match t'6 with
              | "ellipsoidal" | "Cartesian" | "spherical" =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | "vertical" =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
        | _ =>
          match t'6 with
          | "spherical" =>
            if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
              return Gen.iso19111.model.CoordinateSystem.Spherical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.SphericalCS α))
            else
              match t'6 with
              | "ellipsoidal" | "Cartesian" | "spherical" =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | "vertical" =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
          | _ =>
            match t'6 with
            | "ellipsoidal" | "Cartesian" | "spherical" =>
              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | "vertical" =>
              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | _ =>
              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
  | _ =>
    match t'6 with
    | "Cartesian" =>
      if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
        let t'45 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
        return Gen.iso19111.model.CoordinateSystem.Cartesian t'45
      else
        match t'6 with
        | "vertical" =>
          if (count = (1 : Int)) then
            let t'47 := (0 : Int)
            let t'48 := Rs.idx axes t'47
            axes := axes.eraseIdxIfInBounds t'47.toNat
            return Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'48 } : (Gen.iso19111.model.VerticalCS α))
          else
            match t'6 with
            | "spherical" =>
              if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                return Gen.iso19111.model.CoordinateSystem.Spherical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.SphericalCS α))
              else
                match t'6 with
                | "ellipsoidal" | "Cartesian" | "spherical" =>
                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | "vertical" =>
                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | _ =>
              match t'6 with
              | "ellipsoidal" | "Cartesian" | "spherical" =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | "vertical" =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
        | _ =>
          match t'6 with
          | "spherical" =>
            if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
              return Gen.iso19111.model.CoordinateSystem.Spherical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.SphericalCS α))
            else
              match t'6 with
              | "ellipsoidal" | "Cartesian" | "spherical" =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | "vertical" =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
          | _ =>
            match t'6 with
            | "ellipsoidal" | "Cartesian" | "spherical" =>
              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | "vertical" =>
              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | _ =>
              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
    | _ =>
      match t'6 with
      | "vertical" =>
        if (count = (1 : Int)) then
          let t'64 := (0 : Int)
          let t'65 := Rs.idx axes t'64
          axes := axes.eraseIdxIfInBounds t'64.toNat
          return Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'65 } : (Gen.iso19111.model.VerticalCS α))
        else
          match t'6 with
          | "spherical" =>
            if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
              return Gen.iso19111.model.CoordinateSystem.Spherical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.SphericalCS α))
            else
              match t'6 with
              | "ellipsoidal" | "Cartesian" | "spherical" =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | "vertical" =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
          | _ =>
            match t'6 with
            | "ellipsoidal" | "Cartesian" | "spherical" =>
              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | "vertical" =>
              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | _ =>
              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
      | _ =>
        match t'6 with
        | "spherical" =>
          if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
            return Gen.iso19111.model.CoordinateSystem.Spherical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.SphericalCS α))
          else
            match t'6 with
            | "ellipsoidal" | "Cartesian" | "spherical" =>
              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | "vertical" =>
              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | _ =>
              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
        | _ =>
          match t'6 with
          | "ellipsoidal" | "Cartesian" | "spherical" =>
            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
          | "vertical" =>
            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
          | _ =>
            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))

@[nospecialize] def Gen.iso19111.json_read.Reader.build_prime_meridian {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.PrimeMeridian α)) := do
  let t'1 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'1
  let mut t'2 : (Gen.iso19111.model.Measure α) := default
  let t'3 ← (Gen.iso19111.json_read.get_value (α := α)) object "longitude"
  match t'3 with
  | Gen.crs_text.Value.Number number =>
    t'2 := ({ value := number, unit := Gen.iso19111.model.UnitOfMeasure.degree (α := α) } : (Gen.iso19111.model.Measure α))
  | Gen.crs_text.Value.Object inner =>
    let t'4 ← (Gen.iso19111.json_read.get_measure (α := α)) inner
    t'2 := t'4
  | _ =>
    return (← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of \"longitude\"" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.PrimeMeridian α))))
  let longitude := t'2
  return ({ identified := identified, longitude := longitude } : (Gen.iso19111.model.PrimeMeridian α))

@[nospecialize] def Gen.iso19111.json_read.Reader.dynamic_model {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Option String)) := do
  if ((Gen.iso19111.json_read.contains (α := α)) object "deformation_model") = true then
    let t'1 ← (Gen.iso19111.json_read.get_string (α := α)) object "deformation_model"
    return some t'1
  else
    return self.deformation_model

@[nospecialize] def Gen.iso19111.json_read.Reader.build_vertical_frame {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) (dynamic : Bool) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.VerticalReferenceFrame α)) := do
  let t'1 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let mut identified := t'1
  let t'2 ← (Gen.iso19111.json_read.Reader.anchor (α := α)) object
  identified := ({ identified with anchor := t'2 } : (Gen.iso19111.model.Identified α))
  let mut t'3 : ((Option α) × (Option String)) := default
  if dynamic = true then
    let t'4 ← (Gen.iso19111.json_read.get_number (α := α)) object "frame_reference_epoch"
    let t'5 ← Gen.iso19111.json_read.Reader.dynamic_model (α := α) self object
    t'3 := (some t'4, t'5)
  else
    let t'6 ← (Gen.iso19111.json_read.Reader.anchor_epoch (α := α)) object
    identified := ({ identified with anchor_epoch := t'6 } : (Gen.iso19111.model.Identified α))
    t'3 := (none, none)
  let (frame_epoch, deformation_model) := t'3
  return ({ realization_method := none, identified := identified, wkt1_type := "2005", frame_epoch := frame_epoch, deformation_model := deformation_model } : (Gen.iso19111.model.VerticalReferenceFrame α))

@[nospecialize] def Gen.iso19111.json_read.coordinate_system_from_json {α : Type} [Num α] (text : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)) := do
  let t'1 ← Except.mapError (fun (error : String) => Gen.iso19111.model.FactoryError.Invalid ("PROJJSON: " ++ error)) ((Gen.crs_text.parse_json (α := α)) text)
  let value := t'1
  let Gen.crs_text.Value.Object object := value
    | return (← ((Gen.iso19111.json_read.invalid (α := α)) "JSON object expected" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α))))
  let t'2 ← (Gen.iso19111.json_read.get_string (α := α)) object "type"
  if t'2 ≠ "CoordinateSystem" then
    return (← ((Gen.iso19111.json_read.invalid (α := α)) "PROJJSON object is not a coordinate system" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α))))
  let reader := ({ db := none, deformation_model := none } : (Gen.iso19111.json_read.Reader α))
  Gen.iso19111.json_read.Reader.build_cs (α := α) reader object

end ProjModel

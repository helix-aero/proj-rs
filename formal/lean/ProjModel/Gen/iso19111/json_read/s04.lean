-- Written by formal/extract from src/iso19111/json_read.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs_text
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json_read.s00
import ProjModel.Gen.iso19111.json_read.s01
import ProjModel.Gen.iso19111.json_read.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.wkt.s00

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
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
  let mut t'12 : Bool := (Gen.iso19111.json_read.contains (α := α)) parent "type"
  if t'12 then
    let t'13 ← (Gen.iso19111.json_read.get_string (α := α)) parent "type"
    t'12 := decide (t'13 = "Conversion")
  if (t'12 = true) ∧ (code_space = "EPSG") then
    match Gen.crs_text.Object.get (α := α) parent "name" with
    | some (Gen.crs_text.Value.String name) =>
      if ((Rs.startsWith (Rs.lower name) (Rs.pStr "utm zone ")) = true) ∧ ((Rs.contains name (Rs.pChar 'S')) = true) then
        let digits := String.ofList (Rs.takeWhileA (fun (x__ : Char) => Rs.isDigit (Rs.cp x__)) (Rs.chars (Rs.sliceStr name (Rs.slen "UTM zone ") (Rs.slen name)))).toList
        let t'14 := Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) digits
        match t'14 with
        | .ok part__16 =>
          if ((1 : Int) ≤ part__16 ∧ part__16 ≤ (60 : Int)) then
            let zone := part__16
            code := toString ((16100 : Int) + zone)
          else
            match t'14 with
            | _ =>
              pure ()
        | _ =>
          match t'14 with
          | _ =>
            pure ()
    | _ =>
      pure ()
  let mut identifier := (Gen.iso19111.model.Identifier.new (α := α)) code_space code
  if ¬ (version.isEmpty = true) then
    identifier := ({ identifier with version := some version } : Gen.iso19111.model.Identifier)
  if ((Gen.iso19111.json_read.contains (α := α)) object "authority_citation") = true then
    let t'20 ← (Gen.iso19111.json_read.get_string (α := α)) object "authority_citation"
    let citation := t'20
    if citation ≠ identifier.code_space then
      identifier := ({ identifier with authority_citation := some citation } : Gen.iso19111.model.Identifier)
  if ((Gen.iso19111.json_read.contains (α := α)) object "uri") = true then
    let t'21 ← (Gen.iso19111.json_read.get_string (α := α)) object "uri"
    identifier := ({ identifier with uri := some t'21 } : Gen.iso19111.model.Identifier)
  return identifier

@[nospecialize] def Gen.iso19111.json_read.Reader.properties_named {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) (name : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identified α)) := do
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) name
  if ((Gen.iso19111.json_read.contains (α := α)) object "ids") = true then
    let t'1 ← (Gen.iso19111.json_read.get_array (α := α)) object "ids"
    for id' in t'1 do
      let Gen.crs_text.Value.Object id''2 := id'
        | return (← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of \"ids\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identified α))))
      let t'4 ← Gen.iso19111.json_read.Reader.build_id (α := α) self object id''2
      identified := ({ identified with identifiers := identified.identifiers.push t'4 } : (Gen.iso19111.model.Identified α))
  else
    if ((Gen.iso19111.json_read.contains (α := α)) object "id") = true then
      let t'5 ← (Gen.iso19111.json_read.get_object (α := α)) object "id"
      let id' := t'5
      let t'6 ← Gen.iso19111.json_read.Reader.build_id (α := α) self object id'
      identified := ({ identified with identifiers := identified.identifiers.push t'6 } : (Gen.iso19111.model.Identified α))
  if ((Gen.iso19111.json_read.contains (α := α)) object "remarks") = true then
    let t'7 ← (Gen.iso19111.json_read.get_string (α := α)) object "remarks"
    identified := ({ identified with remarks := t'7 } : (Gen.iso19111.model.Identified α))
  if ((Gen.iso19111.json_read.contains (α := α)) object "usages") = true then
    let t'8 ← (Gen.iso19111.json_read.get_value (α := α)) object "usages"
    let Gen.crs_text.Value.Array usages := t'8
      | return (← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of \"usages\"" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identified α))))
    for usage in usages do
      let Gen.crs_text.Value.Object usage'9 := usage
        | return (← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of \"usages\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identified α))))
      let t'11 ← (Gen.iso19111.json_read.Reader.build_domain (α := α)) usage'9
      match t'11 with
      | some domain =>
        identified := ({ identified with domains := identified.domains.push domain } : (Gen.iso19111.model.Identified α))
      | none =>
        return (← ((Gen.iso19111.json_read.invalid (α := α)) "missing children in \"usages\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identified α))))
  else
    let t'12 ← (Gen.iso19111.json_read.Reader.build_domain (α := α)) object
    match t'12 with
    | some domain =>
      identified := ({ identified with domains := identified.domains.push domain } : (Gen.iso19111.model.Identified α))
    | _ =>
      pure ()
  let t'13 ← (Gen.iso19111.json_read.Reader.build_vertical_extent (α := α)) object
  identified := ({ identified with vertical_extent := t'13 } : (Gen.iso19111.model.Identified α))
  return identified

@[nospecialize] def Gen.iso19111.json_read.Reader.properties {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identified α)) := do
  let t'1 ← (Gen.iso19111.json_read.get_string (α := α)) object "name"
  Gen.iso19111.json_read.Reader.properties_named (α := α) self object t'1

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
  let t'12 ← Gen.iso19111.json_read.Reader.properties (α := α) self object
  let name := t'12.name
  return ({ name := name, abbreviation := abbreviation, direction := direction, unit := unit, meridian := meridian, minimum := minimum, maximum := maximum, range_meaning := range_meaning } : (Gen.iso19111.model.Axis α))

@[nospecialize] def Gen.iso19111.json_read.Reader.build_parameter {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Parameter α)) := do
  let t'1 ← Gen.iso19111.json_read.Reader.properties (α := α) self object
  let identified := t'1
  let (code_space, code) := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')) (Rs.getO identified.identifiers 0)).getD default
  let integer := ((decide (code_space = "EPSG")) && (match code with | "1048" | "1037" => true | _ => false)) || (match identified.name with | "EPSG code for Interpolation CRS" | "EPSG code for Horizontal CRS" => true | _ => false)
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
                  | "affine" =>
                    if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                      let t'15 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
                      return Gen.iso19111.model.CoordinateSystem.Affine t'15
                    else
                      match t'6 with
                      | "ordinal" =>
                        return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                      | "parametric" =>
                        if (count = (1 : Int)) then
                          let t'18 := (0 : Int)
                          let t'19 := Rs.idx axes t'18
                          axes := axes.eraseIdxIfInBounds t'18.toNat
                          return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'19 } : (Gen.iso19111.niche.ParametricCS α))
                        else
                          match t'6 with
                          | "TemporalDateTime" =>
                            if (count = (1 : Int)) then
                              let t'21 := (0 : Int)
                              let t'22 := Rs.idx axes t'21
                              axes := axes.eraseIdxIfInBounds t'21.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'22 Gen.iso19111.niche.TemporalCsKind.DateTime
                            else
                              match t'6 with
                              | "TemporalCount" =>
                                if (count = (1 : Int)) then
                                  let t'24 := (0 : Int)
                                  let t'25 := Rs.idx axes t'24
                                  axes := axes.eraseIdxIfInBounds t'24.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'25 Gen.iso19111.niche.TemporalCsKind.Count
                                else
                                  match t'6 with
                                  | "TemporalMeasure" =>
                                    if (count = (1 : Int)) then
                                      let t'27 := (0 : Int)
                                      let t'28 := Rs.idx axes t'27
                                      axes := axes.eraseIdxIfInBounds t'27.toNat
                                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'28 Gen.iso19111.niche.TemporalCsKind.Measure
                                    else
                                      match t'6 with
                                      | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                      | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                      | _ =>
                                        ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    match t'6 with
                                    | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | _ =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "TemporalMeasure" =>
                                  if (count = (1 : Int)) then
                                    let t'36 := (0 : Int)
                                    let t'37 := Rs.idx axes t'36
                                    axes := axes.eraseIdxIfInBounds t'36.toNat
                                    return (Gen.iso19111.json_read.temporal_cs (α := α)) t'37 Gen.iso19111.niche.TemporalCsKind.Measure
                                  else
                                    match t'6 with
                                    | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | _ =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalCount" =>
                              if (count = (1 : Int)) then
                                let t'45 := (0 : Int)
                                let t'46 := Rs.idx axes t'45
                                axes := axes.eraseIdxIfInBounds t'45.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'46 Gen.iso19111.niche.TemporalCsKind.Count
                              else
                                match t'6 with
                                | "TemporalMeasure" =>
                                  if (count = (1 : Int)) then
                                    let t'48 := (0 : Int)
                                    let t'49 := Rs.idx axes t'48
                                    axes := axes.eraseIdxIfInBounds t'48.toNat
                                    return (Gen.iso19111.json_read.temporal_cs (α := α)) t'49 Gen.iso19111.niche.TemporalCsKind.Measure
                                  else
                                    match t'6 with
                                    | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | _ =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'57 := (0 : Int)
                                  let t'58 := Rs.idx axes t'57
                                  axes := axes.eraseIdxIfInBounds t'57.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'58 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalDateTime" =>
                          if (count = (1 : Int)) then
                            let t'66 := (0 : Int)
                            let t'67 := Rs.idx axes t'66
                            axes := axes.eraseIdxIfInBounds t'66.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'67 Gen.iso19111.niche.TemporalCsKind.DateTime
                          else
                            match t'6 with
                            | "TemporalCount" =>
                              if (count = (1 : Int)) then
                                let t'69 := (0 : Int)
                                let t'70 := Rs.idx axes t'69
                                axes := axes.eraseIdxIfInBounds t'69.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'70 Gen.iso19111.niche.TemporalCsKind.Count
                              else
                                match t'6 with
                                | "TemporalMeasure" =>
                                  if (count = (1 : Int)) then
                                    let t'72 := (0 : Int)
                                    let t'73 := Rs.idx axes t'72
                                    axes := axes.eraseIdxIfInBounds t'72.toNat
                                    return (Gen.iso19111.json_read.temporal_cs (α := α)) t'73 Gen.iso19111.niche.TemporalCsKind.Measure
                                  else
                                    match t'6 with
                                    | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | _ =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'81 := (0 : Int)
                                  let t'82 := Rs.idx axes t'81
                                  axes := axes.eraseIdxIfInBounds t'81.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'82 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'90 := (0 : Int)
                              let t'91 := Rs.idx axes t'90
                              axes := axes.eraseIdxIfInBounds t'90.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'91 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'93 := (0 : Int)
                                  let t'94 := Rs.idx axes t'93
                                  axes := axes.eraseIdxIfInBounds t'93.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'94 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'102 := (0 : Int)
                                let t'103 := Rs.idx axes t'102
                                axes := axes.eraseIdxIfInBounds t'102.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'103 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "ordinal" =>
                      return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                    | "parametric" =>
                      if (count = (1 : Int)) then
                        let t'112 := (0 : Int)
                        let t'113 := Rs.idx axes t'112
                        axes := axes.eraseIdxIfInBounds t'112.toNat
                        return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'113 } : (Gen.iso19111.niche.ParametricCS α))
                      else
                        match t'6 with
                        | "TemporalDateTime" =>
                          if (count = (1 : Int)) then
                            let t'115 := (0 : Int)
                            let t'116 := Rs.idx axes t'115
                            axes := axes.eraseIdxIfInBounds t'115.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'116 Gen.iso19111.niche.TemporalCsKind.DateTime
                          else
                            match t'6 with
                            | "TemporalCount" =>
                              if (count = (1 : Int)) then
                                let t'118 := (0 : Int)
                                let t'119 := Rs.idx axes t'118
                                axes := axes.eraseIdxIfInBounds t'118.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'119 Gen.iso19111.niche.TemporalCsKind.Count
                              else
                                match t'6 with
                                | "TemporalMeasure" =>
                                  if (count = (1 : Int)) then
                                    let t'121 := (0 : Int)
                                    let t'122 := Rs.idx axes t'121
                                    axes := axes.eraseIdxIfInBounds t'121.toNat
                                    return (Gen.iso19111.json_read.temporal_cs (α := α)) t'122 Gen.iso19111.niche.TemporalCsKind.Measure
                                  else
                                    match t'6 with
                                    | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | _ =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'130 := (0 : Int)
                                  let t'131 := Rs.idx axes t'130
                                  axes := axes.eraseIdxIfInBounds t'130.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'131 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'139 := (0 : Int)
                              let t'140 := Rs.idx axes t'139
                              axes := axes.eraseIdxIfInBounds t'139.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'140 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'142 := (0 : Int)
                                  let t'143 := Rs.idx axes t'142
                                  axes := axes.eraseIdxIfInBounds t'142.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'143 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'151 := (0 : Int)
                                let t'152 := Rs.idx axes t'151
                                axes := axes.eraseIdxIfInBounds t'151.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'152 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalDateTime" =>
                        if (count = (1 : Int)) then
                          let t'160 := (0 : Int)
                          let t'161 := Rs.idx axes t'160
                          axes := axes.eraseIdxIfInBounds t'160.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'161 Gen.iso19111.niche.TemporalCsKind.DateTime
                        else
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'163 := (0 : Int)
                              let t'164 := Rs.idx axes t'163
                              axes := axes.eraseIdxIfInBounds t'163.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'164 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'166 := (0 : Int)
                                  let t'167 := Rs.idx axes t'166
                                  axes := axes.eraseIdxIfInBounds t'166.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'167 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'175 := (0 : Int)
                                let t'176 := Rs.idx axes t'175
                                axes := axes.eraseIdxIfInBounds t'175.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'176 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'184 := (0 : Int)
                            let t'185 := Rs.idx axes t'184
                            axes := axes.eraseIdxIfInBounds t'184.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'185 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'187 := (0 : Int)
                                let t'188 := Rs.idx axes t'187
                                axes := axes.eraseIdxIfInBounds t'187.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'188 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'196 := (0 : Int)
                              let t'197 := Rs.idx axes t'196
                              axes := axes.eraseIdxIfInBounds t'196.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'197 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                match t'6 with
                | "affine" =>
                  if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                    let t'205 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
                    return Gen.iso19111.model.CoordinateSystem.Affine t'205
                  else
                    match t'6 with
                    | "ordinal" =>
                      return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                    | "parametric" =>
                      if (count = (1 : Int)) then
                        let t'208 := (0 : Int)
                        let t'209 := Rs.idx axes t'208
                        axes := axes.eraseIdxIfInBounds t'208.toNat
                        return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'209 } : (Gen.iso19111.niche.ParametricCS α))
                      else
                        match t'6 with
                        | "TemporalDateTime" =>
                          if (count = (1 : Int)) then
                            let t'211 := (0 : Int)
                            let t'212 := Rs.idx axes t'211
                            axes := axes.eraseIdxIfInBounds t'211.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'212 Gen.iso19111.niche.TemporalCsKind.DateTime
                          else
                            match t'6 with
                            | "TemporalCount" =>
                              if (count = (1 : Int)) then
                                let t'214 := (0 : Int)
                                let t'215 := Rs.idx axes t'214
                                axes := axes.eraseIdxIfInBounds t'214.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'215 Gen.iso19111.niche.TemporalCsKind.Count
                              else
                                match t'6 with
                                | "TemporalMeasure" =>
                                  if (count = (1 : Int)) then
                                    let t'217 := (0 : Int)
                                    let t'218 := Rs.idx axes t'217
                                    axes := axes.eraseIdxIfInBounds t'217.toNat
                                    return (Gen.iso19111.json_read.temporal_cs (α := α)) t'218 Gen.iso19111.niche.TemporalCsKind.Measure
                                  else
                                    match t'6 with
                                    | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | _ =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'226 := (0 : Int)
                                  let t'227 := Rs.idx axes t'226
                                  axes := axes.eraseIdxIfInBounds t'226.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'227 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'235 := (0 : Int)
                              let t'236 := Rs.idx axes t'235
                              axes := axes.eraseIdxIfInBounds t'235.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'236 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'238 := (0 : Int)
                                  let t'239 := Rs.idx axes t'238
                                  axes := axes.eraseIdxIfInBounds t'238.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'239 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'247 := (0 : Int)
                                let t'248 := Rs.idx axes t'247
                                axes := axes.eraseIdxIfInBounds t'247.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'248 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalDateTime" =>
                        if (count = (1 : Int)) then
                          let t'256 := (0 : Int)
                          let t'257 := Rs.idx axes t'256
                          axes := axes.eraseIdxIfInBounds t'256.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'257 Gen.iso19111.niche.TemporalCsKind.DateTime
                        else
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'259 := (0 : Int)
                              let t'260 := Rs.idx axes t'259
                              axes := axes.eraseIdxIfInBounds t'259.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'260 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'262 := (0 : Int)
                                  let t'263 := Rs.idx axes t'262
                                  axes := axes.eraseIdxIfInBounds t'262.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'263 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'271 := (0 : Int)
                                let t'272 := Rs.idx axes t'271
                                axes := axes.eraseIdxIfInBounds t'271.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'272 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'280 := (0 : Int)
                            let t'281 := Rs.idx axes t'280
                            axes := axes.eraseIdxIfInBounds t'280.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'281 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'283 := (0 : Int)
                                let t'284 := Rs.idx axes t'283
                                axes := axes.eraseIdxIfInBounds t'283.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'284 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'292 := (0 : Int)
                              let t'293 := Rs.idx axes t'292
                              axes := axes.eraseIdxIfInBounds t'292.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'293 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "ordinal" =>
                    return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                  | "parametric" =>
                    if (count = (1 : Int)) then
                      let t'302 := (0 : Int)
                      let t'303 := Rs.idx axes t'302
                      axes := axes.eraseIdxIfInBounds t'302.toNat
                      return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'303 } : (Gen.iso19111.niche.ParametricCS α))
                    else
                      match t'6 with
                      | "TemporalDateTime" =>
                        if (count = (1 : Int)) then
                          let t'305 := (0 : Int)
                          let t'306 := Rs.idx axes t'305
                          axes := axes.eraseIdxIfInBounds t'305.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'306 Gen.iso19111.niche.TemporalCsKind.DateTime
                        else
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'308 := (0 : Int)
                              let t'309 := Rs.idx axes t'308
                              axes := axes.eraseIdxIfInBounds t'308.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'309 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'311 := (0 : Int)
                                  let t'312 := Rs.idx axes t'311
                                  axes := axes.eraseIdxIfInBounds t'311.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'312 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'320 := (0 : Int)
                                let t'321 := Rs.idx axes t'320
                                axes := axes.eraseIdxIfInBounds t'320.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'321 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'329 := (0 : Int)
                            let t'330 := Rs.idx axes t'329
                            axes := axes.eraseIdxIfInBounds t'329.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'330 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'332 := (0 : Int)
                                let t'333 := Rs.idx axes t'332
                                axes := axes.eraseIdxIfInBounds t'332.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'333 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'341 := (0 : Int)
                              let t'342 := Rs.idx axes t'341
                              axes := axes.eraseIdxIfInBounds t'341.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'342 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'350 := (0 : Int)
                        let t'351 := Rs.idx axes t'350
                        axes := axes.eraseIdxIfInBounds t'350.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'351 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'353 := (0 : Int)
                            let t'354 := Rs.idx axes t'353
                            axes := axes.eraseIdxIfInBounds t'353.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'354 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'356 := (0 : Int)
                                let t'357 := Rs.idx axes t'356
                                axes := axes.eraseIdxIfInBounds t'356.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'357 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'365 := (0 : Int)
                              let t'366 := Rs.idx axes t'365
                              axes := axes.eraseIdxIfInBounds t'365.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'366 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'374 := (0 : Int)
                          let t'375 := Rs.idx axes t'374
                          axes := axes.eraseIdxIfInBounds t'374.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'375 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'377 := (0 : Int)
                              let t'378 := Rs.idx axes t'377
                              axes := axes.eraseIdxIfInBounds t'377.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'378 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'386 := (0 : Int)
                            let t'387 := Rs.idx axes t'386
                            axes := axes.eraseIdxIfInBounds t'386.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'387 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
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
                | "affine" =>
                  if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                    let t'396 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
                    return Gen.iso19111.model.CoordinateSystem.Affine t'396
                  else
                    match t'6 with
                    | "ordinal" =>
                      return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                    | "parametric" =>
                      if (count = (1 : Int)) then
                        let t'399 := (0 : Int)
                        let t'400 := Rs.idx axes t'399
                        axes := axes.eraseIdxIfInBounds t'399.toNat
                        return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'400 } : (Gen.iso19111.niche.ParametricCS α))
                      else
                        match t'6 with
                        | "TemporalDateTime" =>
                          if (count = (1 : Int)) then
                            let t'402 := (0 : Int)
                            let t'403 := Rs.idx axes t'402
                            axes := axes.eraseIdxIfInBounds t'402.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'403 Gen.iso19111.niche.TemporalCsKind.DateTime
                          else
                            match t'6 with
                            | "TemporalCount" =>
                              if (count = (1 : Int)) then
                                let t'405 := (0 : Int)
                                let t'406 := Rs.idx axes t'405
                                axes := axes.eraseIdxIfInBounds t'405.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'406 Gen.iso19111.niche.TemporalCsKind.Count
                              else
                                match t'6 with
                                | "TemporalMeasure" =>
                                  if (count = (1 : Int)) then
                                    let t'408 := (0 : Int)
                                    let t'409 := Rs.idx axes t'408
                                    axes := axes.eraseIdxIfInBounds t'408.toNat
                                    return (Gen.iso19111.json_read.temporal_cs (α := α)) t'409 Gen.iso19111.niche.TemporalCsKind.Measure
                                  else
                                    match t'6 with
                                    | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | _ =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'417 := (0 : Int)
                                  let t'418 := Rs.idx axes t'417
                                  axes := axes.eraseIdxIfInBounds t'417.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'418 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'426 := (0 : Int)
                              let t'427 := Rs.idx axes t'426
                              axes := axes.eraseIdxIfInBounds t'426.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'427 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'429 := (0 : Int)
                                  let t'430 := Rs.idx axes t'429
                                  axes := axes.eraseIdxIfInBounds t'429.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'430 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'438 := (0 : Int)
                                let t'439 := Rs.idx axes t'438
                                axes := axes.eraseIdxIfInBounds t'438.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'439 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalDateTime" =>
                        if (count = (1 : Int)) then
                          let t'447 := (0 : Int)
                          let t'448 := Rs.idx axes t'447
                          axes := axes.eraseIdxIfInBounds t'447.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'448 Gen.iso19111.niche.TemporalCsKind.DateTime
                        else
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'450 := (0 : Int)
                              let t'451 := Rs.idx axes t'450
                              axes := axes.eraseIdxIfInBounds t'450.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'451 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'453 := (0 : Int)
                                  let t'454 := Rs.idx axes t'453
                                  axes := axes.eraseIdxIfInBounds t'453.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'454 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'462 := (0 : Int)
                                let t'463 := Rs.idx axes t'462
                                axes := axes.eraseIdxIfInBounds t'462.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'463 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'471 := (0 : Int)
                            let t'472 := Rs.idx axes t'471
                            axes := axes.eraseIdxIfInBounds t'471.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'472 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'474 := (0 : Int)
                                let t'475 := Rs.idx axes t'474
                                axes := axes.eraseIdxIfInBounds t'474.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'475 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'483 := (0 : Int)
                              let t'484 := Rs.idx axes t'483
                              axes := axes.eraseIdxIfInBounds t'483.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'484 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "ordinal" =>
                    return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                  | "parametric" =>
                    if (count = (1 : Int)) then
                      let t'493 := (0 : Int)
                      let t'494 := Rs.idx axes t'493
                      axes := axes.eraseIdxIfInBounds t'493.toNat
                      return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'494 } : (Gen.iso19111.niche.ParametricCS α))
                    else
                      match t'6 with
                      | "TemporalDateTime" =>
                        if (count = (1 : Int)) then
                          let t'496 := (0 : Int)
                          let t'497 := Rs.idx axes t'496
                          axes := axes.eraseIdxIfInBounds t'496.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'497 Gen.iso19111.niche.TemporalCsKind.DateTime
                        else
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'499 := (0 : Int)
                              let t'500 := Rs.idx axes t'499
                              axes := axes.eraseIdxIfInBounds t'499.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'500 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'502 := (0 : Int)
                                  let t'503 := Rs.idx axes t'502
                                  axes := axes.eraseIdxIfInBounds t'502.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'503 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'511 := (0 : Int)
                                let t'512 := Rs.idx axes t'511
                                axes := axes.eraseIdxIfInBounds t'511.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'512 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'520 := (0 : Int)
                            let t'521 := Rs.idx axes t'520
                            axes := axes.eraseIdxIfInBounds t'520.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'521 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'523 := (0 : Int)
                                let t'524 := Rs.idx axes t'523
                                axes := axes.eraseIdxIfInBounds t'523.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'524 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'532 := (0 : Int)
                              let t'533 := Rs.idx axes t'532
                              axes := axes.eraseIdxIfInBounds t'532.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'533 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'541 := (0 : Int)
                        let t'542 := Rs.idx axes t'541
                        axes := axes.eraseIdxIfInBounds t'541.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'542 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'544 := (0 : Int)
                            let t'545 := Rs.idx axes t'544
                            axes := axes.eraseIdxIfInBounds t'544.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'545 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'547 := (0 : Int)
                                let t'548 := Rs.idx axes t'547
                                axes := axes.eraseIdxIfInBounds t'547.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'548 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'556 := (0 : Int)
                              let t'557 := Rs.idx axes t'556
                              axes := axes.eraseIdxIfInBounds t'556.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'557 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'565 := (0 : Int)
                          let t'566 := Rs.idx axes t'565
                          axes := axes.eraseIdxIfInBounds t'565.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'566 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'568 := (0 : Int)
                              let t'569 := Rs.idx axes t'568
                              axes := axes.eraseIdxIfInBounds t'568.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'569 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'577 := (0 : Int)
                            let t'578 := Rs.idx axes t'577
                            axes := axes.eraseIdxIfInBounds t'577.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'578 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | _ =>
              match t'6 with
              | "affine" =>
                if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                  let t'586 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
                  return Gen.iso19111.model.CoordinateSystem.Affine t'586
                else
                  match t'6 with
                  | "ordinal" =>
                    return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                  | "parametric" =>
                    if (count = (1 : Int)) then
                      let t'589 := (0 : Int)
                      let t'590 := Rs.idx axes t'589
                      axes := axes.eraseIdxIfInBounds t'589.toNat
                      return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'590 } : (Gen.iso19111.niche.ParametricCS α))
                    else
                      match t'6 with
                      | "TemporalDateTime" =>
                        if (count = (1 : Int)) then
                          let t'592 := (0 : Int)
                          let t'593 := Rs.idx axes t'592
                          axes := axes.eraseIdxIfInBounds t'592.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'593 Gen.iso19111.niche.TemporalCsKind.DateTime
                        else
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'595 := (0 : Int)
                              let t'596 := Rs.idx axes t'595
                              axes := axes.eraseIdxIfInBounds t'595.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'596 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'598 := (0 : Int)
                                  let t'599 := Rs.idx axes t'598
                                  axes := axes.eraseIdxIfInBounds t'598.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'599 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'607 := (0 : Int)
                                let t'608 := Rs.idx axes t'607
                                axes := axes.eraseIdxIfInBounds t'607.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'608 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'616 := (0 : Int)
                            let t'617 := Rs.idx axes t'616
                            axes := axes.eraseIdxIfInBounds t'616.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'617 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'619 := (0 : Int)
                                let t'620 := Rs.idx axes t'619
                                axes := axes.eraseIdxIfInBounds t'619.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'620 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'628 := (0 : Int)
                              let t'629 := Rs.idx axes t'628
                              axes := axes.eraseIdxIfInBounds t'628.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'629 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'637 := (0 : Int)
                        let t'638 := Rs.idx axes t'637
                        axes := axes.eraseIdxIfInBounds t'637.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'638 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'640 := (0 : Int)
                            let t'641 := Rs.idx axes t'640
                            axes := axes.eraseIdxIfInBounds t'640.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'641 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'643 := (0 : Int)
                                let t'644 := Rs.idx axes t'643
                                axes := axes.eraseIdxIfInBounds t'643.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'644 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'652 := (0 : Int)
                              let t'653 := Rs.idx axes t'652
                              axes := axes.eraseIdxIfInBounds t'652.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'653 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'661 := (0 : Int)
                          let t'662 := Rs.idx axes t'661
                          axes := axes.eraseIdxIfInBounds t'661.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'662 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'664 := (0 : Int)
                              let t'665 := Rs.idx axes t'664
                              axes := axes.eraseIdxIfInBounds t'664.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'665 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'673 := (0 : Int)
                            let t'674 := Rs.idx axes t'673
                            axes := axes.eraseIdxIfInBounds t'673.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'674 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                match t'6 with
                | "ordinal" =>
                  return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                | "parametric" =>
                  if (count = (1 : Int)) then
                    let t'683 := (0 : Int)
                    let t'684 := Rs.idx axes t'683
                    axes := axes.eraseIdxIfInBounds t'683.toNat
                    return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'684 } : (Gen.iso19111.niche.ParametricCS α))
                  else
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'686 := (0 : Int)
                        let t'687 := Rs.idx axes t'686
                        axes := axes.eraseIdxIfInBounds t'686.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'687 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'689 := (0 : Int)
                            let t'690 := Rs.idx axes t'689
                            axes := axes.eraseIdxIfInBounds t'689.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'690 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'692 := (0 : Int)
                                let t'693 := Rs.idx axes t'692
                                axes := axes.eraseIdxIfInBounds t'692.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'693 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'701 := (0 : Int)
                              let t'702 := Rs.idx axes t'701
                              axes := axes.eraseIdxIfInBounds t'701.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'702 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'710 := (0 : Int)
                          let t'711 := Rs.idx axes t'710
                          axes := axes.eraseIdxIfInBounds t'710.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'711 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'713 := (0 : Int)
                              let t'714 := Rs.idx axes t'713
                              axes := axes.eraseIdxIfInBounds t'713.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'714 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'722 := (0 : Int)
                            let t'723 := Rs.idx axes t'722
                            axes := axes.eraseIdxIfInBounds t'722.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'723 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalDateTime" =>
                    if (count = (1 : Int)) then
                      let t'731 := (0 : Int)
                      let t'732 := Rs.idx axes t'731
                      axes := axes.eraseIdxIfInBounds t'731.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'732 Gen.iso19111.niche.TemporalCsKind.DateTime
                    else
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'734 := (0 : Int)
                          let t'735 := Rs.idx axes t'734
                          axes := axes.eraseIdxIfInBounds t'734.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'735 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'737 := (0 : Int)
                              let t'738 := Rs.idx axes t'737
                              axes := axes.eraseIdxIfInBounds t'737.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'738 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'746 := (0 : Int)
                            let t'747 := Rs.idx axes t'746
                            axes := axes.eraseIdxIfInBounds t'746.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'747 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'755 := (0 : Int)
                        let t'756 := Rs.idx axes t'755
                        axes := axes.eraseIdxIfInBounds t'755.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'756 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'758 := (0 : Int)
                            let t'759 := Rs.idx axes t'758
                            axes := axes.eraseIdxIfInBounds t'758.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'759 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'767 := (0 : Int)
                          let t'768 := Rs.idx axes t'767
                          axes := axes.eraseIdxIfInBounds t'767.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'768 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
      | _ =>
        match t'6 with
        | "vertical" =>
          if (count = (1 : Int)) then
            let t'776 := (0 : Int)
            let t'777 := Rs.idx axes t'776
            axes := axes.eraseIdxIfInBounds t'776.toNat
            return Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'777 } : (Gen.iso19111.model.VerticalCS α))
          else
            match t'6 with
            | "spherical" =>
              if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                return Gen.iso19111.model.CoordinateSystem.Spherical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.SphericalCS α))
              else
                match t'6 with
                | "affine" =>
                  if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                    let t'780 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
                    return Gen.iso19111.model.CoordinateSystem.Affine t'780
                  else
                    match t'6 with
                    | "ordinal" =>
                      return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                    | "parametric" =>
                      if (count = (1 : Int)) then
                        let t'783 := (0 : Int)
                        let t'784 := Rs.idx axes t'783
                        axes := axes.eraseIdxIfInBounds t'783.toNat
                        return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'784 } : (Gen.iso19111.niche.ParametricCS α))
                      else
                        match t'6 with
                        | "TemporalDateTime" =>
                          if (count = (1 : Int)) then
                            let t'786 := (0 : Int)
                            let t'787 := Rs.idx axes t'786
                            axes := axes.eraseIdxIfInBounds t'786.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'787 Gen.iso19111.niche.TemporalCsKind.DateTime
                          else
                            match t'6 with
                            | "TemporalCount" =>
                              if (count = (1 : Int)) then
                                let t'789 := (0 : Int)
                                let t'790 := Rs.idx axes t'789
                                axes := axes.eraseIdxIfInBounds t'789.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'790 Gen.iso19111.niche.TemporalCsKind.Count
                              else
                                match t'6 with
                                | "TemporalMeasure" =>
                                  if (count = (1 : Int)) then
                                    let t'792 := (0 : Int)
                                    let t'793 := Rs.idx axes t'792
                                    axes := axes.eraseIdxIfInBounds t'792.toNat
                                    return (Gen.iso19111.json_read.temporal_cs (α := α)) t'793 Gen.iso19111.niche.TemporalCsKind.Measure
                                  else
                                    match t'6 with
                                    | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | _ =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'801 := (0 : Int)
                                  let t'802 := Rs.idx axes t'801
                                  axes := axes.eraseIdxIfInBounds t'801.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'802 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'810 := (0 : Int)
                              let t'811 := Rs.idx axes t'810
                              axes := axes.eraseIdxIfInBounds t'810.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'811 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'813 := (0 : Int)
                                  let t'814 := Rs.idx axes t'813
                                  axes := axes.eraseIdxIfInBounds t'813.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'814 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'822 := (0 : Int)
                                let t'823 := Rs.idx axes t'822
                                axes := axes.eraseIdxIfInBounds t'822.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'823 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalDateTime" =>
                        if (count = (1 : Int)) then
                          let t'831 := (0 : Int)
                          let t'832 := Rs.idx axes t'831
                          axes := axes.eraseIdxIfInBounds t'831.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'832 Gen.iso19111.niche.TemporalCsKind.DateTime
                        else
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'834 := (0 : Int)
                              let t'835 := Rs.idx axes t'834
                              axes := axes.eraseIdxIfInBounds t'834.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'835 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'837 := (0 : Int)
                                  let t'838 := Rs.idx axes t'837
                                  axes := axes.eraseIdxIfInBounds t'837.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'838 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'846 := (0 : Int)
                                let t'847 := Rs.idx axes t'846
                                axes := axes.eraseIdxIfInBounds t'846.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'847 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'855 := (0 : Int)
                            let t'856 := Rs.idx axes t'855
                            axes := axes.eraseIdxIfInBounds t'855.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'856 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'858 := (0 : Int)
                                let t'859 := Rs.idx axes t'858
                                axes := axes.eraseIdxIfInBounds t'858.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'859 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'867 := (0 : Int)
                              let t'868 := Rs.idx axes t'867
                              axes := axes.eraseIdxIfInBounds t'867.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'868 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "ordinal" =>
                    return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                  | "parametric" =>
                    if (count = (1 : Int)) then
                      let t'877 := (0 : Int)
                      let t'878 := Rs.idx axes t'877
                      axes := axes.eraseIdxIfInBounds t'877.toNat
                      return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'878 } : (Gen.iso19111.niche.ParametricCS α))
                    else
                      match t'6 with
                      | "TemporalDateTime" =>
                        if (count = (1 : Int)) then
                          let t'880 := (0 : Int)
                          let t'881 := Rs.idx axes t'880
                          axes := axes.eraseIdxIfInBounds t'880.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'881 Gen.iso19111.niche.TemporalCsKind.DateTime
                        else
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'883 := (0 : Int)
                              let t'884 := Rs.idx axes t'883
                              axes := axes.eraseIdxIfInBounds t'883.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'884 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'886 := (0 : Int)
                                  let t'887 := Rs.idx axes t'886
                                  axes := axes.eraseIdxIfInBounds t'886.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'887 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'895 := (0 : Int)
                                let t'896 := Rs.idx axes t'895
                                axes := axes.eraseIdxIfInBounds t'895.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'896 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'904 := (0 : Int)
                            let t'905 := Rs.idx axes t'904
                            axes := axes.eraseIdxIfInBounds t'904.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'905 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'907 := (0 : Int)
                                let t'908 := Rs.idx axes t'907
                                axes := axes.eraseIdxIfInBounds t'907.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'908 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'916 := (0 : Int)
                              let t'917 := Rs.idx axes t'916
                              axes := axes.eraseIdxIfInBounds t'916.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'917 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'925 := (0 : Int)
                        let t'926 := Rs.idx axes t'925
                        axes := axes.eraseIdxIfInBounds t'925.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'926 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'928 := (0 : Int)
                            let t'929 := Rs.idx axes t'928
                            axes := axes.eraseIdxIfInBounds t'928.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'929 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'931 := (0 : Int)
                                let t'932 := Rs.idx axes t'931
                                axes := axes.eraseIdxIfInBounds t'931.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'932 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'940 := (0 : Int)
                              let t'941 := Rs.idx axes t'940
                              axes := axes.eraseIdxIfInBounds t'940.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'941 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'949 := (0 : Int)
                          let t'950 := Rs.idx axes t'949
                          axes := axes.eraseIdxIfInBounds t'949.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'950 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'952 := (0 : Int)
                              let t'953 := Rs.idx axes t'952
                              axes := axes.eraseIdxIfInBounds t'952.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'953 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'961 := (0 : Int)
                            let t'962 := Rs.idx axes t'961
                            axes := axes.eraseIdxIfInBounds t'961.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'962 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | _ =>
              match t'6 with
              | "affine" =>
                if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                  let t'970 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
                  return Gen.iso19111.model.CoordinateSystem.Affine t'970
                else
                  match t'6 with
                  | "ordinal" =>
                    return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                  | "parametric" =>
                    if (count = (1 : Int)) then
                      let t'973 := (0 : Int)
                      let t'974 := Rs.idx axes t'973
                      axes := axes.eraseIdxIfInBounds t'973.toNat
                      return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'974 } : (Gen.iso19111.niche.ParametricCS α))
                    else
                      match t'6 with
                      | "TemporalDateTime" =>
                        if (count = (1 : Int)) then
                          let t'976 := (0 : Int)
                          let t'977 := Rs.idx axes t'976
                          axes := axes.eraseIdxIfInBounds t'976.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'977 Gen.iso19111.niche.TemporalCsKind.DateTime
                        else
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'979 := (0 : Int)
                              let t'980 := Rs.idx axes t'979
                              axes := axes.eraseIdxIfInBounds t'979.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'980 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'982 := (0 : Int)
                                  let t'983 := Rs.idx axes t'982
                                  axes := axes.eraseIdxIfInBounds t'982.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'983 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'991 := (0 : Int)
                                let t'992 := Rs.idx axes t'991
                                axes := axes.eraseIdxIfInBounds t'991.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'992 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'1000 := (0 : Int)
                            let t'1001 := Rs.idx axes t'1000
                            axes := axes.eraseIdxIfInBounds t'1000.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1001 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1003 := (0 : Int)
                                let t'1004 := Rs.idx axes t'1003
                                axes := axes.eraseIdxIfInBounds t'1003.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1004 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1012 := (0 : Int)
                              let t'1013 := Rs.idx axes t'1012
                              axes := axes.eraseIdxIfInBounds t'1012.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1013 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'1021 := (0 : Int)
                        let t'1022 := Rs.idx axes t'1021
                        axes := axes.eraseIdxIfInBounds t'1021.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1022 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'1024 := (0 : Int)
                            let t'1025 := Rs.idx axes t'1024
                            axes := axes.eraseIdxIfInBounds t'1024.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1025 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1027 := (0 : Int)
                                let t'1028 := Rs.idx axes t'1027
                                axes := axes.eraseIdxIfInBounds t'1027.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1028 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1036 := (0 : Int)
                              let t'1037 := Rs.idx axes t'1036
                              axes := axes.eraseIdxIfInBounds t'1036.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1037 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'1045 := (0 : Int)
                          let t'1046 := Rs.idx axes t'1045
                          axes := axes.eraseIdxIfInBounds t'1045.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1046 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1048 := (0 : Int)
                              let t'1049 := Rs.idx axes t'1048
                              axes := axes.eraseIdxIfInBounds t'1048.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1049 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1057 := (0 : Int)
                            let t'1058 := Rs.idx axes t'1057
                            axes := axes.eraseIdxIfInBounds t'1057.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1058 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                match t'6 with
                | "ordinal" =>
                  return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                | "parametric" =>
                  if (count = (1 : Int)) then
                    let t'1067 := (0 : Int)
                    let t'1068 := Rs.idx axes t'1067
                    axes := axes.eraseIdxIfInBounds t'1067.toNat
                    return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'1068 } : (Gen.iso19111.niche.ParametricCS α))
                  else
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'1070 := (0 : Int)
                        let t'1071 := Rs.idx axes t'1070
                        axes := axes.eraseIdxIfInBounds t'1070.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1071 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'1073 := (0 : Int)
                            let t'1074 := Rs.idx axes t'1073
                            axes := axes.eraseIdxIfInBounds t'1073.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1074 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1076 := (0 : Int)
                                let t'1077 := Rs.idx axes t'1076
                                axes := axes.eraseIdxIfInBounds t'1076.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1077 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1085 := (0 : Int)
                              let t'1086 := Rs.idx axes t'1085
                              axes := axes.eraseIdxIfInBounds t'1085.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1086 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'1094 := (0 : Int)
                          let t'1095 := Rs.idx axes t'1094
                          axes := axes.eraseIdxIfInBounds t'1094.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1095 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1097 := (0 : Int)
                              let t'1098 := Rs.idx axes t'1097
                              axes := axes.eraseIdxIfInBounds t'1097.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1098 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1106 := (0 : Int)
                            let t'1107 := Rs.idx axes t'1106
                            axes := axes.eraseIdxIfInBounds t'1106.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1107 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalDateTime" =>
                    if (count = (1 : Int)) then
                      let t'1115 := (0 : Int)
                      let t'1116 := Rs.idx axes t'1115
                      axes := axes.eraseIdxIfInBounds t'1115.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1116 Gen.iso19111.niche.TemporalCsKind.DateTime
                    else
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'1118 := (0 : Int)
                          let t'1119 := Rs.idx axes t'1118
                          axes := axes.eraseIdxIfInBounds t'1118.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1119 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1121 := (0 : Int)
                              let t'1122 := Rs.idx axes t'1121
                              axes := axes.eraseIdxIfInBounds t'1121.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1122 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1130 := (0 : Int)
                            let t'1131 := Rs.idx axes t'1130
                            axes := axes.eraseIdxIfInBounds t'1130.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1131 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'1139 := (0 : Int)
                        let t'1140 := Rs.idx axes t'1139
                        axes := axes.eraseIdxIfInBounds t'1139.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1140 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1142 := (0 : Int)
                            let t'1143 := Rs.idx axes t'1142
                            axes := axes.eraseIdxIfInBounds t'1142.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1143 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'1151 := (0 : Int)
                          let t'1152 := Rs.idx axes t'1151
                          axes := axes.eraseIdxIfInBounds t'1151.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1152 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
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
              | "affine" =>
                if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                  let t'1161 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
                  return Gen.iso19111.model.CoordinateSystem.Affine t'1161
                else
                  match t'6 with
                  | "ordinal" =>
                    return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                  | "parametric" =>
                    if (count = (1 : Int)) then
                      let t'1164 := (0 : Int)
                      let t'1165 := Rs.idx axes t'1164
                      axes := axes.eraseIdxIfInBounds t'1164.toNat
                      return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'1165 } : (Gen.iso19111.niche.ParametricCS α))
                    else
                      match t'6 with
                      | "TemporalDateTime" =>
                        if (count = (1 : Int)) then
                          let t'1167 := (0 : Int)
                          let t'1168 := Rs.idx axes t'1167
                          axes := axes.eraseIdxIfInBounds t'1167.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1168 Gen.iso19111.niche.TemporalCsKind.DateTime
                        else
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'1170 := (0 : Int)
                              let t'1171 := Rs.idx axes t'1170
                              axes := axes.eraseIdxIfInBounds t'1170.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1171 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'1173 := (0 : Int)
                                  let t'1174 := Rs.idx axes t'1173
                                  axes := axes.eraseIdxIfInBounds t'1173.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1174 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1182 := (0 : Int)
                                let t'1183 := Rs.idx axes t'1182
                                axes := axes.eraseIdxIfInBounds t'1182.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1183 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'1191 := (0 : Int)
                            let t'1192 := Rs.idx axes t'1191
                            axes := axes.eraseIdxIfInBounds t'1191.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1192 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1194 := (0 : Int)
                                let t'1195 := Rs.idx axes t'1194
                                axes := axes.eraseIdxIfInBounds t'1194.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1195 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1203 := (0 : Int)
                              let t'1204 := Rs.idx axes t'1203
                              axes := axes.eraseIdxIfInBounds t'1203.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1204 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'1212 := (0 : Int)
                        let t'1213 := Rs.idx axes t'1212
                        axes := axes.eraseIdxIfInBounds t'1212.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1213 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'1215 := (0 : Int)
                            let t'1216 := Rs.idx axes t'1215
                            axes := axes.eraseIdxIfInBounds t'1215.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1216 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1218 := (0 : Int)
                                let t'1219 := Rs.idx axes t'1218
                                axes := axes.eraseIdxIfInBounds t'1218.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1219 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1227 := (0 : Int)
                              let t'1228 := Rs.idx axes t'1227
                              axes := axes.eraseIdxIfInBounds t'1227.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1228 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'1236 := (0 : Int)
                          let t'1237 := Rs.idx axes t'1236
                          axes := axes.eraseIdxIfInBounds t'1236.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1237 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1239 := (0 : Int)
                              let t'1240 := Rs.idx axes t'1239
                              axes := axes.eraseIdxIfInBounds t'1239.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1240 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1248 := (0 : Int)
                            let t'1249 := Rs.idx axes t'1248
                            axes := axes.eraseIdxIfInBounds t'1248.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1249 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                match t'6 with
                | "ordinal" =>
                  return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                | "parametric" =>
                  if (count = (1 : Int)) then
                    let t'1258 := (0 : Int)
                    let t'1259 := Rs.idx axes t'1258
                    axes := axes.eraseIdxIfInBounds t'1258.toNat
                    return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'1259 } : (Gen.iso19111.niche.ParametricCS α))
                  else
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'1261 := (0 : Int)
                        let t'1262 := Rs.idx axes t'1261
                        axes := axes.eraseIdxIfInBounds t'1261.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1262 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'1264 := (0 : Int)
                            let t'1265 := Rs.idx axes t'1264
                            axes := axes.eraseIdxIfInBounds t'1264.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1265 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1267 := (0 : Int)
                                let t'1268 := Rs.idx axes t'1267
                                axes := axes.eraseIdxIfInBounds t'1267.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1268 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1276 := (0 : Int)
                              let t'1277 := Rs.idx axes t'1276
                              axes := axes.eraseIdxIfInBounds t'1276.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1277 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'1285 := (0 : Int)
                          let t'1286 := Rs.idx axes t'1285
                          axes := axes.eraseIdxIfInBounds t'1285.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1286 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1288 := (0 : Int)
                              let t'1289 := Rs.idx axes t'1288
                              axes := axes.eraseIdxIfInBounds t'1288.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1289 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1297 := (0 : Int)
                            let t'1298 := Rs.idx axes t'1297
                            axes := axes.eraseIdxIfInBounds t'1297.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1298 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalDateTime" =>
                    if (count = (1 : Int)) then
                      let t'1306 := (0 : Int)
                      let t'1307 := Rs.idx axes t'1306
                      axes := axes.eraseIdxIfInBounds t'1306.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1307 Gen.iso19111.niche.TemporalCsKind.DateTime
                    else
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'1309 := (0 : Int)
                          let t'1310 := Rs.idx axes t'1309
                          axes := axes.eraseIdxIfInBounds t'1309.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1310 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1312 := (0 : Int)
                              let t'1313 := Rs.idx axes t'1312
                              axes := axes.eraseIdxIfInBounds t'1312.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1313 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1321 := (0 : Int)
                            let t'1322 := Rs.idx axes t'1321
                            axes := axes.eraseIdxIfInBounds t'1321.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1322 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'1330 := (0 : Int)
                        let t'1331 := Rs.idx axes t'1330
                        axes := axes.eraseIdxIfInBounds t'1330.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1331 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1333 := (0 : Int)
                            let t'1334 := Rs.idx axes t'1333
                            axes := axes.eraseIdxIfInBounds t'1333.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1334 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'1342 := (0 : Int)
                          let t'1343 := Rs.idx axes t'1342
                          axes := axes.eraseIdxIfInBounds t'1342.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1343 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
          | _ =>
            match t'6 with
            | "affine" =>
              if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                let t'1351 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
                return Gen.iso19111.model.CoordinateSystem.Affine t'1351
              else
                match t'6 with
                | "ordinal" =>
                  return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                | "parametric" =>
                  if (count = (1 : Int)) then
                    let t'1354 := (0 : Int)
                    let t'1355 := Rs.idx axes t'1354
                    axes := axes.eraseIdxIfInBounds t'1354.toNat
                    return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'1355 } : (Gen.iso19111.niche.ParametricCS α))
                  else
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'1357 := (0 : Int)
                        let t'1358 := Rs.idx axes t'1357
                        axes := axes.eraseIdxIfInBounds t'1357.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1358 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'1360 := (0 : Int)
                            let t'1361 := Rs.idx axes t'1360
                            axes := axes.eraseIdxIfInBounds t'1360.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1361 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1363 := (0 : Int)
                                let t'1364 := Rs.idx axes t'1363
                                axes := axes.eraseIdxIfInBounds t'1363.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1364 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1372 := (0 : Int)
                              let t'1373 := Rs.idx axes t'1372
                              axes := axes.eraseIdxIfInBounds t'1372.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1373 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'1381 := (0 : Int)
                          let t'1382 := Rs.idx axes t'1381
                          axes := axes.eraseIdxIfInBounds t'1381.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1382 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1384 := (0 : Int)
                              let t'1385 := Rs.idx axes t'1384
                              axes := axes.eraseIdxIfInBounds t'1384.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1385 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1393 := (0 : Int)
                            let t'1394 := Rs.idx axes t'1393
                            axes := axes.eraseIdxIfInBounds t'1393.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1394 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalDateTime" =>
                    if (count = (1 : Int)) then
                      let t'1402 := (0 : Int)
                      let t'1403 := Rs.idx axes t'1402
                      axes := axes.eraseIdxIfInBounds t'1402.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1403 Gen.iso19111.niche.TemporalCsKind.DateTime
                    else
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'1405 := (0 : Int)
                          let t'1406 := Rs.idx axes t'1405
                          axes := axes.eraseIdxIfInBounds t'1405.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1406 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1408 := (0 : Int)
                              let t'1409 := Rs.idx axes t'1408
                              axes := axes.eraseIdxIfInBounds t'1408.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1409 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1417 := (0 : Int)
                            let t'1418 := Rs.idx axes t'1417
                            axes := axes.eraseIdxIfInBounds t'1417.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1418 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'1426 := (0 : Int)
                        let t'1427 := Rs.idx axes t'1426
                        axes := axes.eraseIdxIfInBounds t'1426.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1427 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1429 := (0 : Int)
                            let t'1430 := Rs.idx axes t'1429
                            axes := axes.eraseIdxIfInBounds t'1429.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1430 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'1438 := (0 : Int)
                          let t'1439 := Rs.idx axes t'1438
                          axes := axes.eraseIdxIfInBounds t'1438.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1439 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | _ =>
              match t'6 with
              | "ordinal" =>
                return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
              | "parametric" =>
                if (count = (1 : Int)) then
                  let t'1448 := (0 : Int)
                  let t'1449 := Rs.idx axes t'1448
                  axes := axes.eraseIdxIfInBounds t'1448.toNat
                  return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'1449 } : (Gen.iso19111.niche.ParametricCS α))
                else
                  match t'6 with
                  | "TemporalDateTime" =>
                    if (count = (1 : Int)) then
                      let t'1451 := (0 : Int)
                      let t'1452 := Rs.idx axes t'1451
                      axes := axes.eraseIdxIfInBounds t'1451.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1452 Gen.iso19111.niche.TemporalCsKind.DateTime
                    else
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'1454 := (0 : Int)
                          let t'1455 := Rs.idx axes t'1454
                          axes := axes.eraseIdxIfInBounds t'1454.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1455 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1457 := (0 : Int)
                              let t'1458 := Rs.idx axes t'1457
                              axes := axes.eraseIdxIfInBounds t'1457.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1458 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1466 := (0 : Int)
                            let t'1467 := Rs.idx axes t'1466
                            axes := axes.eraseIdxIfInBounds t'1466.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1467 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'1475 := (0 : Int)
                        let t'1476 := Rs.idx axes t'1475
                        axes := axes.eraseIdxIfInBounds t'1475.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1476 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1478 := (0 : Int)
                            let t'1479 := Rs.idx axes t'1478
                            axes := axes.eraseIdxIfInBounds t'1478.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1479 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'1487 := (0 : Int)
                          let t'1488 := Rs.idx axes t'1487
                          axes := axes.eraseIdxIfInBounds t'1487.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1488 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                match t'6 with
                | "TemporalDateTime" =>
                  if (count = (1 : Int)) then
                    let t'1496 := (0 : Int)
                    let t'1497 := Rs.idx axes t'1496
                    axes := axes.eraseIdxIfInBounds t'1496.toNat
                    return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1497 Gen.iso19111.niche.TemporalCsKind.DateTime
                  else
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'1499 := (0 : Int)
                        let t'1500 := Rs.idx axes t'1499
                        axes := axes.eraseIdxIfInBounds t'1499.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1500 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1502 := (0 : Int)
                            let t'1503 := Rs.idx axes t'1502
                            axes := axes.eraseIdxIfInBounds t'1502.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1503 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'1511 := (0 : Int)
                          let t'1512 := Rs.idx axes t'1511
                          axes := axes.eraseIdxIfInBounds t'1511.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1512 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalCount" =>
                    if (count = (1 : Int)) then
                      let t'1520 := (0 : Int)
                      let t'1521 := Rs.idx axes t'1520
                      axes := axes.eraseIdxIfInBounds t'1520.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1521 Gen.iso19111.niche.TemporalCsKind.Count
                    else
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'1523 := (0 : Int)
                          let t'1524 := Rs.idx axes t'1523
                          axes := axes.eraseIdxIfInBounds t'1523.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1524 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalMeasure" =>
                      if (count = (1 : Int)) then
                        let t'1532 := (0 : Int)
                        let t'1533 := Rs.idx axes t'1532
                        axes := axes.eraseIdxIfInBounds t'1532.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1533 Gen.iso19111.niche.TemporalCsKind.Measure
                      else
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
  | _ =>
    match t'6 with
    | "Cartesian" =>
      if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
        let t'1541 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
        return Gen.iso19111.model.CoordinateSystem.Cartesian t'1541
      else
        match t'6 with
        | "vertical" =>
          if (count = (1 : Int)) then
            let t'1543 := (0 : Int)
            let t'1544 := Rs.idx axes t'1543
            axes := axes.eraseIdxIfInBounds t'1543.toNat
            return Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'1544 } : (Gen.iso19111.model.VerticalCS α))
          else
            match t'6 with
            | "spherical" =>
              if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                return Gen.iso19111.model.CoordinateSystem.Spherical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.SphericalCS α))
              else
                match t'6 with
                | "affine" =>
                  if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                    let t'1547 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
                    return Gen.iso19111.model.CoordinateSystem.Affine t'1547
                  else
                    match t'6 with
                    | "ordinal" =>
                      return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                    | "parametric" =>
                      if (count = (1 : Int)) then
                        let t'1550 := (0 : Int)
                        let t'1551 := Rs.idx axes t'1550
                        axes := axes.eraseIdxIfInBounds t'1550.toNat
                        return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'1551 } : (Gen.iso19111.niche.ParametricCS α))
                      else
                        match t'6 with
                        | "TemporalDateTime" =>
                          if (count = (1 : Int)) then
                            let t'1553 := (0 : Int)
                            let t'1554 := Rs.idx axes t'1553
                            axes := axes.eraseIdxIfInBounds t'1553.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1554 Gen.iso19111.niche.TemporalCsKind.DateTime
                          else
                            match t'6 with
                            | "TemporalCount" =>
                              if (count = (1 : Int)) then
                                let t'1556 := (0 : Int)
                                let t'1557 := Rs.idx axes t'1556
                                axes := axes.eraseIdxIfInBounds t'1556.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1557 Gen.iso19111.niche.TemporalCsKind.Count
                              else
                                match t'6 with
                                | "TemporalMeasure" =>
                                  if (count = (1 : Int)) then
                                    let t'1559 := (0 : Int)
                                    let t'1560 := Rs.idx axes t'1559
                                    axes := axes.eraseIdxIfInBounds t'1559.toNat
                                    return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1560 Gen.iso19111.niche.TemporalCsKind.Measure
                                  else
                                    match t'6 with
                                    | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                    | _ =>
                                      ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'1568 := (0 : Int)
                                  let t'1569 := Rs.idx axes t'1568
                                  axes := axes.eraseIdxIfInBounds t'1568.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1569 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'1577 := (0 : Int)
                              let t'1578 := Rs.idx axes t'1577
                              axes := axes.eraseIdxIfInBounds t'1577.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1578 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'1580 := (0 : Int)
                                  let t'1581 := Rs.idx axes t'1580
                                  axes := axes.eraseIdxIfInBounds t'1580.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1581 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1589 := (0 : Int)
                                let t'1590 := Rs.idx axes t'1589
                                axes := axes.eraseIdxIfInBounds t'1589.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1590 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalDateTime" =>
                        if (count = (1 : Int)) then
                          let t'1598 := (0 : Int)
                          let t'1599 := Rs.idx axes t'1598
                          axes := axes.eraseIdxIfInBounds t'1598.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1599 Gen.iso19111.niche.TemporalCsKind.DateTime
                        else
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'1601 := (0 : Int)
                              let t'1602 := Rs.idx axes t'1601
                              axes := axes.eraseIdxIfInBounds t'1601.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1602 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'1604 := (0 : Int)
                                  let t'1605 := Rs.idx axes t'1604
                                  axes := axes.eraseIdxIfInBounds t'1604.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1605 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1613 := (0 : Int)
                                let t'1614 := Rs.idx axes t'1613
                                axes := axes.eraseIdxIfInBounds t'1613.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1614 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'1622 := (0 : Int)
                            let t'1623 := Rs.idx axes t'1622
                            axes := axes.eraseIdxIfInBounds t'1622.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1623 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1625 := (0 : Int)
                                let t'1626 := Rs.idx axes t'1625
                                axes := axes.eraseIdxIfInBounds t'1625.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1626 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1634 := (0 : Int)
                              let t'1635 := Rs.idx axes t'1634
                              axes := axes.eraseIdxIfInBounds t'1634.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1635 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "ordinal" =>
                    return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                  | "parametric" =>
                    if (count = (1 : Int)) then
                      let t'1644 := (0 : Int)
                      let t'1645 := Rs.idx axes t'1644
                      axes := axes.eraseIdxIfInBounds t'1644.toNat
                      return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'1645 } : (Gen.iso19111.niche.ParametricCS α))
                    else
                      match t'6 with
                      | "TemporalDateTime" =>
                        if (count = (1 : Int)) then
                          let t'1647 := (0 : Int)
                          let t'1648 := Rs.idx axes t'1647
                          axes := axes.eraseIdxIfInBounds t'1647.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1648 Gen.iso19111.niche.TemporalCsKind.DateTime
                        else
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'1650 := (0 : Int)
                              let t'1651 := Rs.idx axes t'1650
                              axes := axes.eraseIdxIfInBounds t'1650.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1651 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'1653 := (0 : Int)
                                  let t'1654 := Rs.idx axes t'1653
                                  axes := axes.eraseIdxIfInBounds t'1653.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1654 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1662 := (0 : Int)
                                let t'1663 := Rs.idx axes t'1662
                                axes := axes.eraseIdxIfInBounds t'1662.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1663 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'1671 := (0 : Int)
                            let t'1672 := Rs.idx axes t'1671
                            axes := axes.eraseIdxIfInBounds t'1671.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1672 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1674 := (0 : Int)
                                let t'1675 := Rs.idx axes t'1674
                                axes := axes.eraseIdxIfInBounds t'1674.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1675 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1683 := (0 : Int)
                              let t'1684 := Rs.idx axes t'1683
                              axes := axes.eraseIdxIfInBounds t'1683.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1684 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'1692 := (0 : Int)
                        let t'1693 := Rs.idx axes t'1692
                        axes := axes.eraseIdxIfInBounds t'1692.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1693 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'1695 := (0 : Int)
                            let t'1696 := Rs.idx axes t'1695
                            axes := axes.eraseIdxIfInBounds t'1695.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1696 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1698 := (0 : Int)
                                let t'1699 := Rs.idx axes t'1698
                                axes := axes.eraseIdxIfInBounds t'1698.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1699 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1707 := (0 : Int)
                              let t'1708 := Rs.idx axes t'1707
                              axes := axes.eraseIdxIfInBounds t'1707.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1708 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'1716 := (0 : Int)
                          let t'1717 := Rs.idx axes t'1716
                          axes := axes.eraseIdxIfInBounds t'1716.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1717 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1719 := (0 : Int)
                              let t'1720 := Rs.idx axes t'1719
                              axes := axes.eraseIdxIfInBounds t'1719.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1720 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1728 := (0 : Int)
                            let t'1729 := Rs.idx axes t'1728
                            axes := axes.eraseIdxIfInBounds t'1728.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1729 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | _ =>
              match t'6 with
              | "affine" =>
                if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                  let t'1737 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
                  return Gen.iso19111.model.CoordinateSystem.Affine t'1737
                else
                  match t'6 with
                  | "ordinal" =>
                    return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                  | "parametric" =>
                    if (count = (1 : Int)) then
                      let t'1740 := (0 : Int)
                      let t'1741 := Rs.idx axes t'1740
                      axes := axes.eraseIdxIfInBounds t'1740.toNat
                      return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'1741 } : (Gen.iso19111.niche.ParametricCS α))
                    else
                      match t'6 with
                      | "TemporalDateTime" =>
                        if (count = (1 : Int)) then
                          let t'1743 := (0 : Int)
                          let t'1744 := Rs.idx axes t'1743
                          axes := axes.eraseIdxIfInBounds t'1743.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1744 Gen.iso19111.niche.TemporalCsKind.DateTime
                        else
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'1746 := (0 : Int)
                              let t'1747 := Rs.idx axes t'1746
                              axes := axes.eraseIdxIfInBounds t'1746.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1747 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'1749 := (0 : Int)
                                  let t'1750 := Rs.idx axes t'1749
                                  axes := axes.eraseIdxIfInBounds t'1749.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1750 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1758 := (0 : Int)
                                let t'1759 := Rs.idx axes t'1758
                                axes := axes.eraseIdxIfInBounds t'1758.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1759 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'1767 := (0 : Int)
                            let t'1768 := Rs.idx axes t'1767
                            axes := axes.eraseIdxIfInBounds t'1767.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1768 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1770 := (0 : Int)
                                let t'1771 := Rs.idx axes t'1770
                                axes := axes.eraseIdxIfInBounds t'1770.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1771 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1779 := (0 : Int)
                              let t'1780 := Rs.idx axes t'1779
                              axes := axes.eraseIdxIfInBounds t'1779.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1780 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'1788 := (0 : Int)
                        let t'1789 := Rs.idx axes t'1788
                        axes := axes.eraseIdxIfInBounds t'1788.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1789 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'1791 := (0 : Int)
                            let t'1792 := Rs.idx axes t'1791
                            axes := axes.eraseIdxIfInBounds t'1791.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1792 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1794 := (0 : Int)
                                let t'1795 := Rs.idx axes t'1794
                                axes := axes.eraseIdxIfInBounds t'1794.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1795 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1803 := (0 : Int)
                              let t'1804 := Rs.idx axes t'1803
                              axes := axes.eraseIdxIfInBounds t'1803.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1804 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'1812 := (0 : Int)
                          let t'1813 := Rs.idx axes t'1812
                          axes := axes.eraseIdxIfInBounds t'1812.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1813 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1815 := (0 : Int)
                              let t'1816 := Rs.idx axes t'1815
                              axes := axes.eraseIdxIfInBounds t'1815.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1816 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1824 := (0 : Int)
                            let t'1825 := Rs.idx axes t'1824
                            axes := axes.eraseIdxIfInBounds t'1824.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1825 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                match t'6 with
                | "ordinal" =>
                  return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                | "parametric" =>
                  if (count = (1 : Int)) then
                    let t'1834 := (0 : Int)
                    let t'1835 := Rs.idx axes t'1834
                    axes := axes.eraseIdxIfInBounds t'1834.toNat
                    return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'1835 } : (Gen.iso19111.niche.ParametricCS α))
                  else
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'1837 := (0 : Int)
                        let t'1838 := Rs.idx axes t'1837
                        axes := axes.eraseIdxIfInBounds t'1837.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1838 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'1840 := (0 : Int)
                            let t'1841 := Rs.idx axes t'1840
                            axes := axes.eraseIdxIfInBounds t'1840.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1841 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1843 := (0 : Int)
                                let t'1844 := Rs.idx axes t'1843
                                axes := axes.eraseIdxIfInBounds t'1843.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1844 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1852 := (0 : Int)
                              let t'1853 := Rs.idx axes t'1852
                              axes := axes.eraseIdxIfInBounds t'1852.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1853 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'1861 := (0 : Int)
                          let t'1862 := Rs.idx axes t'1861
                          axes := axes.eraseIdxIfInBounds t'1861.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1862 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1864 := (0 : Int)
                              let t'1865 := Rs.idx axes t'1864
                              axes := axes.eraseIdxIfInBounds t'1864.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1865 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1873 := (0 : Int)
                            let t'1874 := Rs.idx axes t'1873
                            axes := axes.eraseIdxIfInBounds t'1873.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1874 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalDateTime" =>
                    if (count = (1 : Int)) then
                      let t'1882 := (0 : Int)
                      let t'1883 := Rs.idx axes t'1882
                      axes := axes.eraseIdxIfInBounds t'1882.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1883 Gen.iso19111.niche.TemporalCsKind.DateTime
                    else
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'1885 := (0 : Int)
                          let t'1886 := Rs.idx axes t'1885
                          axes := axes.eraseIdxIfInBounds t'1885.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1886 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1888 := (0 : Int)
                              let t'1889 := Rs.idx axes t'1888
                              axes := axes.eraseIdxIfInBounds t'1888.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1889 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1897 := (0 : Int)
                            let t'1898 := Rs.idx axes t'1897
                            axes := axes.eraseIdxIfInBounds t'1897.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1898 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'1906 := (0 : Int)
                        let t'1907 := Rs.idx axes t'1906
                        axes := axes.eraseIdxIfInBounds t'1906.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1907 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'1909 := (0 : Int)
                            let t'1910 := Rs.idx axes t'1909
                            axes := axes.eraseIdxIfInBounds t'1909.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1910 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'1918 := (0 : Int)
                          let t'1919 := Rs.idx axes t'1918
                          axes := axes.eraseIdxIfInBounds t'1918.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1919 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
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
              | "affine" =>
                if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                  let t'1928 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
                  return Gen.iso19111.model.CoordinateSystem.Affine t'1928
                else
                  match t'6 with
                  | "ordinal" =>
                    return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                  | "parametric" =>
                    if (count = (1 : Int)) then
                      let t'1931 := (0 : Int)
                      let t'1932 := Rs.idx axes t'1931
                      axes := axes.eraseIdxIfInBounds t'1931.toNat
                      return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'1932 } : (Gen.iso19111.niche.ParametricCS α))
                    else
                      match t'6 with
                      | "TemporalDateTime" =>
                        if (count = (1 : Int)) then
                          let t'1934 := (0 : Int)
                          let t'1935 := Rs.idx axes t'1934
                          axes := axes.eraseIdxIfInBounds t'1934.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1935 Gen.iso19111.niche.TemporalCsKind.DateTime
                        else
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'1937 := (0 : Int)
                              let t'1938 := Rs.idx axes t'1937
                              axes := axes.eraseIdxIfInBounds t'1937.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1938 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'1940 := (0 : Int)
                                  let t'1941 := Rs.idx axes t'1940
                                  axes := axes.eraseIdxIfInBounds t'1940.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1941 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1949 := (0 : Int)
                                let t'1950 := Rs.idx axes t'1949
                                axes := axes.eraseIdxIfInBounds t'1949.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1950 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'1958 := (0 : Int)
                            let t'1959 := Rs.idx axes t'1958
                            axes := axes.eraseIdxIfInBounds t'1958.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1959 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1961 := (0 : Int)
                                let t'1962 := Rs.idx axes t'1961
                                axes := axes.eraseIdxIfInBounds t'1961.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1962 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1970 := (0 : Int)
                              let t'1971 := Rs.idx axes t'1970
                              axes := axes.eraseIdxIfInBounds t'1970.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1971 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'1979 := (0 : Int)
                        let t'1980 := Rs.idx axes t'1979
                        axes := axes.eraseIdxIfInBounds t'1979.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1980 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'1982 := (0 : Int)
                            let t'1983 := Rs.idx axes t'1982
                            axes := axes.eraseIdxIfInBounds t'1982.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1983 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'1985 := (0 : Int)
                                let t'1986 := Rs.idx axes t'1985
                                axes := axes.eraseIdxIfInBounds t'1985.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1986 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'1994 := (0 : Int)
                              let t'1995 := Rs.idx axes t'1994
                              axes := axes.eraseIdxIfInBounds t'1994.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'1995 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'2003 := (0 : Int)
                          let t'2004 := Rs.idx axes t'2003
                          axes := axes.eraseIdxIfInBounds t'2003.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2004 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2006 := (0 : Int)
                              let t'2007 := Rs.idx axes t'2006
                              axes := axes.eraseIdxIfInBounds t'2006.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2007 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2015 := (0 : Int)
                            let t'2016 := Rs.idx axes t'2015
                            axes := axes.eraseIdxIfInBounds t'2015.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2016 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                match t'6 with
                | "ordinal" =>
                  return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                | "parametric" =>
                  if (count = (1 : Int)) then
                    let t'2025 := (0 : Int)
                    let t'2026 := Rs.idx axes t'2025
                    axes := axes.eraseIdxIfInBounds t'2025.toNat
                    return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'2026 } : (Gen.iso19111.niche.ParametricCS α))
                  else
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'2028 := (0 : Int)
                        let t'2029 := Rs.idx axes t'2028
                        axes := axes.eraseIdxIfInBounds t'2028.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2029 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'2031 := (0 : Int)
                            let t'2032 := Rs.idx axes t'2031
                            axes := axes.eraseIdxIfInBounds t'2031.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2032 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'2034 := (0 : Int)
                                let t'2035 := Rs.idx axes t'2034
                                axes := axes.eraseIdxIfInBounds t'2034.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2035 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2043 := (0 : Int)
                              let t'2044 := Rs.idx axes t'2043
                              axes := axes.eraseIdxIfInBounds t'2043.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2044 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'2052 := (0 : Int)
                          let t'2053 := Rs.idx axes t'2052
                          axes := axes.eraseIdxIfInBounds t'2052.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2053 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2055 := (0 : Int)
                              let t'2056 := Rs.idx axes t'2055
                              axes := axes.eraseIdxIfInBounds t'2055.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2056 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2064 := (0 : Int)
                            let t'2065 := Rs.idx axes t'2064
                            axes := axes.eraseIdxIfInBounds t'2064.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2065 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalDateTime" =>
                    if (count = (1 : Int)) then
                      let t'2073 := (0 : Int)
                      let t'2074 := Rs.idx axes t'2073
                      axes := axes.eraseIdxIfInBounds t'2073.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2074 Gen.iso19111.niche.TemporalCsKind.DateTime
                    else
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'2076 := (0 : Int)
                          let t'2077 := Rs.idx axes t'2076
                          axes := axes.eraseIdxIfInBounds t'2076.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2077 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2079 := (0 : Int)
                              let t'2080 := Rs.idx axes t'2079
                              axes := axes.eraseIdxIfInBounds t'2079.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2080 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2088 := (0 : Int)
                            let t'2089 := Rs.idx axes t'2088
                            axes := axes.eraseIdxIfInBounds t'2088.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2089 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'2097 := (0 : Int)
                        let t'2098 := Rs.idx axes t'2097
                        axes := axes.eraseIdxIfInBounds t'2097.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2098 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2100 := (0 : Int)
                            let t'2101 := Rs.idx axes t'2100
                            axes := axes.eraseIdxIfInBounds t'2100.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2101 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2109 := (0 : Int)
                          let t'2110 := Rs.idx axes t'2109
                          axes := axes.eraseIdxIfInBounds t'2109.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2110 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
          | _ =>
            match t'6 with
            | "affine" =>
              if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                let t'2118 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
                return Gen.iso19111.model.CoordinateSystem.Affine t'2118
              else
                match t'6 with
                | "ordinal" =>
                  return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                | "parametric" =>
                  if (count = (1 : Int)) then
                    let t'2121 := (0 : Int)
                    let t'2122 := Rs.idx axes t'2121
                    axes := axes.eraseIdxIfInBounds t'2121.toNat
                    return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'2122 } : (Gen.iso19111.niche.ParametricCS α))
                  else
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'2124 := (0 : Int)
                        let t'2125 := Rs.idx axes t'2124
                        axes := axes.eraseIdxIfInBounds t'2124.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2125 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'2127 := (0 : Int)
                            let t'2128 := Rs.idx axes t'2127
                            axes := axes.eraseIdxIfInBounds t'2127.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2128 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'2130 := (0 : Int)
                                let t'2131 := Rs.idx axes t'2130
                                axes := axes.eraseIdxIfInBounds t'2130.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2131 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2139 := (0 : Int)
                              let t'2140 := Rs.idx axes t'2139
                              axes := axes.eraseIdxIfInBounds t'2139.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2140 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'2148 := (0 : Int)
                          let t'2149 := Rs.idx axes t'2148
                          axes := axes.eraseIdxIfInBounds t'2148.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2149 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2151 := (0 : Int)
                              let t'2152 := Rs.idx axes t'2151
                              axes := axes.eraseIdxIfInBounds t'2151.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2152 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2160 := (0 : Int)
                            let t'2161 := Rs.idx axes t'2160
                            axes := axes.eraseIdxIfInBounds t'2160.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2161 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalDateTime" =>
                    if (count = (1 : Int)) then
                      let t'2169 := (0 : Int)
                      let t'2170 := Rs.idx axes t'2169
                      axes := axes.eraseIdxIfInBounds t'2169.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2170 Gen.iso19111.niche.TemporalCsKind.DateTime
                    else
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'2172 := (0 : Int)
                          let t'2173 := Rs.idx axes t'2172
                          axes := axes.eraseIdxIfInBounds t'2172.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2173 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2175 := (0 : Int)
                              let t'2176 := Rs.idx axes t'2175
                              axes := axes.eraseIdxIfInBounds t'2175.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2176 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2184 := (0 : Int)
                            let t'2185 := Rs.idx axes t'2184
                            axes := axes.eraseIdxIfInBounds t'2184.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2185 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'2193 := (0 : Int)
                        let t'2194 := Rs.idx axes t'2193
                        axes := axes.eraseIdxIfInBounds t'2193.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2194 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2196 := (0 : Int)
                            let t'2197 := Rs.idx axes t'2196
                            axes := axes.eraseIdxIfInBounds t'2196.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2197 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2205 := (0 : Int)
                          let t'2206 := Rs.idx axes t'2205
                          axes := axes.eraseIdxIfInBounds t'2205.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2206 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | _ =>
              match t'6 with
              | "ordinal" =>
                return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
              | "parametric" =>
                if (count = (1 : Int)) then
                  let t'2215 := (0 : Int)
                  let t'2216 := Rs.idx axes t'2215
                  axes := axes.eraseIdxIfInBounds t'2215.toNat
                  return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'2216 } : (Gen.iso19111.niche.ParametricCS α))
                else
                  match t'6 with
                  | "TemporalDateTime" =>
                    if (count = (1 : Int)) then
                      let t'2218 := (0 : Int)
                      let t'2219 := Rs.idx axes t'2218
                      axes := axes.eraseIdxIfInBounds t'2218.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2219 Gen.iso19111.niche.TemporalCsKind.DateTime
                    else
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'2221 := (0 : Int)
                          let t'2222 := Rs.idx axes t'2221
                          axes := axes.eraseIdxIfInBounds t'2221.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2222 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2224 := (0 : Int)
                              let t'2225 := Rs.idx axes t'2224
                              axes := axes.eraseIdxIfInBounds t'2224.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2225 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2233 := (0 : Int)
                            let t'2234 := Rs.idx axes t'2233
                            axes := axes.eraseIdxIfInBounds t'2233.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2234 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'2242 := (0 : Int)
                        let t'2243 := Rs.idx axes t'2242
                        axes := axes.eraseIdxIfInBounds t'2242.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2243 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2245 := (0 : Int)
                            let t'2246 := Rs.idx axes t'2245
                            axes := axes.eraseIdxIfInBounds t'2245.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2246 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2254 := (0 : Int)
                          let t'2255 := Rs.idx axes t'2254
                          axes := axes.eraseIdxIfInBounds t'2254.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2255 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                match t'6 with
                | "TemporalDateTime" =>
                  if (count = (1 : Int)) then
                    let t'2263 := (0 : Int)
                    let t'2264 := Rs.idx axes t'2263
                    axes := axes.eraseIdxIfInBounds t'2263.toNat
                    return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2264 Gen.iso19111.niche.TemporalCsKind.DateTime
                  else
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'2266 := (0 : Int)
                        let t'2267 := Rs.idx axes t'2266
                        axes := axes.eraseIdxIfInBounds t'2266.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2267 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2269 := (0 : Int)
                            let t'2270 := Rs.idx axes t'2269
                            axes := axes.eraseIdxIfInBounds t'2269.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2270 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2278 := (0 : Int)
                          let t'2279 := Rs.idx axes t'2278
                          axes := axes.eraseIdxIfInBounds t'2278.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2279 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalCount" =>
                    if (count = (1 : Int)) then
                      let t'2287 := (0 : Int)
                      let t'2288 := Rs.idx axes t'2287
                      axes := axes.eraseIdxIfInBounds t'2287.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2288 Gen.iso19111.niche.TemporalCsKind.Count
                    else
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2290 := (0 : Int)
                          let t'2291 := Rs.idx axes t'2290
                          axes := axes.eraseIdxIfInBounds t'2290.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2291 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalMeasure" =>
                      if (count = (1 : Int)) then
                        let t'2299 := (0 : Int)
                        let t'2300 := Rs.idx axes t'2299
                        axes := axes.eraseIdxIfInBounds t'2299.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2300 Gen.iso19111.niche.TemporalCsKind.Measure
                      else
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
    | _ =>
      match t'6 with
      | "vertical" =>
        if (count = (1 : Int)) then
          let t'2308 := (0 : Int)
          let t'2309 := Rs.idx axes t'2308
          axes := axes.eraseIdxIfInBounds t'2308.toNat
          return Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'2309 } : (Gen.iso19111.model.VerticalCS α))
        else
          match t'6 with
          | "spherical" =>
            if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
              return Gen.iso19111.model.CoordinateSystem.Spherical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.SphericalCS α))
            else
              match t'6 with
              | "affine" =>
                if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                  let t'2312 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
                  return Gen.iso19111.model.CoordinateSystem.Affine t'2312
                else
                  match t'6 with
                  | "ordinal" =>
                    return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                  | "parametric" =>
                    if (count = (1 : Int)) then
                      let t'2315 := (0 : Int)
                      let t'2316 := Rs.idx axes t'2315
                      axes := axes.eraseIdxIfInBounds t'2315.toNat
                      return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'2316 } : (Gen.iso19111.niche.ParametricCS α))
                    else
                      match t'6 with
                      | "TemporalDateTime" =>
                        if (count = (1 : Int)) then
                          let t'2318 := (0 : Int)
                          let t'2319 := Rs.idx axes t'2318
                          axes := axes.eraseIdxIfInBounds t'2318.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2319 Gen.iso19111.niche.TemporalCsKind.DateTime
                        else
                          match t'6 with
                          | "TemporalCount" =>
                            if (count = (1 : Int)) then
                              let t'2321 := (0 : Int)
                              let t'2322 := Rs.idx axes t'2321
                              axes := axes.eraseIdxIfInBounds t'2321.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2322 Gen.iso19111.niche.TemporalCsKind.Count
                            else
                              match t'6 with
                              | "TemporalMeasure" =>
                                if (count = (1 : Int)) then
                                  let t'2324 := (0 : Int)
                                  let t'2325 := Rs.idx axes t'2324
                                  axes := axes.eraseIdxIfInBounds t'2324.toNat
                                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2325 Gen.iso19111.niche.TemporalCsKind.Measure
                                else
                                  match t'6 with
                                  | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                  | _ =>
                                    ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'2333 := (0 : Int)
                                let t'2334 := Rs.idx axes t'2333
                                axes := axes.eraseIdxIfInBounds t'2333.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2334 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'2342 := (0 : Int)
                            let t'2343 := Rs.idx axes t'2342
                            axes := axes.eraseIdxIfInBounds t'2342.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2343 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'2345 := (0 : Int)
                                let t'2346 := Rs.idx axes t'2345
                                axes := axes.eraseIdxIfInBounds t'2345.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2346 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2354 := (0 : Int)
                              let t'2355 := Rs.idx axes t'2354
                              axes := axes.eraseIdxIfInBounds t'2354.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2355 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'2363 := (0 : Int)
                        let t'2364 := Rs.idx axes t'2363
                        axes := axes.eraseIdxIfInBounds t'2363.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2364 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'2366 := (0 : Int)
                            let t'2367 := Rs.idx axes t'2366
                            axes := axes.eraseIdxIfInBounds t'2366.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2367 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'2369 := (0 : Int)
                                let t'2370 := Rs.idx axes t'2369
                                axes := axes.eraseIdxIfInBounds t'2369.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2370 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2378 := (0 : Int)
                              let t'2379 := Rs.idx axes t'2378
                              axes := axes.eraseIdxIfInBounds t'2378.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2379 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'2387 := (0 : Int)
                          let t'2388 := Rs.idx axes t'2387
                          axes := axes.eraseIdxIfInBounds t'2387.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2388 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2390 := (0 : Int)
                              let t'2391 := Rs.idx axes t'2390
                              axes := axes.eraseIdxIfInBounds t'2390.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2391 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2399 := (0 : Int)
                            let t'2400 := Rs.idx axes t'2399
                            axes := axes.eraseIdxIfInBounds t'2399.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2400 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                match t'6 with
                | "ordinal" =>
                  return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                | "parametric" =>
                  if (count = (1 : Int)) then
                    let t'2409 := (0 : Int)
                    let t'2410 := Rs.idx axes t'2409
                    axes := axes.eraseIdxIfInBounds t'2409.toNat
                    return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'2410 } : (Gen.iso19111.niche.ParametricCS α))
                  else
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'2412 := (0 : Int)
                        let t'2413 := Rs.idx axes t'2412
                        axes := axes.eraseIdxIfInBounds t'2412.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2413 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'2415 := (0 : Int)
                            let t'2416 := Rs.idx axes t'2415
                            axes := axes.eraseIdxIfInBounds t'2415.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2416 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'2418 := (0 : Int)
                                let t'2419 := Rs.idx axes t'2418
                                axes := axes.eraseIdxIfInBounds t'2418.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2419 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2427 := (0 : Int)
                              let t'2428 := Rs.idx axes t'2427
                              axes := axes.eraseIdxIfInBounds t'2427.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2428 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'2436 := (0 : Int)
                          let t'2437 := Rs.idx axes t'2436
                          axes := axes.eraseIdxIfInBounds t'2436.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2437 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2439 := (0 : Int)
                              let t'2440 := Rs.idx axes t'2439
                              axes := axes.eraseIdxIfInBounds t'2439.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2440 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2448 := (0 : Int)
                            let t'2449 := Rs.idx axes t'2448
                            axes := axes.eraseIdxIfInBounds t'2448.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2449 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalDateTime" =>
                    if (count = (1 : Int)) then
                      let t'2457 := (0 : Int)
                      let t'2458 := Rs.idx axes t'2457
                      axes := axes.eraseIdxIfInBounds t'2457.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2458 Gen.iso19111.niche.TemporalCsKind.DateTime
                    else
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'2460 := (0 : Int)
                          let t'2461 := Rs.idx axes t'2460
                          axes := axes.eraseIdxIfInBounds t'2460.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2461 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2463 := (0 : Int)
                              let t'2464 := Rs.idx axes t'2463
                              axes := axes.eraseIdxIfInBounds t'2463.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2464 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2472 := (0 : Int)
                            let t'2473 := Rs.idx axes t'2472
                            axes := axes.eraseIdxIfInBounds t'2472.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2473 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'2481 := (0 : Int)
                        let t'2482 := Rs.idx axes t'2481
                        axes := axes.eraseIdxIfInBounds t'2481.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2482 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2484 := (0 : Int)
                            let t'2485 := Rs.idx axes t'2484
                            axes := axes.eraseIdxIfInBounds t'2484.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2485 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2493 := (0 : Int)
                          let t'2494 := Rs.idx axes t'2493
                          axes := axes.eraseIdxIfInBounds t'2493.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2494 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
          | _ =>
            match t'6 with
            | "affine" =>
              if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                let t'2502 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
                return Gen.iso19111.model.CoordinateSystem.Affine t'2502
              else
                match t'6 with
                | "ordinal" =>
                  return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                | "parametric" =>
                  if (count = (1 : Int)) then
                    let t'2505 := (0 : Int)
                    let t'2506 := Rs.idx axes t'2505
                    axes := axes.eraseIdxIfInBounds t'2505.toNat
                    return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'2506 } : (Gen.iso19111.niche.ParametricCS α))
                  else
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'2508 := (0 : Int)
                        let t'2509 := Rs.idx axes t'2508
                        axes := axes.eraseIdxIfInBounds t'2508.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2509 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'2511 := (0 : Int)
                            let t'2512 := Rs.idx axes t'2511
                            axes := axes.eraseIdxIfInBounds t'2511.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2512 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'2514 := (0 : Int)
                                let t'2515 := Rs.idx axes t'2514
                                axes := axes.eraseIdxIfInBounds t'2514.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2515 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2523 := (0 : Int)
                              let t'2524 := Rs.idx axes t'2523
                              axes := axes.eraseIdxIfInBounds t'2523.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2524 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'2532 := (0 : Int)
                          let t'2533 := Rs.idx axes t'2532
                          axes := axes.eraseIdxIfInBounds t'2532.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2533 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2535 := (0 : Int)
                              let t'2536 := Rs.idx axes t'2535
                              axes := axes.eraseIdxIfInBounds t'2535.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2536 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2544 := (0 : Int)
                            let t'2545 := Rs.idx axes t'2544
                            axes := axes.eraseIdxIfInBounds t'2544.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2545 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalDateTime" =>
                    if (count = (1 : Int)) then
                      let t'2553 := (0 : Int)
                      let t'2554 := Rs.idx axes t'2553
                      axes := axes.eraseIdxIfInBounds t'2553.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2554 Gen.iso19111.niche.TemporalCsKind.DateTime
                    else
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'2556 := (0 : Int)
                          let t'2557 := Rs.idx axes t'2556
                          axes := axes.eraseIdxIfInBounds t'2556.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2557 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2559 := (0 : Int)
                              let t'2560 := Rs.idx axes t'2559
                              axes := axes.eraseIdxIfInBounds t'2559.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2560 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2568 := (0 : Int)
                            let t'2569 := Rs.idx axes t'2568
                            axes := axes.eraseIdxIfInBounds t'2568.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2569 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'2577 := (0 : Int)
                        let t'2578 := Rs.idx axes t'2577
                        axes := axes.eraseIdxIfInBounds t'2577.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2578 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2580 := (0 : Int)
                            let t'2581 := Rs.idx axes t'2580
                            axes := axes.eraseIdxIfInBounds t'2580.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2581 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2589 := (0 : Int)
                          let t'2590 := Rs.idx axes t'2589
                          axes := axes.eraseIdxIfInBounds t'2589.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2590 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | _ =>
              match t'6 with
              | "ordinal" =>
                return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
              | "parametric" =>
                if (count = (1 : Int)) then
                  let t'2599 := (0 : Int)
                  let t'2600 := Rs.idx axes t'2599
                  axes := axes.eraseIdxIfInBounds t'2599.toNat
                  return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'2600 } : (Gen.iso19111.niche.ParametricCS α))
                else
                  match t'6 with
                  | "TemporalDateTime" =>
                    if (count = (1 : Int)) then
                      let t'2602 := (0 : Int)
                      let t'2603 := Rs.idx axes t'2602
                      axes := axes.eraseIdxIfInBounds t'2602.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2603 Gen.iso19111.niche.TemporalCsKind.DateTime
                    else
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'2605 := (0 : Int)
                          let t'2606 := Rs.idx axes t'2605
                          axes := axes.eraseIdxIfInBounds t'2605.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2606 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2608 := (0 : Int)
                              let t'2609 := Rs.idx axes t'2608
                              axes := axes.eraseIdxIfInBounds t'2608.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2609 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2617 := (0 : Int)
                            let t'2618 := Rs.idx axes t'2617
                            axes := axes.eraseIdxIfInBounds t'2617.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2618 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'2626 := (0 : Int)
                        let t'2627 := Rs.idx axes t'2626
                        axes := axes.eraseIdxIfInBounds t'2626.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2627 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2629 := (0 : Int)
                            let t'2630 := Rs.idx axes t'2629
                            axes := axes.eraseIdxIfInBounds t'2629.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2630 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2638 := (0 : Int)
                          let t'2639 := Rs.idx axes t'2638
                          axes := axes.eraseIdxIfInBounds t'2638.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2639 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                match t'6 with
                | "TemporalDateTime" =>
                  if (count = (1 : Int)) then
                    let t'2647 := (0 : Int)
                    let t'2648 := Rs.idx axes t'2647
                    axes := axes.eraseIdxIfInBounds t'2647.toNat
                    return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2648 Gen.iso19111.niche.TemporalCsKind.DateTime
                  else
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'2650 := (0 : Int)
                        let t'2651 := Rs.idx axes t'2650
                        axes := axes.eraseIdxIfInBounds t'2650.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2651 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2653 := (0 : Int)
                            let t'2654 := Rs.idx axes t'2653
                            axes := axes.eraseIdxIfInBounds t'2653.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2654 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2662 := (0 : Int)
                          let t'2663 := Rs.idx axes t'2662
                          axes := axes.eraseIdxIfInBounds t'2662.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2663 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalCount" =>
                    if (count = (1 : Int)) then
                      let t'2671 := (0 : Int)
                      let t'2672 := Rs.idx axes t'2671
                      axes := axes.eraseIdxIfInBounds t'2671.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2672 Gen.iso19111.niche.TemporalCsKind.Count
                    else
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2674 := (0 : Int)
                          let t'2675 := Rs.idx axes t'2674
                          axes := axes.eraseIdxIfInBounds t'2674.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2675 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalMeasure" =>
                      if (count = (1 : Int)) then
                        let t'2683 := (0 : Int)
                        let t'2684 := Rs.idx axes t'2683
                        axes := axes.eraseIdxIfInBounds t'2683.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2684 Gen.iso19111.niche.TemporalCsKind.Measure
                      else
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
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
            | "affine" =>
              if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
                let t'2693 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
                return Gen.iso19111.model.CoordinateSystem.Affine t'2693
              else
                match t'6 with
                | "ordinal" =>
                  return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                | "parametric" =>
                  if (count = (1 : Int)) then
                    let t'2696 := (0 : Int)
                    let t'2697 := Rs.idx axes t'2696
                    axes := axes.eraseIdxIfInBounds t'2696.toNat
                    return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'2697 } : (Gen.iso19111.niche.ParametricCS α))
                  else
                    match t'6 with
                    | "TemporalDateTime" =>
                      if (count = (1 : Int)) then
                        let t'2699 := (0 : Int)
                        let t'2700 := Rs.idx axes t'2699
                        axes := axes.eraseIdxIfInBounds t'2699.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2700 Gen.iso19111.niche.TemporalCsKind.DateTime
                      else
                        match t'6 with
                        | "TemporalCount" =>
                          if (count = (1 : Int)) then
                            let t'2702 := (0 : Int)
                            let t'2703 := Rs.idx axes t'2702
                            axes := axes.eraseIdxIfInBounds t'2702.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2703 Gen.iso19111.niche.TemporalCsKind.Count
                          else
                            match t'6 with
                            | "TemporalMeasure" =>
                              if (count = (1 : Int)) then
                                let t'2705 := (0 : Int)
                                let t'2706 := Rs.idx axes t'2705
                                axes := axes.eraseIdxIfInBounds t'2705.toNat
                                return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2706 Gen.iso19111.niche.TemporalCsKind.Measure
                              else
                                match t'6 with
                                | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                                | _ =>
                                  ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2714 := (0 : Int)
                              let t'2715 := Rs.idx axes t'2714
                              axes := axes.eraseIdxIfInBounds t'2714.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2715 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'2723 := (0 : Int)
                          let t'2724 := Rs.idx axes t'2723
                          axes := axes.eraseIdxIfInBounds t'2723.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2724 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2726 := (0 : Int)
                              let t'2727 := Rs.idx axes t'2726
                              axes := axes.eraseIdxIfInBounds t'2726.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2727 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2735 := (0 : Int)
                            let t'2736 := Rs.idx axes t'2735
                            axes := axes.eraseIdxIfInBounds t'2735.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2736 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalDateTime" =>
                    if (count = (1 : Int)) then
                      let t'2744 := (0 : Int)
                      let t'2745 := Rs.idx axes t'2744
                      axes := axes.eraseIdxIfInBounds t'2744.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2745 Gen.iso19111.niche.TemporalCsKind.DateTime
                    else
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'2747 := (0 : Int)
                          let t'2748 := Rs.idx axes t'2747
                          axes := axes.eraseIdxIfInBounds t'2747.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2748 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2750 := (0 : Int)
                              let t'2751 := Rs.idx axes t'2750
                              axes := axes.eraseIdxIfInBounds t'2750.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2751 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2759 := (0 : Int)
                            let t'2760 := Rs.idx axes t'2759
                            axes := axes.eraseIdxIfInBounds t'2759.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2760 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'2768 := (0 : Int)
                        let t'2769 := Rs.idx axes t'2768
                        axes := axes.eraseIdxIfInBounds t'2768.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2769 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2771 := (0 : Int)
                            let t'2772 := Rs.idx axes t'2771
                            axes := axes.eraseIdxIfInBounds t'2771.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2772 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2780 := (0 : Int)
                          let t'2781 := Rs.idx axes t'2780
                          axes := axes.eraseIdxIfInBounds t'2780.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2781 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | _ =>
              match t'6 with
              | "ordinal" =>
                return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
              | "parametric" =>
                if (count = (1 : Int)) then
                  let t'2790 := (0 : Int)
                  let t'2791 := Rs.idx axes t'2790
                  axes := axes.eraseIdxIfInBounds t'2790.toNat
                  return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'2791 } : (Gen.iso19111.niche.ParametricCS α))
                else
                  match t'6 with
                  | "TemporalDateTime" =>
                    if (count = (1 : Int)) then
                      let t'2793 := (0 : Int)
                      let t'2794 := Rs.idx axes t'2793
                      axes := axes.eraseIdxIfInBounds t'2793.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2794 Gen.iso19111.niche.TemporalCsKind.DateTime
                    else
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'2796 := (0 : Int)
                          let t'2797 := Rs.idx axes t'2796
                          axes := axes.eraseIdxIfInBounds t'2796.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2797 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2799 := (0 : Int)
                              let t'2800 := Rs.idx axes t'2799
                              axes := axes.eraseIdxIfInBounds t'2799.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2800 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2808 := (0 : Int)
                            let t'2809 := Rs.idx axes t'2808
                            axes := axes.eraseIdxIfInBounds t'2808.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2809 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'2817 := (0 : Int)
                        let t'2818 := Rs.idx axes t'2817
                        axes := axes.eraseIdxIfInBounds t'2817.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2818 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2820 := (0 : Int)
                            let t'2821 := Rs.idx axes t'2820
                            axes := axes.eraseIdxIfInBounds t'2820.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2821 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2829 := (0 : Int)
                          let t'2830 := Rs.idx axes t'2829
                          axes := axes.eraseIdxIfInBounds t'2829.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2830 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                match t'6 with
                | "TemporalDateTime" =>
                  if (count = (1 : Int)) then
                    let t'2838 := (0 : Int)
                    let t'2839 := Rs.idx axes t'2838
                    axes := axes.eraseIdxIfInBounds t'2838.toNat
                    return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2839 Gen.iso19111.niche.TemporalCsKind.DateTime
                  else
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'2841 := (0 : Int)
                        let t'2842 := Rs.idx axes t'2841
                        axes := axes.eraseIdxIfInBounds t'2841.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2842 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2844 := (0 : Int)
                            let t'2845 := Rs.idx axes t'2844
                            axes := axes.eraseIdxIfInBounds t'2844.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2845 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2853 := (0 : Int)
                          let t'2854 := Rs.idx axes t'2853
                          axes := axes.eraseIdxIfInBounds t'2853.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2854 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalCount" =>
                    if (count = (1 : Int)) then
                      let t'2862 := (0 : Int)
                      let t'2863 := Rs.idx axes t'2862
                      axes := axes.eraseIdxIfInBounds t'2862.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2863 Gen.iso19111.niche.TemporalCsKind.Count
                    else
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2865 := (0 : Int)
                          let t'2866 := Rs.idx axes t'2865
                          axes := axes.eraseIdxIfInBounds t'2865.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2866 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalMeasure" =>
                      if (count = (1 : Int)) then
                        let t'2874 := (0 : Int)
                        let t'2875 := Rs.idx axes t'2874
                        axes := axes.eraseIdxIfInBounds t'2874.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2875 Gen.iso19111.niche.TemporalCsKind.Measure
                      else
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
        | _ =>
          match t'6 with
          | "affine" =>
            if ((count = (2 : Int)) ∨ (count = (3 : Int))) then
              let t'2883 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
              return Gen.iso19111.model.CoordinateSystem.Affine t'2883
            else
              match t'6 with
              | "ordinal" =>
                return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
              | "parametric" =>
                if (count = (1 : Int)) then
                  let t'2886 := (0 : Int)
                  let t'2887 := Rs.idx axes t'2886
                  axes := axes.eraseIdxIfInBounds t'2886.toNat
                  return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'2887 } : (Gen.iso19111.niche.ParametricCS α))
                else
                  match t'6 with
                  | "TemporalDateTime" =>
                    if (count = (1 : Int)) then
                      let t'2889 := (0 : Int)
                      let t'2890 := Rs.idx axes t'2889
                      axes := axes.eraseIdxIfInBounds t'2889.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2890 Gen.iso19111.niche.TemporalCsKind.DateTime
                    else
                      match t'6 with
                      | "TemporalCount" =>
                        if (count = (1 : Int)) then
                          let t'2892 := (0 : Int)
                          let t'2893 := Rs.idx axes t'2892
                          axes := axes.eraseIdxIfInBounds t'2892.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2893 Gen.iso19111.niche.TemporalCsKind.Count
                        else
                          match t'6 with
                          | "TemporalMeasure" =>
                            if (count = (1 : Int)) then
                              let t'2895 := (0 : Int)
                              let t'2896 := Rs.idx axes t'2895
                              axes := axes.eraseIdxIfInBounds t'2895.toNat
                              return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2896 Gen.iso19111.niche.TemporalCsKind.Measure
                            else
                              match t'6 with
                              | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                              | _ =>
                                ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2904 := (0 : Int)
                            let t'2905 := Rs.idx axes t'2904
                            axes := axes.eraseIdxIfInBounds t'2904.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2905 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'2913 := (0 : Int)
                        let t'2914 := Rs.idx axes t'2913
                        axes := axes.eraseIdxIfInBounds t'2913.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2914 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2916 := (0 : Int)
                            let t'2917 := Rs.idx axes t'2916
                            axes := axes.eraseIdxIfInBounds t'2916.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2917 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2925 := (0 : Int)
                          let t'2926 := Rs.idx axes t'2925
                          axes := axes.eraseIdxIfInBounds t'2925.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2926 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                match t'6 with
                | "TemporalDateTime" =>
                  if (count = (1 : Int)) then
                    let t'2934 := (0 : Int)
                    let t'2935 := Rs.idx axes t'2934
                    axes := axes.eraseIdxIfInBounds t'2934.toNat
                    return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2935 Gen.iso19111.niche.TemporalCsKind.DateTime
                  else
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'2937 := (0 : Int)
                        let t'2938 := Rs.idx axes t'2937
                        axes := axes.eraseIdxIfInBounds t'2937.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2938 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2940 := (0 : Int)
                            let t'2941 := Rs.idx axes t'2940
                            axes := axes.eraseIdxIfInBounds t'2940.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2941 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2949 := (0 : Int)
                          let t'2950 := Rs.idx axes t'2949
                          axes := axes.eraseIdxIfInBounds t'2949.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2950 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalCount" =>
                    if (count = (1 : Int)) then
                      let t'2958 := (0 : Int)
                      let t'2959 := Rs.idx axes t'2958
                      axes := axes.eraseIdxIfInBounds t'2958.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2959 Gen.iso19111.niche.TemporalCsKind.Count
                    else
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2961 := (0 : Int)
                          let t'2962 := Rs.idx axes t'2961
                          axes := axes.eraseIdxIfInBounds t'2961.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2962 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalMeasure" =>
                      if (count = (1 : Int)) then
                        let t'2970 := (0 : Int)
                        let t'2971 := Rs.idx axes t'2970
                        axes := axes.eraseIdxIfInBounds t'2970.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2971 Gen.iso19111.niche.TemporalCsKind.Measure
                      else
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
          | _ =>
            match t'6 with
            | "ordinal" =>
              return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))
            | "parametric" =>
              if (count = (1 : Int)) then
                let t'2980 := (0 : Int)
                let t'2981 := Rs.idx axes t'2980
                axes := axes.eraseIdxIfInBounds t'2980.toNat
                return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'2981 } : (Gen.iso19111.niche.ParametricCS α))
              else
                match t'6 with
                | "TemporalDateTime" =>
                  if (count = (1 : Int)) then
                    let t'2983 := (0 : Int)
                    let t'2984 := Rs.idx axes t'2983
                    axes := axes.eraseIdxIfInBounds t'2983.toNat
                    return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2984 Gen.iso19111.niche.TemporalCsKind.DateTime
                  else
                    match t'6 with
                    | "TemporalCount" =>
                      if (count = (1 : Int)) then
                        let t'2986 := (0 : Int)
                        let t'2987 := Rs.idx axes t'2986
                        axes := axes.eraseIdxIfInBounds t'2986.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2987 Gen.iso19111.niche.TemporalCsKind.Count
                      else
                        match t'6 with
                        | "TemporalMeasure" =>
                          if (count = (1 : Int)) then
                            let t'2989 := (0 : Int)
                            let t'2990 := Rs.idx axes t'2989
                            axes := axes.eraseIdxIfInBounds t'2989.toNat
                            return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2990 Gen.iso19111.niche.TemporalCsKind.Measure
                          else
                            match t'6 with
                            | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                            | _ =>
                              ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'2998 := (0 : Int)
                          let t'2999 := Rs.idx axes t'2998
                          axes := axes.eraseIdxIfInBounds t'2998.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'2999 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalCount" =>
                    if (count = (1 : Int)) then
                      let t'3007 := (0 : Int)
                      let t'3008 := Rs.idx axes t'3007
                      axes := axes.eraseIdxIfInBounds t'3007.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'3008 Gen.iso19111.niche.TemporalCsKind.Count
                    else
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'3010 := (0 : Int)
                          let t'3011 := Rs.idx axes t'3010
                          axes := axes.eraseIdxIfInBounds t'3010.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'3011 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalMeasure" =>
                      if (count = (1 : Int)) then
                        let t'3019 := (0 : Int)
                        let t'3020 := Rs.idx axes t'3019
                        axes := axes.eraseIdxIfInBounds t'3019.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'3020 Gen.iso19111.niche.TemporalCsKind.Measure
                      else
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
            | _ =>
              match t'6 with
              | "TemporalDateTime" =>
                if (count = (1 : Int)) then
                  let t'3028 := (0 : Int)
                  let t'3029 := Rs.idx axes t'3028
                  axes := axes.eraseIdxIfInBounds t'3028.toNat
                  return (Gen.iso19111.json_read.temporal_cs (α := α)) t'3029 Gen.iso19111.niche.TemporalCsKind.DateTime
                else
                  match t'6 with
                  | "TemporalCount" =>
                    if (count = (1 : Int)) then
                      let t'3031 := (0 : Int)
                      let t'3032 := Rs.idx axes t'3031
                      axes := axes.eraseIdxIfInBounds t'3031.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'3032 Gen.iso19111.niche.TemporalCsKind.Count
                    else
                      match t'6 with
                      | "TemporalMeasure" =>
                        if (count = (1 : Int)) then
                          let t'3034 := (0 : Int)
                          let t'3035 := Rs.idx axes t'3034
                          axes := axes.eraseIdxIfInBounds t'3034.toNat
                          return (Gen.iso19111.json_read.temporal_cs (α := α)) t'3035 Gen.iso19111.niche.TemporalCsKind.Measure
                        else
                          match t'6 with
                          | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                          | _ =>
                            ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "TemporalMeasure" =>
                      if (count = (1 : Int)) then
                        let t'3043 := (0 : Int)
                        let t'3044 := Rs.idx axes t'3043
                        axes := axes.eraseIdxIfInBounds t'3043.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'3044 Gen.iso19111.niche.TemporalCsKind.Measure
                      else
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
              | _ =>
                match t'6 with
                | "TemporalCount" =>
                  if (count = (1 : Int)) then
                    let t'3052 := (0 : Int)
                    let t'3053 := Rs.idx axes t'3052
                    axes := axes.eraseIdxIfInBounds t'3052.toNat
                    return (Gen.iso19111.json_read.temporal_cs (α := α)) t'3053 Gen.iso19111.niche.TemporalCsKind.Count
                  else
                    match t'6 with
                    | "TemporalMeasure" =>
                      if (count = (1 : Int)) then
                        let t'3055 := (0 : Int)
                        let t'3056 := Rs.idx axes t'3055
                        axes := axes.eraseIdxIfInBounds t'3055.toNat
                        return (Gen.iso19111.json_read.temporal_cs (α := α)) t'3056 Gen.iso19111.niche.TemporalCsKind.Measure
                      else
                        match t'6 with
                        | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                        | _ =>
                          ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      match t'6 with
                      | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                | _ =>
                  match t'6 with
                  | "TemporalMeasure" =>
                    if (count = (1 : Int)) then
                      let t'3064 := (0 : Int)
                      let t'3065 := Rs.idx axes t'3064
                      axes := axes.eraseIdxIfInBounds t'3064.toNat
                      return (Gen.iso19111.json_read.temporal_cs (α := α)) t'3065 Gen.iso19111.niche.TemporalCsKind.Measure
                    else
                      match t'6 with
                      | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                      | _ =>
                        ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                  | _ =>
                    match t'6 with
                    | "ellipsoidal" | "Cartesian" | "spherical" | "affine" =>
                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 2 or 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | "vertical" | "parametric" | "TemporalDateTime" | "TemporalCount" | "TemporalMeasure" =>
                      ((Gen.iso19111.json_read.invalid (α := α)) "Expected 1 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))
                    | _ =>
                      ((Gen.iso19111.json_read.invalid (α := α)) "Unhandled value for subtype" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)))

@[nospecialize] def Gen.iso19111.json_read.Reader.build_datum_identified {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identified α)) := do
  let t'1 ← Gen.iso19111.json_read.Reader.properties (α := α) self object
  let mut identified := t'1
  let t'2 ← (Gen.iso19111.json_read.Reader.anchor (α := α)) object
  identified := ({ identified with anchor := t'2 } : (Gen.iso19111.model.Identified α))
  return identified

@[nospecialize] def Gen.iso19111.json_read.Reader.build_engineering_datum {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.EngineeringDatum α)) := do
  let t'1 ← Gen.iso19111.json_read.Reader.build_datum_identified (α := α) self object
  return ({ identified := t'1 } : (Gen.iso19111.model.EngineeringDatum α))

@[nospecialize] def Gen.iso19111.json_read.Reader.build_engineering_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.EngineeringCRS α)) := do
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "datum"
  let t'2 ← Gen.iso19111.json_read.Reader.build_engineering_datum (α := α) self t'1
  let t'3 ← (Gen.iso19111.json_read.get_object (α := α)) object "coordinate_system"
  let t'4 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'3
  let t'5 ← Gen.iso19111.json_read.Reader.properties (α := α) self object
  return ({ datum := t'2, coordinate_system := t'4, identified := t'5 } : (Gen.iso19111.model.EngineeringCRS α))

@[nospecialize] def Gen.iso19111.json_read.Reader.build_prime_meridian {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.PrimeMeridian α)) := do
  let t'1 ← Gen.iso19111.json_read.Reader.properties (α := α) self object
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

@[nospecialize] def Gen.iso19111.json_read.Reader.build_parametric_datum {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.ParametricDatum α)) := do
  let t'1 ← Gen.iso19111.json_read.Reader.build_datum_identified (α := α) self object
  return ({ identified := t'1 } : (Gen.iso19111.niche.ParametricDatum α))

@[nospecialize] def Gen.iso19111.json_read.Reader.build_parametric_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.ParametricCRS α)) := do
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "datum"
  let t'2 ← Gen.iso19111.json_read.Reader.build_parametric_datum (α := α) self t'1
  let datum := t'2
  let t'3 ← (Gen.iso19111.json_read.get_object (α := α)) object "coordinate_system"
  let t'4 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'3
  let Gen.iso19111.model.CoordinateSystem.Parametric coordinate_system := t'4
    | return (← ((Gen.iso19111.json_read.invalid (α := α)) "coordinate_system not of expected type" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.ParametricCRS α))))
  let t'5 ← Gen.iso19111.json_read.Reader.properties (α := α) self object
  return ({ identified := t'5, datum := datum, coordinate_system := coordinate_system } : (Gen.iso19111.niche.ParametricCRS α))

@[nospecialize] def Gen.iso19111.json_read.Reader.build_temporal_datum {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.TemporalDatum α)) := do
  let t'1 ← (Gen.iso19111.json_read.get_string (α := α)) object "calendar"
  let calendar := t'1
  let mut t'2 : String := default
  if ((Gen.iso19111.json_read.contains (α := α)) object "time_origin") = true then
    let t'3 ← (Gen.iso19111.json_read.get_string (α := α)) object "time_origin"
    t'2 := t'3
  else
    t'2 := ""
  let origin := t'2
  let t'4 ← Gen.iso19111.json_read.Reader.properties (α := α) self object
  return ({ identified := t'4, calendar := calendar, origin := origin } : (Gen.iso19111.niche.TemporalDatum α))

@[nospecialize] def Gen.iso19111.json_read.Reader.build_temporal_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.TemporalCRS α)) := do
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "datum"
  let t'2 ← Gen.iso19111.json_read.Reader.build_temporal_datum (α := α) self t'1
  let datum := t'2
  let t'3 ← (Gen.iso19111.json_read.get_object (α := α)) object "coordinate_system"
  let t'4 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'3
  let Gen.iso19111.model.CoordinateSystem.Temporal coordinate_system := t'4
    | return (← ((Gen.iso19111.json_read.invalid (α := α)) "coordinate_system not of expected type" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.TemporalCRS α))))
  let t'5 ← Gen.iso19111.json_read.Reader.properties (α := α) self object
  return ({ identified := t'5, datum := datum, coordinate_system := coordinate_system } : (Gen.iso19111.niche.TemporalCRS α))

@[nospecialize] def Gen.iso19111.json_read.Reader.build_vertical_frame {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) (dynamic : Bool) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.VerticalReferenceFrame α)) := do
  let t'1 ← Gen.iso19111.json_read.Reader.properties (α := α) self object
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

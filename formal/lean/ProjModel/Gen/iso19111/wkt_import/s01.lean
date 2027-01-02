-- Written by formal/extract from src/iso19111/wkt_import.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.wkt_import.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.wkt_import.Props (α : Type) where
  name : String
  identifiers : (Array Gen.iso19111.model.Identifier)
  remarks : String
  deprecated : Bool
  domains : (Array (Gen.iso19111.model.ObjectDomain α))
  version : (Option String)
  extension_proj4 : String
deriving Inhabited

@[nospecialize] def Gen.iso19111.wkt_import.invalid {α : Type} [Num α] (message : String) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Invalid message

@[nospecialize] def Gen.iso19111.wkt_import.as_f64 {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError α) := do
  let text := Rs.trim node.value
  if (text.isEmpty = true) ∨ ((Rs.startsWith text (Rs.pChar '"')) = true) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("not a number: " ++ text))
  Rs.okOr ((Rs.parseF text : Except Unit α).toOption.filter (fun (number : α) => Num.isFinite number)) ((Gen.iso19111.wkt_import.invalid (α := α)) ("not a number: " ++ text))

@[nospecialize] def Gen.iso19111.wkt_import.convert_from_abridged {α : Type} [Num α] (name : String) (value : α) (epsg_code : Int) : (Option (Int × (Gen.iso19111.model.UnitOfMeasure α) × α)) := do
  let HELMERT : (Array (String × Int)) := #[("X-axis translation", (8605 : Int)), ("Y-axis translation", (8606 : Int)), ("Z-axis translation", (8607 : Int)), ("X-axis rotation", (8608 : Int)), ("Y-axis rotation", (8609 : Int)), ("Z-axis rotation", (8610 : Int)), ("Scale difference", (8611 : Int))]
  let t'1 ← HELMERT.find? (fun ((wkt2, code) : (String × Int)) => ((Gen.iso19111.equiv.equivalent_name (α := α)) name wkt2) || (decide (epsg_code = code)))
  let (_, code) := t'1
  let arc_second := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "arc-second" ((Gen.iso19111.wkt_import.DEGREE_SI (α := α) : α) / (3600.0 : α)) Gen.iso19111.model.UnitKind.Angular
  some (let t'2 := code; (let part__3 := t'2; if ((8605 : Int) ≤ part__3 ∧ part__3 ≤ (8607 : Int)) then (code, Gen.iso19111.model.UnitOfMeasure.metre (α := α), value) else (let part__4 := t'2; if ((8608 : Int) ≤ part__4 ∧ part__4 ≤ (8610 : Int)) then (code, arc_second, value) else (match t'2 with | _ => (code, ({ name := "parts per million", factor := (1.0e-6 : α), kind := Gen.iso19111.model.UnitKind.Scale, code_space := "EPSG", code := "9202" } : (Gen.iso19111.model.UnitOfMeasure α)), (value - (1.0 : α)) * (1.0e6 : α))))))

@[nospecialize] def Gen.iso19111.wkt_import.guess_parameter_unit {α : Type} [Num α] (name : String) (linear : (Gen.iso19111.model.UnitOfMeasure α)) (angular : (Gen.iso19111.model.UnitOfMeasure α)) : (Option (Gen.iso19111.model.UnitOfMeasure α)) := Id.run do
  if (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "scale") = true) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "scaling factor") = true) then
    return some ({ name := "unity", factor := (1.0 : α), kind := Gen.iso19111.model.UnitKind.Scale, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α))
  if (((((((((Gen.iso19111.wkt_import.ci_contains (α := α)) name "latitude") = true) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "longitude") = true)) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "meridian") = true)) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "parallel") = true)) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "azimuth") = true)) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "angle") = true)) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "heading") = true)) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "rotation") = true) then
    return some angular
  if ((((Gen.iso19111.wkt_import.ci_contains (α := α)) name "easting") = true) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "northing") = true)) ∨ (((Gen.iso19111.wkt_import.ci_contains (α := α)) name "height") = true) then
    return some linear
  return none

@[nospecialize] def Gen.iso19111.wkt_import.is_interpolation_code_parameter {α : Type} [Num α] (props : (Gen.iso19111.wkt_import.Props α)) : Bool :=
  ((decide (props.name = "EPSG code for Interpolation CRS")) || (decide (props.name = "EPSG code for Horizontal CRS"))) || ((Option.map (fun (id' : Gen.iso19111.model.Identifier) => (decide (id'.code_space = "EPSG")) && (match id'.code with | "1048" | "1037" => true | _ => false)) (Rs.getO props.identifiers 0)).getD false)

@[nospecialize] def Gen.iso19111.wkt_import.is_interpolation_parameter {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) : Bool :=
  (((decide ((Gen.iso19111.model.Parameter.name' (α := α) parameter) = "EPSG code for Interpolation CRS")) || (decide ((Gen.iso19111.model.Parameter.code' (α := α) parameter) = "1048"))) || (decide ((Gen.iso19111.model.Parameter.name' (α := α) parameter) = "EPSG code for Horizontal CRS"))) || (decide ((Gen.iso19111.model.Parameter.code' (α := α) parameter) = "1037"))

@[nospecialize] def Gen.iso19111.wkt_import.remove_inverse_of {α : Type} [Num α] (props : (Gen.iso19111.wkt_import.Props α)) : (Gen.iso19111.wkt_import.Props α) := Id.run do
  let mut props := props
  match Rs.stripPrefix props.name (Rs.pStr "Inverse of ") with
  | some name =>
    props := ({ props with name := name } : (Gen.iso19111.wkt_import.Props α))
  | _ =>
    pure ()
  for t'2 in Rs.rangeI 0 (Int.ofNat props.identifiers.size) do
    let t'5 := t'2
    match (Rs.stripPrefix (Rs.idx props.identifiers t'5).code_space (Rs.pStr "INVERSE(")).bind (fun (code_space : String) => Rs.stripSuffix code_space (Rs.pChar ')')) with
    | some code_space =>
      props := ({ props with identifiers := Rs.setIdx props.identifiers t'5 ({ (Rs.idx props.identifiers t'5) with code_space := code_space } : Gen.iso19111.model.Identifier) } : (Gen.iso19111.wkt_import.Props α))
    | _ =>
      pure ()
  return props

@[nospecialize] def Gen.iso19111.wkt_import.optional_number {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) (keyword : String) : (Except Gen.iso19111.model.FactoryError (Option α)) := do
  let some child := Gen.iso19111.wkt_import.WktNode.child (α := α) node #[keyword]
    | return none
  if (Int.ofNat child.children.size) ≠ (1 : Int) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("not enough children in " ++ keyword ++ " node"))
  if ((Rs.startsWith (Rs.idx child.children (0 : Int)).value (Rs.pChar '"')) = true) ∨ (((Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx child.children (0 : Int))).toOption.isNone = true) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("buildAxis: invalid " ++ keyword ++ " value: " ++ (Rs.idx child.children (0 : Int)).value))
  let t'1 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx child.children (0 : Int))
  return some t'1

@[nospecialize] def Gen.iso19111.wkt_import.parameter {α : Type} [Num α] (name : String) (code : String) (value : α) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.Parameter α) :=
  ({ name := name, code_space := "EPSG", code := code, value := Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := unit } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.Parameter α))

@[nospecialize] def Gen.iso19111.wkt_import.helmert_parameters {α : Type} [Num α] (values : (Array α)) : (Array (Gen.iso19111.model.Parameter α)) :=
  (let names := #[("X-axis translation", "8605", Gen.iso19111.model.UnitKind.Linear), ("Y-axis translation", "8606", Gen.iso19111.model.UnitKind.Linear), ("Z-axis translation", "8607", Gen.iso19111.model.UnitKind.Linear), ("X-axis rotation", "8608", Gen.iso19111.model.UnitKind.Angular), ("Y-axis rotation", "8609", Gen.iso19111.model.UnitKind.Angular), ("Z-axis rotation", "8610", Gen.iso19111.model.UnitKind.Angular), ("Scale difference", "8611", Gen.iso19111.model.UnitKind.Scale)]; (values.zip names).map (fun ((value, (name, code, kind)) : (α × (String × String × Gen.iso19111.model.UnitKind))) => (let unit := match kind with | Gen.iso19111.model.UnitKind.Linear => Gen.iso19111.model.UnitOfMeasure.metre (α := α) | Gen.iso19111.model.UnitKind.Angular => ({ name := "arc-second", factor := (Gen.iso19111.wkt_import.DEGREE_SI (α := α) : α) / (3600.0 : α), kind := Gen.iso19111.model.UnitKind.Angular, code_space := "EPSG", code := "9104" } : (Gen.iso19111.model.UnitOfMeasure α)) | _ => ({ name := "parts per million", factor := (1.0e-6 : α), kind := Gen.iso19111.model.UnitKind.Scale, code_space := "EPSG", code := "9202" } : (Gen.iso19111.model.UnitOfMeasure α)); (Gen.iso19111.wkt_import.parameter (α := α)) name code value unit)))

@[nospecialize] def Gen.iso19111.wkt_import.units_close {α : Type} [Num α] (left : (Gen.iso19111.model.UnitOfMeasure α)) (right : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  (let scale := Num.max (Num.max (Num.abs (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) left)) (Num.abs (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) right))) (1.0 : α); decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) left) - (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) right))) ≤ ((1.0e-10 : α) * scale)))

@[nospecialize] def Gen.iso19111.wkt_import.is_one_measure {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) : Bool :=
  match parameter.value with | Gen.iso19111.model.ParameterValue.Measure measure => (if (Num.eq measure.value (1.0 : α)) then true else (match parameter.value with | _ => false)) | _ => (match parameter.value with | _ => false)

@[nospecialize] def Gen.iso19111.wkt_import.latitude_near_pole {α : Type} [Num α] (parameters : (Array (Gen.iso19111.model.Parameter α))) : Bool := Id.run do
  let some parameter := parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Gen.iso19111.wkt_import.ci_eq (α := α)) (Gen.iso19111.model.Parameter.name' (α := α) parameter) "latitude_of_origin")
    | return false
  let Gen.iso19111.model.ParameterValue.Measure measure := parameter.value
    | return false
  let degrees := Gen.iso19111.model.Measure.convert_to (α := α) measure (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  return decide ((Num.abs ((Num.abs degrees) - (90.0 : α))) < (1.0e-10 : α))

@[nospecialize] def Gen.iso19111.wkt_import.non_zero_measure {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) : Bool :=
  match parameter.value with | Gen.iso19111.model.ParameterValue.Measure measure => (if (¬ Num.eq measure.value (0.0 : α)) then true else (match parameter.value with | _ => false)) | _ => (match parameter.value with | _ => false)

@[nospecialize] def Gen.iso19111.wkt_import.polar_stereographic_parameters {α : Type} [Num α] (parameters : (Array (Gen.iso19111.model.Parameter α))) (variant : Gen.iso19111.wkt_import.PolarVariant) : (Array (Gen.iso19111.model.Parameter α)) :=
  (let read := fun (name : String) => parameters.findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (let t'1 := parameter.value; match t'1 with | Gen.iso19111.model.ParameterValue.Measure measure => (if (((Gen.iso19111.wkt_import.ci_eq (α := α)) (Gen.iso19111.model.Parameter.name' (α := α) parameter) name) = true) then (some measure) else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none))); let or_none := fun (measure : (Option (Gen.iso19111.model.Measure α))) => measure.getD ({ value := (0.0 : α), unit := Gen.iso19111.model.UnitOfMeasure.none' (α := α) } : (Gen.iso19111.model.Measure α)); let made := fun (name : String) (code : String) (measure : (Gen.iso19111.model.Measure α)) => ({ name := name, code_space := "EPSG", code := code, value := Gen.iso19111.model.ParameterValue.Measure measure } : (Gen.iso19111.model.Parameter α)); let latitude := or_none (read "latitude_of_origin"); let meridian := or_none (read "central_meridian"); let easting := or_none (read "false_easting"); let northing := or_none (read "false_northing"); match variant with | Gen.iso19111.wkt_import.PolarVariant.B => #[made "Latitude of standard parallel" "8832" latitude, made "Longitude of origin" "8833" meridian, made "False easting" "8806" easting, made "False northing" "8807" northing] | Gen.iso19111.wkt_import.PolarVariant.A => (let scale := (read "scale_factor").getD ({ value := (1.0 : α), unit := Gen.iso19111.model.UnitOfMeasure.unity (α := α) } : (Gen.iso19111.model.Measure α)); #[made "Latitude of natural origin" "8801" latitude, made "Longitude of natural origin" "8802" meridian, made "Scale factor at natural origin" "8805" scale, made "False easting" "8806" easting, made "False northing" "8807" northing]))

@[nospecialize] def Gen.iso19111.wkt_import.wkt1_parameter {α : Type} [Num α] (name : String) : (Option (String × String × Gen.iso19111.model.UnitKind)) :=
  (let name'1 := Rs.trimMatches name (Rs.pChar '"'); if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name'1 "latitude_of_origin") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name'1 "latitude_of_center") = true) then (some ("Latitude of natural origin", "8801", Gen.iso19111.model.UnitKind.Angular)) else (if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name'1 "central_meridian") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name'1 "longitude_of_center") = true) then (some ("Longitude of natural origin", "8802", Gen.iso19111.model.UnitKind.Angular)) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name'1 "scale_factor") = true then (some ("Scale factor at natural origin", "8805", Gen.iso19111.model.UnitKind.Scale)) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name'1 "false_easting") = true then (some ("False easting", "8806", Gen.iso19111.model.UnitKind.Linear)) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name'1 "false_northing") = true then (some ("False northing", "8807", Gen.iso19111.model.UnitKind.Linear)) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name'1 "standard_parallel_1") = true then (some ("Latitude of 1st standard parallel", "8823", Gen.iso19111.model.UnitKind.Angular)) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name'1 "standard_parallel_2") = true then (some ("Latitude of 2nd standard parallel", "8824", Gen.iso19111.model.UnitKind.Angular)) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name'1 "azimuth") = true then (some ("Azimuth of initial line", "8813", Gen.iso19111.model.UnitKind.Angular)) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name'1 "rectified_grid_angle") = true then (some ("Angle from Rectified to Skew Grid", "8814", Gen.iso19111.model.UnitKind.Angular)) else none)))))))))

@[nospecialize] def Gen.iso19111.wkt_import.is_web_mercator_node {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) (props : (Gen.iso19111.wkt_import.Props α)) : Bool :=
  (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CONVERSION"]).isNone && ((((Option.map (fun (projection : Gen.iso19111.wkt_import.WktNode) => (Gen.iso19111.wkt_import.has_web_merc_proj4 (α := α)) node projection) (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["PROJECTION"])).getD false) || ((Gen.iso19111.wkt_import.ci_eq (α := α)) props.name "WGS_84_Pseudo_Mercator")) || ((Gen.iso19111.wkt_import.ci_eq (α := α)) props.name "WGS_1984_Web_Mercator"))

@[nospecialize] def Gen.iso19111.wkt_import.parse_node.once {α : Type} [Num α] (rec' : ∀ (text : String) (index_start : Int) (level : Int), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt_import.WktNode × Int))) (text : String) (index_start : Int) (level : Int) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt_import.WktNode × Int)) := do
  if level = (16 : Int) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "too many nesting levels")
  let mut index := (Gen.iso19111.wkt_import.skip_space (α := α)) text index_start
  if index = (Rs.slen text) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "whitespace only string")
  let mut value : String := ""
  let mut in_string := false
  let mut printed := false
  for _ in [0:Rs.loopFuel] do
    if ¬ (index < (Rs.slen text)) then break
    let rest := Rs.sliceStr text index (Rs.slen text)
    let ch : Char := (Rs.getO (Rs.chars rest) 0).getD default
    if (¬ (in_string = true)) ∧ (((decide ((ch = '[') ∨ (ch = '(') ∨ (ch = ',') ∨ (ch = ']') ∨ (ch = ')'))) = true) ∨ ((Rs.isAsciiWs (Rs.cp ch)) = true)) then
      break
    if ch = '"' then
      if ¬ (in_string = true) then
        in_string := true
        printed := false
        value := value.push '"'
        index := index + (1 : Int)
      else
        if ¬ (printed = true) then
          if (Rs.startsWith (Rs.sliceStr rest (1 : Int) (Rs.slen rest)) (Rs.pChar '"')) = true then
            value := value.push '"'
            index := index + (2 : Int)
          else
            in_string := false
            value := value.push '"'
            index := index + (1 : Int)
        else
          value := value.push '"'
          index := index + (1 : Int)
    else
      if (¬ (in_string = true)) ∧ ((Rs.startsWith rest (Rs.pChar '“')) = true) then
        in_string := true
        printed := true
        value := value.push '"'
        index := index + (Int.ofNat '“'.utf8Size)
      else
        if ((in_string = true) ∧ (printed = true)) ∧ ((Rs.startsWith rest (Rs.pChar '”')) = true) then
          in_string := false
          printed := false
          value := value.push '"'
          index := index + (Int.ofNat '”'.utf8Size)
        else
          value := value.push ch
          index := index + (Int.ofNat ch.utf8Size)
  index := (Gen.iso19111.wkt_import.skip_space (α := α)) text index
  if index = (Rs.slen text) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) (if index_start = (0 : Int) then "missing [" else "missing , or ]"))
  let mut node := ({ value := value, children := #[] } : Gen.iso19111.wkt_import.WktNode)
  let ch : Char := (Rs.getO (Rs.chars (Rs.sliceStr text index (Rs.slen text))) 0).getD default
  if index_start > (0 : Int) then
    if ch = ',' then
      return (node, index + (1 : Int))
    if (ch = ']') ∨ (ch = ')') then
      return (node, index)
  if (ch ≠ '[') ∧ (ch ≠ '(') then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing [")
  index := index + (1 : Int)
  index := (Gen.iso19111.wkt_import.skip_space (α := α)) text index
  for _ in [0:Rs.loopFuel] do
    if ¬ (index < (Rs.slen text)) then break
    let closer : Char := (Rs.getO (Rs.chars (Rs.sliceStr text index (Rs.slen text))) 0).getD default
    if (closer = ']') ∨ (closer = ')') then
      break
    let t'1 ← (rec') text index (level + (1 : Int))
    let (child, next) := t'1
    if next ≤ index then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing ]")
    index := (Gen.iso19111.wkt_import.skip_space (α := α)) text next
    node := ({ node with children := node.children.push child } : Gen.iso19111.wkt_import.WktNode)
    if (index < (Rs.slen text)) ∧ ((Rs.startsWith (Rs.sliceStr text index (Rs.slen text)) (Rs.pChar ',')) = true) then
      index := index + (1 : Int)
      index := (Gen.iso19111.wkt_import.skip_space (α := α)) text index
  if (index = (Rs.slen text)) ∨ (¬ ((match Rs.getO (Rs.chars (Rs.sliceStr text index (Rs.slen text))) 0 with | some ']' | some ')' => true | _ => false) = true)) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing ]")
  return (node, index + (1 : Int))

@[nospecialize] def Gen.iso19111.wkt_import.parse_node.deep {α : Type} [Num α] (n : Nat) : ∀ (text : String) (index_start : Int) (level : Int), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt_import.WktNode × Int)) :=
  match n with
  | 0 => fun text index_start level => default
  | n + 1 => fun text index_start level => Gen.iso19111.wkt_import.parse_node.once (α := α) (Gen.iso19111.wkt_import.parse_node.deep (α := α) n) text index_start level

@[nospecialize] def Gen.iso19111.wkt_import.parse_node {α : Type} [Num α] (text : String) (index_start : Int) (level : Int) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt_import.WktNode × Int)) :=
  Gen.iso19111.wkt_import.parse_node.once (α := α) (Gen.iso19111.wkt_import.parse_node.deep (α := α) Rs.loopFuel) text index_start level

@[nospecialize] def Gen.iso19111.wkt_import.WktNode.create_from {α : Type} [Num α] (wkt : String) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.wkt_import.WktNode) := do
  let t'1 ← (Gen.iso19111.wkt_import.parse_node (α := α)) wkt (0 : Int) (0 : Int)
  let (node, _) := t'1
  return node

end ProjModel

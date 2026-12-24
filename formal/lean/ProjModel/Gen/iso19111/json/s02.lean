-- Written by formal/extract from src/iso19111/json.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs_text
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s01
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.parammap.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

opaque Gen.iso19111.json.auto_conversion {α : Type} [Num α] (a0 : Int) (a1 : α) (a2 : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α))

def Gen.iso19111.json.import_wms_auto {α : Type} [Num α] (text : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let t'1 ← Rs.okOr (Rs.getStr text (5 : Int) (Rs.slen text)) ((fun (_ : Unit) => Gen.iso19111.json.wms_invalid (α := α)) ())
  let body := t'1
  let parts := Rs.split body (Rs.pChar ',')
  let t'2 ← Rs.okOr (Rs.getO parts 0) ((fun (_ : Unit) => Gen.iso19111.json.wms_invalid (α := α)) ())
  let t'3 ← Rs.okOr (Rs.getO parts 0) ((fun (_ : Unit) => Gen.iso19111.json.wms_invalid (α := α)) ())
  let t'4 ← Except.mapError (fun (_ : Unit) => Gen.iso19111.json.wms_invalid (α := α)) (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) t'3)
  let method := t'4
  let t'5 ← (Gen.iso19111.json.auto_arguments (α := α)) method parts
  let (unit_code, longitude, latitude) := t'5
  let t'6 ← (Gen.iso19111.json.auto_conversion (α := α)) method longitude latitude
  let conversion := t'6
  let t'7 ← (Gen.iso19111.json.auto_unit (α := α)) unit_code
  let crs := (Gen.iso19111.model.ProjectedCRS.create (α := α)) "unknown" (Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α))) conversion ((Gen.iso19111.model.CartesianCS.create_easting_northing (α := α)) t'7)
  return Gen.iso19111.model.Crs.Projected crs

def Gen.iso19111.json.crs_from_ogc_auto {α : Type} [Num α] (text : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  if ((Option.map (fun (prefix' : String) => Rs.eqIgnoreCase prefix' "AUTO:") (Rs.getStr text 0 (5 : Int))).getD false) = true then
    return (← Except.map some ((Gen.iso19111.json.import_wms_auto (α := α)) text))
  let some normalized := (Gen.iso19111.json.auto_from_urn (α := α)) text
    | return none
  Except.map some ((Gen.iso19111.json.import_wms_auto (α := α)) normalized)

def Gen.iso19111.json.vertical_renamed {α : Type} [Num α] (base_name : String) (method : (Gen.iso19111.model.OperationMethod α)) (unit_name : String) : (Option String) := Id.run do
  let method_code := if (Gen.iso19111.model.OperationMethod.code_space' (α := α) method) = "EPSG" then ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.OperationMethod.code' (α := α) method)).toOption.getD (0 : Int)) else (0 : Int)
  let mut new_name := base_name
  let mut unit_suffix : String := ""
  for suffix in #[" (ft)", " (ftUS)"] do
    match Rs.stripSuffix new_name (Rs.pStr suffix) with
    | some stripped =>
      unit_suffix := suffix
      new_name := stripped
      break
    | _ =>
      pure ()
  match method_code with
  | 1069 | 1104 =>
    match unit_name with
    | "metre" =>
      return some new_name
    | "foot" =>
      return some (new_name ++ " (ft)")
    | "US survey foot" =>
      return some (new_name ++ " (ftUS)")
    | _ =>
      return none
  | 1068 =>
    match Rs.stripSuffix new_name (Rs.pStr " height") with
    | some stem =>
      return some (stem ++ " depth" ++ unit_suffix)
    | _ =>
      return Option.map (fun (stem : String) => stem ++ " height" ++ unit_suffix) (Rs.stripSuffix new_name (Rs.pStr " depth"))
  | _ =>
    return none

def Gen.iso19111.json.temporal_cs {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) (kind : Gen.iso19111.niche.TemporalCsKind) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.TemporalCS α)) := do
  let t'1 ← (Gen.iso19111.json.one_axis (α := α)) axes
  return ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'1, kind := kind } : (Gen.iso19111.niche.TemporalCS α))

def Gen.iso19111.json.read_coordinate_system {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)) := do
  let t'1 ← (Gen.iso19111.json.required_str (α := α)) object "subtype"
  let subtype := t'1
  let t'2 ← (Gen.iso19111.json.read_axes (α := α)) object
  let axes := t'2
  match Rs.lower subtype with
  | "ellipsoidal" =>
    if ((Int.ofNat axes.size) ≠ (2 : Int)) ∧ ((Int.ofNat axes.size) ≠ (3 : Int)) then
      throw ((Gen.iso19111.json.invalid (α := α)) "an ellipsoidal coordinate system has 2 or 3 axes")
    return Gen.iso19111.model.CoordinateSystem.Ellipsoidal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.EllipsoidalCS α))
  | "cartesian" =>
    let t'5 ← (Gen.iso19111.model.CartesianCS.create (α := α)) axes
    return Gen.iso19111.model.CoordinateSystem.Cartesian t'5
  | "affine" =>
    let t'7 ← (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes
    return Gen.iso19111.model.CoordinateSystem.Affine t'7
  | "vertical" =>
    let t'9 ← (Gen.iso19111.json.one_axis (α := α)) axes
    return Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'9 } : (Gen.iso19111.model.VerticalCS α))
  | "parametric" =>
    let t'11 ← (Gen.iso19111.json.one_axis (α := α)) axes
    return Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'11 } : (Gen.iso19111.niche.ParametricCS α))
  | "temporaldatetime" =>
    let t'13 ← (Gen.iso19111.json.temporal_cs (α := α)) axes Gen.iso19111.niche.TemporalCsKind.DateTime
    return Gen.iso19111.model.CoordinateSystem.Temporal t'13
  | "temporalcount" =>
    let t'15 ← (Gen.iso19111.json.temporal_cs (α := α)) axes Gen.iso19111.niche.TemporalCsKind.Count
    return Gen.iso19111.model.CoordinateSystem.Temporal t'15
  | "temporalmeasure" =>
    let t'17 ← (Gen.iso19111.json.temporal_cs (α := α)) axes Gen.iso19111.niche.TemporalCsKind.Measure
    return Gen.iso19111.model.CoordinateSystem.Temporal t'17
  | _ =>
    throw ((Gen.iso19111.json.invalid (α := α)) ("PROJJSON coordinate system subtype " ++ subtype ++ " is not imported"))

def Gen.iso19111.json.read_cs_object {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)) := do
  let t'1 ← (Gen.iso19111.json.child_object (α := α)) object "coordinate_system"
  (Gen.iso19111.json.read_coordinate_system (α := α)) t'1

def Gen.iso19111.json.read_meridian {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.PrimeMeridian α)) := do
  let t'1 ← (Gen.iso19111.json.required_str (α := α)) object "name"
  let name := t'1
  let longitude := ((Gen.crs_text.Object.get (α := α) object "longitude").bind (Gen.crs_text.Value.as_f64 (α := α))).getD (0.0 : α)
  return ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, longitude := (Gen.iso19111.model.Measure.angle (α := α)) longitude } : (Gen.iso19111.model.PrimeMeridian α))

def Gen.iso19111.json.read_ellipsoidal_cs {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.EllipsoidalCS α)) := do
  let some axes := (Gen.crs_text.Object.get (α := α) object "axis").bind (Gen.crs_text.Value.as_array (α := α))
    | return (Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  let mut built : (Array (Gen.iso19111.model.Axis α)) := #[]
  for axis in axes do
    let some axis'1 := Gen.crs_text.Value.as_object (α := α) axis
      | continue
    let t'3 ← (Gen.iso19111.json.read_axis (α := α)) axis'1 (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
    built := built.push t'3
  if ((Int.ofNat built.size) = (2 : Int)) ∨ ((Int.ofNat built.size) = (3 : Int)) then
    return ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := built } : (Gen.iso19111.model.EllipsoidalCS α))
  else
    return (Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))

def Gen.iso19111.json.read_cartesian_cs {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CartesianCS α)) := do
  let some axes := (Gen.crs_text.Object.get (α := α) object "axis").bind (Gen.crs_text.Value.as_array (α := α))
    | return (Gen.iso19111.model.CartesianCS.create_easting_northing (α := α)) (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
  let mut built : (Array (Gen.iso19111.model.Axis α)) := #[]
  for axis in axes do
    let some axis'1 := Gen.crs_text.Value.as_object (α := α) axis
      | continue
    let t'3 ← (Gen.iso19111.json.read_axis (α := α)) axis'1 (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
    built := built.push t'3
  (Gen.iso19111.model.CartesianCS.create (α := α)) built

def Gen.iso19111.json.parameter_unit {α : Type} [Num α] (method : Gen.iso19111.parammap.MethodMap) (name : String) (identifier : (Option Gen.iso19111.model.Identifier)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.UnitOfMeasure α)) := do
  let code := identifier.bind (fun (identifier'1 : Gen.iso19111.model.Identifier) => (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.Identifier.code' (α := α) identifier'1)).toOption)
  let found := method.params.find? (fun (param : Gen.iso19111.parammap.ParamMap) => ((Option.map (fun (code'2 : Int) => (decide (code'2 ≠ (0 : Int))) && (decide (param.epsg_code = code'2))) code).getD false) || ((Gen.iso19111.json.same_token (α := α)) param.wkt2_name name))
  let some param := found
    | throw (Gen.iso19111.model.FactoryError.Invalid ("PROJJSON parameter " ++ name ++ " has no unit"))
  let mut t'3 : (Gen.iso19111.model.UnitOfMeasure α) := default
  match param.unit with
  | Gen.iso19111.model.UnitKind.Linear =>
    t'3 := Gen.iso19111.model.UnitOfMeasure.metre (α := α)
  | Gen.iso19111.model.UnitKind.Angular =>
    t'3 := Gen.iso19111.model.UnitOfMeasure.degree (α := α)
  | Gen.iso19111.model.UnitKind.Scale =>
    t'3 := Gen.iso19111.model.UnitOfMeasure.unity (α := α)
  | Gen.iso19111.model.UnitKind.Time | Gen.iso19111.model.UnitKind.None | Gen.iso19111.model.UnitKind.Unknown | Gen.iso19111.model.UnitKind.Parametric =>
    throw (Gen.iso19111.model.FactoryError.Invalid ("PROJJSON parameter " ++ name ++ " has no unit"))
  return t'3

def Gen.iso19111.json.geographic_dimension {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option Int) :=
  match crs with | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => some (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) | _ => none

def Gen.iso19111.json.write_method {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (method : (Gen.iso19111.model.OperationMethod α)) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.key (α := α) writer "name"
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.string (α := α) writer (Gen.iso19111.model.OperationMethod.name' (α := α) method)
  writer := t'6
  if (¬ ((Gen.iso19111.model.OperationMethod.code_space' (α := α) method).isEmpty = true)) ∧ (¬ ((Gen.iso19111.model.OperationMethod.code' (α := α) method).isEmpty = true)) then
    let t'8 := Gen.iso19111.json.write_id_code (α := α) writer (Gen.iso19111.model.OperationMethod.code_space' (α := α) method) (Gen.iso19111.model.OperationMethod.code' (α := α) method)
    writer := t'8
  let t'10 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'10
  return writer

def Gen.iso19111.json.interpolation_parameter {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) : (Option (Gen.iso19111.model.Parameter α)) := do
  let t'1 ← Gen.iso19111.model.Conversion.interpolation_crs (α := α) conversion
  let crs := t'1
  let already := (Gen.iso19111.model.Conversion.parameters' (α := α) conversion).any (fun (parameter : (Gen.iso19111.model.Parameter α)) => (decide ((Gen.iso19111.model.Parameter.code_space' (α := α) parameter) = "EPSG")) && (match Gen.iso19111.model.Parameter.code' (α := α) parameter with | "1048" | "1037" => true | _ => false))
  if already = true then
    return (← none)
  let t'2 ← (Gen.iso19111.model.Crs.authority_code (α := α) crs "EPSG").bind (fun (identifier : Gen.iso19111.model.Identifier) => (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) (Gen.iso19111.model.Identifier.code' (α := α) identifier)).toOption)
  let code := t'2
  let (name, parameter_code) := if (Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion)) = "1046" then ("EPSG code for Horizontal CRS", "1037") else ("EPSG code for Interpolation CRS", "1048")
  some ({ name := name, code_space := "EPSG", code := parameter_code, value := Gen.iso19111.model.ParameterValue.Integer code } : (Gen.iso19111.model.Parameter α))

def Gen.iso19111.json.dynamic_model {α : Type} [Num α] (datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) : (Option String) :=
  (datum.filter (fun (datum'1 : (Gen.iso19111.model.GeodeticReferenceFrame α)) => (Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch (α := α) datum'1).isSome)).bind (Gen.iso19111.model.GeodeticReferenceFrame.deformation_model' (α := α))

def Gen.iso19111.json.epsg_code_of {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option String) :=
  Option.map (fun (identifier : Gen.iso19111.model.Identifier) => Gen.iso19111.model.Identifier.code' (α := α) identifier) (Gen.iso19111.model.Crs.authority_code (α := α) crs "EPSG")

def Gen.iso19111.json.operation_ident {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Gen.iso19111.json.Ident :=
  (Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.CoordinateOperation.identifiers (α := α) operation)

end ProjModel

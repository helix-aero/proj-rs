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

@[nospecialize] def Gen.iso19111.json.temporal_cs {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) (kind : Gen.iso19111.niche.TemporalCsKind) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.TemporalCS α)) := do
  let t'1 ← (Gen.iso19111.json.one_axis (α := α)) axes
  return ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'1, kind := kind } : (Gen.iso19111.niche.TemporalCS α))

@[nospecialize] def Gen.iso19111.json.read_coordinate_system {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)) := do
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

@[nospecialize] def Gen.iso19111.json.read_cs_object {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)) := do
  let t'1 ← (Gen.iso19111.json.child_object (α := α)) object "coordinate_system"
  (Gen.iso19111.json.read_coordinate_system (α := α)) t'1

@[nospecialize] def Gen.iso19111.json.read_ellipsoidal_cs {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.EllipsoidalCS α)) := do
  let some axes := (Gen.crs_text.Object.get (α := α) object "axis").bind (Gen.crs_text.Value.as_array (α := α))
    | return (Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  let mut built : (Array (Gen.iso19111.model.Axis α)) := #[]
  for axis in axes do
    let t'1 ← Rs.okOr (Gen.crs_text.Value.as_object (α := α) axis) ((fun (_ : Unit) => Gen.iso19111.json.not_an_axis (α := α)) ())
    let axis'2 := t'1
    let t'3 ← (Gen.iso19111.json.read_axis (α := α)) axis'2 (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
    built := built.push t'3
  if ((Int.ofNat built.size) = (2 : Int)) ∨ ((Int.ofNat built.size) = (3 : Int)) then
    return ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := built } : (Gen.iso19111.model.EllipsoidalCS α))
  else
    return (Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))

@[nospecialize] def Gen.iso19111.json.read_cartesian_cs {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CartesianCS α)) := do
  let some axes := (Gen.crs_text.Object.get (α := α) object "axis").bind (Gen.crs_text.Value.as_array (α := α))
    | return (Gen.iso19111.model.CartesianCS.create_easting_northing (α := α)) (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
  let mut built : (Array (Gen.iso19111.model.Axis α)) := #[]
  for axis in axes do
    let t'1 ← Rs.okOr (Gen.crs_text.Value.as_object (α := α) axis) ((fun (_ : Unit) => Gen.iso19111.json.not_an_axis (α := α)) ())
    let axis'2 := t'1
    let t'3 ← (Gen.iso19111.json.read_axis (α := α)) axis'2 (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
    built := built.push t'3
  (Gen.iso19111.model.CartesianCS.create (α := α)) built

@[nospecialize] def Gen.iso19111.json.parameter_unit {α : Type} [Num α] (method : Gen.iso19111.parammap.MethodMap) (name : String) (identifier : (Option Gen.iso19111.model.Identifier)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.UnitOfMeasure α)) := do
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

@[nospecialize] def Gen.iso19111.json.geographic_dimension {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option Int) :=
  match crs with | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => some (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) | _ => none

@[nospecialize] def Gen.iso19111.json.write_method {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (method : (Gen.iso19111.model.OperationMethod α)) : Gen.iso19111.json.Writer := Id.run do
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

@[nospecialize] def Gen.iso19111.json.dynamic_model {α : Type} [Num α] (datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) : (Option String) :=
  (datum.filter (fun (datum'1 : (Gen.iso19111.model.GeodeticReferenceFrame α)) => (Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch (α := α) datum'1).isSome)).bind (Gen.iso19111.model.GeodeticReferenceFrame.deformation_model' (α := α))

@[nospecialize] def Gen.iso19111.json.operation_ident {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Gen.iso19111.json.Ident :=
  (Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.CoordinateOperation.identifiers (α := α) operation)

@[nospecialize] def Gen.iso19111.json.epsg_code_of {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option String) :=
  Option.map (fun (identifier : Gen.iso19111.model.Identifier) => Gen.iso19111.model.Identifier.code' (α := α) identifier) (Gen.iso19111.model.Crs.authority_code (α := α) crs "EPSG")

end ProjModel

-- Written by formal/extract from src/iso19111/wkt.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.parammap.s01
import ProjModel.Gen.iso19111.projstring.s01
import ProjModel.Gen.iso19111.wkt.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt.lookup_method {α : Type} [Num α] (method : (Gen.iso19111.model.OperationMethod α)) : (Option Gen.iso19111.parammap.MethodMap) :=
  (let code := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) method.code).toOption.getD (0 : Int); (Gen.iso19111.parammap.PROJECTION_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap)).find? (fun (mapped : Gen.iso19111.parammap.MethodMap) => ((decide (code ≠ (0 : Int))) && (decide (mapped.epsg_code = code))) || ((Gen.iso19111.wkt.names_match (α := α)) mapped.wkt2_name method.name)))

@[nospecialize] def Gen.iso19111.wkt.wkt1_method_name {α : Type} [Num α] (method : (Gen.iso19111.model.OperationMethod α)) : (Except Gen.iso19111.model.FactoryError String) := do
  if (Rs.startsWith method.name (Rs.pStr "PROJ ")) = true then
    return "custom_proj4"
  if method.name = "Geostationary Satellite (Sweep X)" then
    return "Geostationary_Satellite"
  match (Gen.iso19111.wkt.lookup_method (α := α)) method with
  | some mapped =>
    return (← Rs.okOr (Option.map (fun (x__ : String) => x__) mapped.wkt1_name) (Gen.iso19111.model.FactoryError.Format ("Unsupported conversion method: " ++ mapped.wkt2_name)))
  | _ =>
    pure ()
  return Rs.replace method.name (Rs.pChar ' ') "_"

@[nospecialize] def Gen.iso19111.wkt.omitted_zero_parameter {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (parameter : (Gen.iso19111.model.Parameter α)) : Bool :=
  (let zero := match parameter.value with | Gen.iso19111.model.ParameterValue.Measure measure => (if (Num.eq (Gen.iso19111.model.Measure.si_value (α := α) measure) (0.0 : α)) then true else (match parameter.value with | _ => false)) | _ => (match parameter.value with | _ => false); match (conversion.method.code, parameter.code) with | ("1028", "8801") | ("1029", "8801") => zero | ("9838", "8806") | ("9838", "8807") => zero | _ => false)

@[nospecialize] def Gen.iso19111.wkt.parameter_number {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (code : String) : (Except Gen.iso19111.model.FactoryError α) :=
  Rs.okOr ((conversion.parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => decide (parameter.code = code))).bind (fun (parameter : (Gen.iso19111.model.Parameter α)) => match parameter.value with | Gen.iso19111.model.ParameterValue.Measure measure => some (match measure.unit.kind with | Gen.iso19111.model.UnitKind.Angular => Gen.iso19111.model.Measure.convert_to (α := α) measure (Gen.iso19111.model.UnitOfMeasure.degree (α := α)) | Gen.iso19111.model.UnitKind.Linear => Gen.iso19111.model.Measure.si_value (α := α) measure | _ => measure.value) | _ => none)) (Gen.iso19111.model.FactoryError.Format ("missing conversion parameter " ++ code))

@[nospecialize] def Gen.iso19111.wkt.wkt1_parameter_name {α : Type} [Num α] (method : (Option Gen.iso19111.parammap.MethodMap)) (parameter : (Gen.iso19111.model.Parameter α)) : (Option String) := Id.run do
  match method with
  | some method'1 =>
    let code := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) parameter.code).toOption.getD (0 : Int)
    let found := if code ≠ (0 : Int) then ((method'1.params.find? (fun (param : Gen.iso19111.parammap.ParamMap) => decide (param.epsg_code = code))).or (method'1.params.find? (fun (param : Gen.iso19111.parammap.ParamMap) => (Gen.iso19111.wkt.names_match (α := α)) param.wkt2_name parameter.name))) else (method'1.params.find? (fun (param : Gen.iso19111.parammap.ParamMap) => (Gen.iso19111.wkt.names_match (α := α)) param.wkt2_name parameter.name))
    match found with
    | some param =>
      return Option.map (fun (x__ : String) => x__) param.wkt1_name
    | _ =>
      pure ()
  | _ =>
    pure ()
  return some parameter.name

@[nospecialize] def Gen.iso19111.wkt.inverted_method {α : Type} [Num α] (method : (Gen.iso19111.model.OperationMethod α)) : (Gen.iso19111.model.OperationMethod α) :=
  ({ name := "Inverse of " ++ method.name, code_space := "INVERSE(" ++ method.code_space ++ ")", code := method.code, parameters := method.parameters } : (Gen.iso19111.model.OperationMethod α))

@[nospecialize] def Gen.iso19111.wkt.geodetic_meridian {α : Type} [Num α] (datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) (ensemble : (Option (Gen.iso19111.model.DatumEnsemble α))) : (Option (Gen.iso19111.model.PrimeMeridian α)) := Id.run do
  match datum with
  | some datum'1 =>
    return some (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) datum'1)
  | _ =>
    pure ()
  return ensemble.bind (fun (ensemble'4 : (Gen.iso19111.model.DatumEnsemble α)) => (Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble'4).findSome? (fun (member : (Gen.iso19111.model.Datum α)) => match member with | Gen.iso19111.model.Datum.Geodetic frame => some (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) frame) | _ => none))

@[nospecialize] def Gen.iso19111.wkt.geographic_without_height {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let mut flat := crs
  flat := ({ flat with coordinate_system := ({ flat.coordinate_system with axes := Rs.slice flat.coordinate_system.axes 0 (2 : Int) } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  flat := ({ flat with identified := ({ flat.identified with allow_non_conformant_wkt1 := false } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
  flat := ({ flat with identified := ({ flat.identified with original_compound := none } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
  return flat

@[nospecialize] def Gen.iso19111.wkt.base_angular_unit {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) : (Gen.iso19111.model.UnitOfMeasure α) :=
  (let axes := match crs with | Gen.iso19111.model.GeodeticCRS.Geographic crs'1 => Gen.iso19111.model.EllipsoidalCS.axes' (α := α) crs'1.coordinate_system | Gen.iso19111.model.GeodeticCRS.Geocentric crs'2 => Gen.iso19111.model.CartesianCS.axes' (α := α) crs'2.coordinate_system | Gen.iso19111.model.GeodeticCRS.Spherical crs'3 => Gen.iso19111.model.SphericalCS.axes' (α := α) crs'3.coordinate_system; (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.Axis.unit' (α := α) axis) (Rs.getO axes 0)).getD (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))

@[nospecialize] def Gen.iso19111.wkt.loses_authalic_sphere {α : Type} [Num α] (crs : (Gen.iso19111.model.ProjectedCRS α)) : Bool :=
  (let method := Gen.iso19111.model.Conversion.method' (α := α) crs.conversion; ((decide ((Gen.iso19111.model.OperationMethod.code_space' (α := α) method) = "EPSG")) && (decide ((Gen.iso19111.model.OperationMethod.code' (α := α) method) = "1027"))) && ((Option.map (fun (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) => !(Gen.iso19111.model.Ellipsoid.is_sphere (α := α) ellipsoid)) (Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) crs))).getD false))

@[nospecialize] def Gen.iso19111.wkt.writes_wkt1_axes {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) (method : (Gen.iso19111.model.OperationMethod α)) : Bool :=
  (let east_north := ((decide ((Int.ofNat axes.size) ≥ (2 : Int))) && (decide ((Gen.iso19111.model.Axis.direction' (α := α) (Rs.idx axes (0 : Int))) = "east"))) && (decide ((Gen.iso19111.model.Axis.direction' (α := α) (Rs.idx axes (1 : Int))) = "north")); let implied := fun (_ : Unit) => (Option.map (fun (aux : String) => Rs.startsWith aux (Rs.pStr "axis=")) (((Gen.iso19111.wkt.lookup_method (α := α)) method).bind (fun (mapped : Gen.iso19111.parammap.MethodMap) => mapped.proj_aux))).getD false; east_north || (((Gen.iso19111.projstring.reversed_axes (α := α)) axes).isSome && (!(implied ()))))

end ProjModel

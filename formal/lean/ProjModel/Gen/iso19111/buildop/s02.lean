-- Written by formal/extract from src/iso19111/buildop.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.parammap.s01
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.buildop.interpolation_crs_of {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Conversion conversion => Gen.iso19111.model.Conversion.interpolation_crs (α := α) conversion | Gen.iso19111.model.CoordinateOperation.Transformation transformation => Gen.iso19111.model.Transformation.interpolation_crs (α := α) transformation | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => Gen.iso19111.model.ConcatenatedOperation.interpolation_crs (α := α) concatenated

@[nospecialize] def Gen.iso19111.buildop.epsg_code_of_parameter_name {α : Type} [Num α] (name : String) : (Option Int) := Id.run do
  if ((Gen.iso19111.buildop.names_match (α := α)) name "Latitude of origin") = true then
    return some (8801 : Int)
  if ((Gen.iso19111.buildop.names_match (α := α)) name "Scale factor") = true then
    return some (8805 : Int)
  return ((Gen.iso19111.parammap.PROJECTION_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap)) ++ (Gen.iso19111.parammap.OTHER_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap))).findSome? (fun (method : Gen.iso19111.parammap.MethodMap) => method.params.findSome? (fun (param : Gen.iso19111.parammap.ParamMap) => if ((decide (param.epsg_code ≠ (0 : Int))) && ((Gen.iso19111.buildop.names_match (α := α)) param.wkt2_name name)) then some param.epsg_code else none))

@[nospecialize] def Gen.iso19111.buildop.identified_from {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (default_name : String) : (Gen.iso19111.model.Identified α) := Id.run do
  let mut identified : (Gen.iso19111.model.Identified α) := (Gen.iso19111.model.Identified.named (α := α)) (props.name.getD default_name)
  match (props.code_space, props.code) with
  | (some space, some code) =>
    identified := Gen.iso19111.model.Identified.with_id (α := α) identified space code
  | _ =>
    pure ()
  identified := ({ identified with remarks := props.remarks } : (Gen.iso19111.model.Identified α))
  return identified

@[nospecialize] def Gen.iso19111.buildop.mapped_method {α : Type} [Num α] (mapped : Gen.iso19111.parammap.MethodMap) (values : (Array (Gen.iso19111.model.ParameterValue α))) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.OperationMethod α) × (Array (Gen.iso19111.model.Parameter α)))) := do
  if (Int.ofNat values.size) ≠ (Int.ofNat mapped.params.size) then
    throw (Gen.iso19111.model.FactoryError.Invalid "Inconsistent number of parameters and parameter values")
  let parameters := (mapped.params.zip values).map (fun ((param, value) : (Gen.iso19111.parammap.ParamMap × (Gen.iso19111.model.ParameterValue α))) => ({ name := param.wkt2_name, code_space := if param.epsg_code = (0 : Int) then "" else "EPSG", code := if param.epsg_code = (0 : Int) then "" else (toString param.epsg_code), value := value } : (Gen.iso19111.model.Parameter α)))
  let method_code := if mapped.epsg_code = (0 : Int) then "" else (toString mapped.epsg_code)
  let method_space := if method_code.isEmpty = true then "" else "EPSG"
  let method := (Gen.iso19111.model.OperationMethod.named_code (α := α)) mapped.wkt2_name method_space method_code
  return (method, parameters)

@[nospecialize] def Gen.iso19111.buildop.adams_measure {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (name : String) : (Option (Gen.iso19111.model.Measure α)) :=
  (conversion.parameters.findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Id.run do
          let same := ((Gen.iso19111.equiv.equivalent_name (α := α)) parameter.name name) || ((Gen.iso19111.equiv.are_equivalent_parameters (α := α)) parameter.name name)
          if ¬ (same = true) then
            return none
          match parameter.value with
          | Gen.iso19111.model.ParameterValue.Measure measure =>
            return some measure
          | _ =>
            return none)))

@[nospecialize] def Gen.iso19111.buildop.adams_degrees {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (name : String) : α :=
  (Option.map (fun (measure : (Gen.iso19111.model.Measure α)) => Gen.iso19111.model.Measure.convert_to (α := α) measure (Gen.iso19111.model.UnitOfMeasure.degree (α := α))) ((Gen.iso19111.buildop.adams_measure (α := α)) conversion name)).getD (0.0 : α)

@[nospecialize] def Gen.iso19111.buildop.adams_metres {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (name : String) : α :=
  (Option.map (Gen.iso19111.model.Measure.si_value (α := α)) ((Gen.iso19111.buildop.adams_measure (α := α)) conversion name)).getD (0.0 : α)

@[nospecialize] def Gen.iso19111.buildop.push_number {α : Type} [Num α] (parts : (Array String)) (name : String) (value : α) : (Array String) := Id.run do
  let mut parts := parts
  parts := parts.push ("+" ++ name ++ "=" ++ ((Gen.iso19111.pipeline.proj_number (α := α)) value))
  return parts

@[nospecialize] def Gen.iso19111.buildop.adams_square_ii_proj {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) : String := Id.run do
  let mut parts := #["+proj=spilhaus"]
  let t'2 := Gen.iso19111.buildop.push_number (α := α) parts "lat_0" ((Gen.iso19111.buildop.adams_degrees (α := α)) conversion "Latitude_Of_Center")
  parts := t'2
  let t'4 := Gen.iso19111.buildop.push_number (α := α) parts "lon_0" ((Gen.iso19111.buildop.adams_degrees (α := α)) conversion "Longitude_Of_Center")
  parts := t'4
  let t'6 := Gen.iso19111.buildop.push_number (α := α) parts "azi" ((Gen.iso19111.buildop.adams_degrees (α := α)) conversion "Azimuth")
  parts := t'6
  let scale := (Option.map (Gen.iso19111.model.Measure.si_value (α := α)) ((Gen.iso19111.buildop.adams_measure (α := α)) conversion "Scale_Factor")).getD (1.0 : α)
  let t'8 := Gen.iso19111.buildop.push_number (α := α) parts "k_0" ((Rs.sqrt2 : α) * scale)
  parts := t'8
  let t'10 := Gen.iso19111.buildop.push_number (α := α) parts "rot" ((Gen.iso19111.buildop.adams_degrees (α := α)) conversion "XY_Plane_Rotation")
  parts := t'10
  let t'12 := Gen.iso19111.buildop.push_number (α := α) parts "x_0" ((Gen.iso19111.buildop.adams_metres (α := α)) conversion "False_Easting")
  parts := t'12
  let t'14 := Gen.iso19111.buildop.push_number (α := α) parts "y_0" ((Gen.iso19111.buildop.adams_metres (α := α)) conversion "False_Northing")
  parts := t'14
  return Rs.join parts " "

@[nospecialize] def Gen.iso19111.buildop.export_proj_based_definition {α : Type} [Num α] (text : String) (direction : Gen.iso19111.buildop.ProjBasedDirection) : (Except Gen.iso19111.model.FactoryError String) := do
  let normalized := Rs.join (Rs.words text) " "
  if (normalized.isEmpty = true) ∨ (normalized = "+proj=noop") then
    return "+proj=noop"
  match direction with
  | Gen.iso19111.buildop.ProjBasedDirection.Forward =>
    return normalized
  | _ =>
    pure ()
  let mut formatter := (Gen.iso19111.pipeline.PipelineFormatter.with_grid_names (α := α)) #[]
  let t'4 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'4
  let t'6 := Gen.iso19111.pipeline.PipelineFormatter.ingest_proj_string (α := α) formatter normalized
  formatter := t'6
  let t'8 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'8
  return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter Gen.iso19111.pipeline.ProjLines.Single

@[nospecialize] def Gen.iso19111.buildop.lookup_method {α : Type} [Num α] (method : (Gen.iso19111.model.OperationMethod α)) : (Option Gen.iso19111.parammap.MethodMap) := Id.run do
  let code := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) method.code).toOption.getD (0 : Int)
  if code ≠ (0 : Int) then
    let named := ((Gen.iso19111.parammap.PROJECTION_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap)) ++ (Gen.iso19111.parammap.OTHER_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap))).find? (fun (mapped : Gen.iso19111.parammap.MethodMap) => (decide (mapped.epsg_code = code)) && ((Gen.iso19111.buildop.names_match (α := α)) mapped.wkt2_name method.name))
    if named.isSome = true then
      return named
    match (Gen.iso19111.parammap.method_by_code (α := α)) code with
    | some mapped =>
      return some mapped
    | _ =>
      pure ()
  return (Gen.iso19111.parammap.method_by_name (α := α)) method.name

@[nospecialize] def Gen.iso19111.buildop.find_for_validate {α : Type} [Num α] (method : (Gen.iso19111.model.OperationMethod α)) : (Option Gen.iso19111.parammap.MethodMap) :=
  (let code := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) method.code).toOption.getD (0 : Int); let find := fun (table : (Array Gen.iso19111.parammap.MethodMap)) => (let known := fun (_ : Unit) => table.filter (fun (mapped : Gen.iso19111.parammap.MethodMap) => decide (mapped.epsg_code ≠ (Gen.iso19111.buildop.US_GTX_METHOD (α := α) : Int))); let by_code := if code ≠ (0 : Int) then ((known ()).find? (fun (mapped : Gen.iso19111.parammap.MethodMap) => decide (mapped.epsg_code = code))) else none; by_code.or ((known ()).find? (fun (mapped : Gen.iso19111.parammap.MethodMap) => (Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) mapped.wkt2_name method.name))); (find (Gen.iso19111.parammap.PROJECTION_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap))).or (find (Gen.iso19111.parammap.OTHER_METHODS (α := α) : (Array Gen.iso19111.parammap.MethodMap))))

@[nospecialize] def Gen.iso19111.buildop.validate_method_parameters {α : Type} [Num α] (method : (Gen.iso19111.model.OperationMethod α)) (parameters : (Array (Gen.iso19111.model.Parameter α))) : (Array String) := Id.run do
  let some mapped := (Gen.iso19111.buildop.find_for_validate (α := α)) method
    | return #["Unknown method " ++ (Gen.iso19111.model.OperationMethod.name' (α := α) method)]
  let mut messages : (Array String) := #[]
  if mapped.wkt2_name ≠ (Gen.iso19111.model.OperationMethod.name' (α := α) method) then
    if ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) mapped.wkt2_name (Gen.iso19111.model.OperationMethod.name' (α := α) method)) = true then
      messages := messages.push ("Method name " ++ (Gen.iso19111.model.OperationMethod.name' (α := α) method) ++ " is equivalent to official " ++ mapped.wkt2_name ++ " but not strictly equal")
    else
      messages := messages.push ("Method name " ++ (Gen.iso19111.model.OperationMethod.name' (α := α) method) ++ ", matched to " ++ mapped.wkt2_name ++ ", through its EPSG code has not an equivalent name")
  let method_code := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) method.code).toOption.getD (0 : Int)
  if (method_code ≠ (0 : Int)) ∧ (method_code ≠ mapped.epsg_code) then
    messages := messages.push ("Method of EPSG code " ++ (toString method_code) ++ " does not match official code (" ++ (toString mapped.epsg_code) ++ ")")
  let mut matched := Array.replicate (Int.toNat (Int.ofNat parameters.size)) false
  for param in mapped.params do
    let found := (parameters.findIdx? (fun (have' : (Gen.iso19111.model.Parameter α)) => (let have_code := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) have'.code).toOption.getD (0 : Int); ((decide (param.epsg_code ≠ (0 : Int))) && (decide (have_code = param.epsg_code))) || (Rs.eqIgnoreCase have'.name param.wkt2_name)))).map Int.ofNat
    let some index := found
      | let equidistant := decide ((method_code = (1028 : Int)) ∨ (method_code = (1029 : Int)))
        if ¬ ((equidistant = true) ∧ (param.epsg_code = (8801 : Int))) then
          messages := messages.push ("Cannot find expected parameter " ++ param.wkt2_name)
        continue
    matched := Rs.setIdx matched index true
    let have' := Rs.idx parameters index
    if param.wkt2_name ≠ have'.name then
      if (Rs.eqIgnoreCase have'.name param.wkt2_name) = true then
        messages := messages.push ("Parameter name " ++ have'.name ++ " is equivalent to official " ++ param.wkt2_name ++ " but not strictly equal")
      else
        messages := messages.push ("Parameter name " ++ have'.name ++ ", matched to " ++ param.wkt2_name ++ ", through its EPSG code has not an equivalent name")
    let have_code := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) have'.code).toOption.getD (0 : Int)
    if (have_code ≠ (0 : Int)) ∧ (have_code ≠ param.epsg_code) then
      messages := messages.push ("Parameter of EPSG code " ++ (toString have_code) ++ " does not match official code (" ++ (toString param.epsg_code) ++ ")")
  for (index, have') in parameters.mapIdx fun k x => ((k : Int), x) do
    if (Rs.idx matched index) = true then
      continue
    let have_code := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) have'.code).toOption.getD (0 : Int)
    let known := mapped.params.any (fun (param : Gen.iso19111.parammap.ParamMap) => ((decide (param.epsg_code ≠ (0 : Int))) && (decide (have_code = param.epsg_code))) || (Rs.eqIgnoreCase have'.name param.wkt2_name))
    if ¬ (known = true) then
      messages := messages.push ("Parameter " ++ have'.name ++ " found but not expected for this method")
  return messages

end ProjModel

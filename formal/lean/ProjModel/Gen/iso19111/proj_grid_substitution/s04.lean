-- Written by formal/extract from src/iso19111/proj_grid_substitution.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound.s03
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.proj_grid_substitution.s00
import ProjModel.Gen.iso19111.proj_grid_substitution.s01
import ProjModel.Gen.iso19111.proj_grid_substitution.s02
import ProjModel.Gen.iso19111.proj_grid_substitution.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.proj_grid_substitution.geocentric_grid {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Transformation α))) := do
  if ((Gen.iso19111.proj_grid_substitution.epsg_method_code (α := α)) transformation) ≠ (Gen.iso19111.proj_grid_substitution.METHOD_GEOCENTRIC_TRANSLATIONS_BY_GRID_IGN (α := α) : Int) then
    return none
  let some filename := (Gen.iso19111.proj_grid_substitution.file_value (α := α)) transformation (Gen.iso19111.proj_grid_substitution.PARAMETER_GEOCENTRIC_TRANSLATION_FILE (α := α) : Int) (Gen.iso19111.proj_grid_substitution.NAME_GEOCENTRIC_TRANSLATION_FILE (α := α) : String)
    | return none
  let t'1 ← Gen.iso19111.factory.DatabaseContext.proj_grid_alternative_format (α := α) db filename
  let some (proj_filename, u_format, inverse) := t'1
    | return none
  if (inverse = true) ∨ (filename = proj_filename) then
    return none
  let method := Gen.iso19111.model.Transformation.method' (α := α) transformation
  let method'2 := (Gen.iso19111.model.OperationMethod.named_code (α := α)) (Gen.iso19111.model.OperationMethod.name' (α := α) method) (Gen.iso19111.model.OperationMethod.code_space' (α := α) method) (Gen.iso19111.model.OperationMethod.code' (α := α) method)
  return some ((Gen.iso19111.proj_grid_substitution.similar_operation (α := α)) transformation method'2 #[(Gen.iso19111.proj_grid_substitution.epsg_parameter (α := α)) (Gen.iso19111.proj_grid_substitution.PARAMETER_GEOCENTRIC_TRANSLATION_FILE (α := α) : Int) (Gen.iso19111.proj_grid_substitution.NAME_GEOCENTRIC_TRANSLATION_FILE (α := α) : String) proj_filename] transformation.source transformation.target)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.geoid_model {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Transformation α))) := do
  if ¬ (((Gen.iso19111.bound.is_gravity_related_height (α := α)) transformation) = true) then
    return none
  let some filename := (Gen.iso19111.proj_grid_substitution.file_value (α := α)) transformation (Gen.iso19111.proj_grid_substitution.PARAMETER_GEOID_CORRECTION_FILENAME (α := α) : Int) (Gen.iso19111.proj_grid_substitution.NAME_GEOID_CORRECTION_FILENAME (α := α) : String)
    | return none
  let t'1 ← Gen.iso19111.factory.DatabaseContext.proj_grid_alternative_format (α := α) db filename
  let some (proj_filename, u_format, inverse) := t'1
    | return none
  if (inverse = true) ∨ (filename = proj_filename) then
    return none
  let method := Gen.iso19111.model.Transformation.method' (α := α) transformation
  let method'2 := (Gen.iso19111.model.OperationMethod.named_code (α := α)) (Gen.iso19111.model.OperationMethod.name' (α := α) method) (Gen.iso19111.model.OperationMethod.code_space' (α := α) method) (Gen.iso19111.model.OperationMethod.code' (α := α) method)
  return some ((Gen.iso19111.proj_grid_substitution.similar_operation (α := α)) transformation method'2 #[(Gen.iso19111.proj_grid_substitution.epsg_parameter (α := α)) (Gen.iso19111.proj_grid_substitution.PARAMETER_GEOID_CORRECTION_FILENAME (α := α) : Int) (Gen.iso19111.proj_grid_substitution.NAME_GEOID_CORRECTION_FILENAME (α := α) : String) proj_filename] transformation.source transformation.target)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.horizontal_grid {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Transformation α))) := do
  let method := (Gen.iso19111.proj_grid_substitution.epsg_method_code (α := α)) transformation
  let ntv1 := if method = (Gen.iso19111.proj_grid_substitution.METHOD_NTV1 (α := α) : Int) then ((Gen.iso19111.proj_grid_substitution.file_value (α := α)) transformation (Gen.iso19111.proj_grid_substitution.PARAMETER_LATITUDE_LONGITUDE_DIFFERENCE_FILE (α := α) : Int) (Gen.iso19111.proj_grid_substitution.NAME_LATITUDE_LONGITUDE_DIFFERENCE_FILE (α := α) : String)) else none
  let ntv2 := if method = (Gen.iso19111.proj_grid_substitution.METHOD_NTV2 (α := α) : Int) then ((Gen.iso19111.proj_grid_substitution.file_value (α := α)) transformation (Gen.iso19111.proj_grid_substitution.PARAMETER_LATITUDE_LONGITUDE_DIFFERENCE_FILE (α := α) : Int) (Gen.iso19111.proj_grid_substitution.NAME_LATITUDE_LONGITUDE_DIFFERENCE_FILE (α := α) : String)) else none
  let las := if (decide ((method = (Gen.iso19111.proj_grid_substitution.METHOD_NADCON (α := α) : Int)) ∨ (method = (Gen.iso19111.proj_grid_substitution.METHOD_NADCON5_2D (α := α) : Int)) ∨ (method = (Gen.iso19111.proj_grid_substitution.METHOD_NADCON5_3D (α := α) : Int)))) = true then (let latitude := (Gen.iso19111.proj_grid_substitution.file_value (α := α)) transformation (Gen.iso19111.proj_grid_substitution.PARAMETER_LATITUDE_DIFFERENCE_FILE (α := α) : Int) (Gen.iso19111.proj_grid_substitution.NAME_LATITUDE_DIFFERENCE_FILE (α := α) : String); let longitude := (Gen.iso19111.proj_grid_substitution.file_value (α := α)) transformation (Gen.iso19111.proj_grid_substitution.PARAMETER_LONGITUDE_DIFFERENCE_FILE (α := α) : Int) (Gen.iso19111.proj_grid_substitution.NAME_LONGITUDE_DIFFERENCE_FILE (α := α) : String); match (latitude, longitude) with | (some latitude'1, some _) => some latitude'1 | _ => none) else none
  let horizontal := (#[ntv1, ntv2, las].filterMap fun x => x).find? (fun (name : String) => !name.isEmpty)
  let some horizontal'2 := horizontal
    | return none
  let t'3 ← Gen.iso19111.factory.DatabaseContext.proj_grid_alternative_format (α := α) db horizontal'2
  let some (proj_filename, proj_format, inverse) := t'3
    | return none
  if horizontal'2 = proj_filename then
    return none
  if proj_format ≠ "GTiff" then
    return none
  let mut replacement := (Gen.iso19111.proj_grid_substitution.gtiff_horizontal (α := α)) transformation method proj_filename
  replacement := ({ replacement with inverted := inverse } : (Gen.iso19111.model.Transformation α))
  return some replacement

@[nospecialize] def Gen.iso19111.proj_grid_substitution.point_motion_grid {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Transformation α))) := do
  if ¬ ((Gen.iso19111.model.Transformation.is_point_motion (α := α) transformation) = true) then
    return none
  let mut t'1 : (Int × String) := default
  let t'2 := (Gen.iso19111.proj_grid_substitution.epsg_method_code (α := α)) transformation
  let part__3 := t'2
  if ((part__3 = (Gen.iso19111.proj_grid_substitution.METHOD_POINT_MOTION_BY_GRID_CANADA_NTV2_VEL (α := α) : Int)) ∨ (part__3 = (Gen.iso19111.proj_grid_substitution.METHOD_POINT_MOTION_GEOG3D_DOMAIN_NEU_VELOCITY_GRID_NTV2_VEL (α := α) : Int))) then
    t'1 := ((Gen.iso19111.proj_grid_substitution.PARAMETER_POINT_MOTION_VELOCITY_GRID_FILE (α := α) : Int), (Gen.iso19111.proj_grid_substitution.NAME_POINT_MOTION_VELOCITY_GRID_FILE (α := α) : String))
  else
    let part__4 := t'2
    if (part__4 = (Gen.iso19111.proj_grid_substitution.METHOD_POINT_MOTION_GEOCEN_DOMAIN_NEU_VELOCITY_GRID_GRAVSOFT (α := α) : Int)) then
      t'1 := ((Gen.iso19111.proj_grid_substitution.PARAMETER_POINT_MOTION_VELOCITY_NORTH_GRID_FILE (α := α) : Int), (Gen.iso19111.proj_grid_substitution.NAME_POINT_MOTION_VELOCITY_NORTH_GRID_FILE (α := α) : String))
    else
      match t'2 with
      | _ =>
        return none
  let (code, name) := t'1
  let some filename := (Gen.iso19111.proj_grid_substitution.file_value (α := α)) transformation code name
    | return none
  let t'5 ← Gen.iso19111.factory.DatabaseContext.proj_grid_alternative_format (α := α) db filename
  let some (proj_filename, u_format, u_inverse) := t'5
    | return none
  if filename = proj_filename then
    return none
  let method := Gen.iso19111.model.Transformation.method' (α := α) transformation
  let method'6 := (Gen.iso19111.model.OperationMethod.named_code (α := α)) (Gen.iso19111.model.OperationMethod.name' (α := α) method) (Gen.iso19111.model.OperationMethod.code_space' (α := α) method) (Gen.iso19111.model.OperationMethod.code' (α := α) method)
  let mut replacement := (Gen.iso19111.proj_grid_substitution.similar_operation (α := α)) transformation method'6 #[(Gen.iso19111.proj_grid_substitution.epsg_parameter (α := α)) code name proj_filename] transformation.source transformation.target
  replacement := ({ replacement with point_motion := true } : (Gen.iso19111.model.Transformation α))
  return some replacement

@[nospecialize] def Gen.iso19111.proj_grid_substitution.single_file_grid {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Transformation α))) := do
  let mut t'1 : (Int × String) := default
  let t'2 := (Gen.iso19111.proj_grid_substitution.epsg_method_code (α := α)) transformation
  let part__3 := t'2
  if ((part__3 = (Gen.iso19111.proj_grid_substitution.METHOD_GEOGRAPHIC3D_OFFSET_BY_VELOCITY_GRID_NTV2_VEL (α := α) : Int)) ∨ (part__3 = (Gen.iso19111.proj_grid_substitution.METHOD_VERTICAL_OFFSET_USING_NEU_VELOCITY_GRID_NTV2_VEL (α := α) : Int)) ∨ (part__3 = (Gen.iso19111.proj_grid_substitution.METHOD_NEW_ZEALAND_DEFORMATION_MODEL (α := α) : Int))) then
    t'1 := ((Gen.iso19111.proj_grid_substitution.PARAMETER_POINT_MOTION_VELOCITY_GRID_FILE (α := α) : Int), (Gen.iso19111.proj_grid_substitution.NAME_POINT_MOTION_VELOCITY_GRID_FILE (α := α) : String))
  else
    let part__4 := t'2
    if ((part__4 = (Gen.iso19111.proj_grid_substitution.METHOD_VERTICAL_OFFSET_BY_TIN_INTERPOLATION_JSON (α := α) : Int)) ∨ (part__4 = (Gen.iso19111.proj_grid_substitution.METHOD_CARTESIAN_GRID_OFFSETS_BY_TIN_INTERPOLATION_JSON (α := α) : Int)) ∨ (part__4 = (Gen.iso19111.proj_grid_substitution.METHOD_GEOGRAPHIC2D_OFFSETS_BY_TIN_INTERPOLATION_JSON (α := α) : Int))) then
      t'1 := ((Gen.iso19111.proj_grid_substitution.PARAMETER_TIN_OFFSET_FILE (α := α) : Int), (Gen.iso19111.proj_grid_substitution.NAME_TIN_OFFSET_FILE (α := α) : String))
    else
      match t'2 with
      | _ =>
        return none
  let (code, name) := t'1
  let some filename := (Gen.iso19111.proj_grid_substitution.file_value (α := α)) transformation code name
    | return none
  let t'5 ← Gen.iso19111.factory.DatabaseContext.proj_grid_alternative_format (α := α) db filename
  let some (proj_filename, u_format, inverse) := t'5
    | return none
  if (inverse = true) ∨ (filename = proj_filename) then
    return none
  return some ((Gen.iso19111.proj_grid_substitution.similar_operation (α := α)) transformation ((Gen.iso19111.proj_grid_substitution.similar_method (α := α)) transformation) #[(Gen.iso19111.proj_grid_substitution.epsg_parameter (α := α)) code name proj_filename] transformation.source transformation.target)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.velocity_grids {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Transformation α))) := do
  let velocity_file := ((Gen.iso19111.proj_grid_substitution.PARAMETER_POINT_MOTION_VELOCITY_GRID_FILE (α := α) : Int), (Gen.iso19111.proj_grid_substitution.NAME_POINT_MOTION_VELOCITY_GRID_FILE (α := α) : String))
  let mut t'1 : (Array (Int × String)) := default
  let t'2 := (Gen.iso19111.proj_grid_substitution.epsg_method_code (α := α)) transformation
  let part__3 := t'2
  if ((part__3 = (Gen.iso19111.proj_grid_substitution.METHOD_POSITION_VECTOR_GEOCENTRIC_AND_GEOCENTRIC_TRANSLATIONS_NEU_VELOCITIES_GTG (α := α) : Int)) ∨ (part__3 = (Gen.iso19111.proj_grid_substitution.METHOD_GEOCENTRIC_TRANSLATIONS_USING_NEU_VELOCITY_GRID_GTG (α := α) : Int))) then
    t'1 := #[velocity_file]
  else
    let part__4 := t'2
    if (part__4 = (Gen.iso19111.proj_grid_substitution.METHOD_GEOCENTRIC_TRANSLATIONS_BY_GRID_GTG_AND_GEOCENTRIC_TRANSLATIONS_NEU_VELOCITIES_GTG (α := α) : Int)) then
      t'1 := #[((Gen.iso19111.proj_grid_substitution.PARAMETER_GEOCENTRIC_TRANSLATION_FILE (α := α) : Int), (Gen.iso19111.proj_grid_substitution.NAME_GEOCENTRIC_TRANSLATION_FILE (α := α) : String)), velocity_file]
    else
      match t'2 with
      | _ =>
        return none
  let files := t'1
  let mut replaced : (Array (Int × String × String)) := #[]
  for (code, name) in files do
    let some filename := (Gen.iso19111.proj_grid_substitution.file_value (α := α)) transformation code name
      | return none
    let t'5 ← Gen.iso19111.factory.DatabaseContext.proj_grid_alternative_format (α := α) db filename
    let some (proj_filename, u_format, inverse) := t'5
      | return none
    if inverse = true then
      return none
    replaced := replaced.push (code, filename, proj_filename)
  if (replaced.all (fun ((_, filename, proj_filename) : (Int × String × String)) => decide (filename = proj_filename))) = true then
    return none
  let parameters := transformation.parameters.map (fun (parameter : (Gen.iso19111.model.Parameter α)) => (let replacement := replaced.find? (fun ((code, _, _) : (Int × String × String)) => (decide (parameter.code_space = "EPSG")) && (decide (parameter.code = (toString code)))); match replacement with | some (_, _, proj_filename) => ({ parameter with value := (Gen.iso19111.model.ParameterValue.filename (α := α)) proj_filename } : (Gen.iso19111.model.Parameter α)) | none => parameter))
  return some ((Gen.iso19111.proj_grid_substitution.similar_operation (α := α)) transformation ((Gen.iso19111.proj_grid_substitution.similar_method (α := α)) transformation) parameters transformation.source transformation.target)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.vertical_grid {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Transformation α))) := do
  let method := (Gen.iso19111.proj_grid_substitution.epsg_method_code (α := α)) transformation
  if (method ≠ (Gen.iso19111.proj_grid_substitution.METHOD_VERTCON (α := α) : Int)) ∧ (¬ (((Gen.iso19111.proj_grid_substitution.REGULAR_VERTICAL_GRID_METHODS (α := α) : (Array Int)).contains method) = true)) then
    return none
  let mut t'1 : (Int × String × String) := default
  match (Gen.iso19111.proj_grid_substitution.file_value (α := α)) transformation (Gen.iso19111.proj_grid_substitution.PARAMETER_VERTICAL_OFFSET_FILE (α := α) : Int) (Gen.iso19111.proj_grid_substitution.NAME_VERTICAL_OFFSET_FILE (α := α) : String) with
  | some filename =>
    t'1 := ((Gen.iso19111.proj_grid_substitution.PARAMETER_VERTICAL_OFFSET_FILE (α := α) : Int), (Gen.iso19111.proj_grid_substitution.NAME_VERTICAL_OFFSET_FILE (α := α) : String), filename)
  | none =>
    match (Gen.iso19111.proj_grid_substitution.file_value (α := α)) transformation (Gen.iso19111.proj_grid_substitution.PARAMETER_GEOID_MODEL_DIFFERENCE_FILE (α := α) : Int) (Gen.iso19111.proj_grid_substitution.NAME_GEOID_MODEL_DIFFERENCE_FILE (α := α) : String) with
    | some filename =>
      t'1 := ((Gen.iso19111.proj_grid_substitution.PARAMETER_GEOID_MODEL_DIFFERENCE_FILE (α := α) : Int), (Gen.iso19111.proj_grid_substitution.NAME_GEOID_MODEL_DIFFERENCE_FILE (α := α) : String), filename)
    | none =>
      return none
  let (code, name, filename) := t'1
  let t'2 ← Gen.iso19111.factory.DatabaseContext.proj_grid_alternative_format (α := α) db filename
  let some (proj_filename, u_format, inverse) := t'2
    | return none
  if (inverse = true) ∨ (filename = proj_filename) then
    return none
  let method'3 := Gen.iso19111.model.Transformation.method' (α := α) transformation
  let method'4 := (Gen.iso19111.model.OperationMethod.named_code (α := α)) (Gen.iso19111.model.OperationMethod.name' (α := α) method'3) (Gen.iso19111.model.OperationMethod.code_space' (α := α) method'3) (Gen.iso19111.model.OperationMethod.code' (α := α) method'3)
  return some ((Gen.iso19111.proj_grid_substitution.similar_operation (α := α)) transformation method'4 #[(Gen.iso19111.proj_grid_substitution.epsg_parameter (α := α)) code name proj_filename] transformation.source transformation.target)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.substitute_proj_alternative_grid_names {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Transformation α))) := do
  let t'1 ← (Gen.iso19111.proj_grid_substitution.point_motion_grid (α := α)) transformation db
  match t'1 with
  | some replacement =>
    return some replacement
  | _ =>
    pure ()
  let t'2 ← (Gen.iso19111.proj_grid_substitution.horizontal_grid (α := α)) transformation db
  match t'2 with
  | some replacement =>
    return some replacement
  | _ =>
    pure ()
  let t'3 ← (Gen.iso19111.proj_grid_substitution.geoid_model (α := α)) transformation db
  match t'3 with
  | some replacement =>
    return some replacement
  | _ =>
    pure ()
  let t'4 ← (Gen.iso19111.proj_grid_substitution.vertical_grid (α := α)) transformation db
  match t'4 with
  | some replacement =>
    return some replacement
  | _ =>
    pure ()
  let t'5 ← (Gen.iso19111.proj_grid_substitution.geocentric_grid (α := α)) transformation db
  match t'5 with
  | some replacement =>
    return some replacement
  | _ =>
    pure ()
  let t'6 ← (Gen.iso19111.proj_grid_substitution.single_file_grid (α := α)) transformation db
  match t'6 with
  | some replacement =>
    return some replacement
  | _ =>
    pure ()
  (Gen.iso19111.proj_grid_substitution.velocity_grids (α := α)) transformation db

end ProjModel

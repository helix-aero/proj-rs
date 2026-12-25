-- Written by formal/extract from src/iso19111/proj_grid_substitution.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.proj_grid_substitution.s00
import ProjModel.Gen.iso19111.proj_grid_substitution.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.proj_grid_substitution.epsg_method_code {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) : Int :=
  (let method := Gen.iso19111.model.Transformation.method' (α := α) transformation; if (Gen.iso19111.model.OperationMethod.code_space' (α := α) method) = "EPSG" then ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.OperationMethod.code' (α := α) method)).toOption.getD (0 : Int)) else (0 : Int))

@[nospecialize] def Gen.iso19111.proj_grid_substitution.file_value {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) (code : Int) (name : String) : (Option String) := do
  let by_code := transformation.parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (decide (parameter.code_space = "EPSG")) && (decide (parameter.code = (toString code))))
  let t'1 ← by_code.or (transformation.parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => decide (parameter.name = name)))
  let found := t'1
  match found.value with
  | Gen.iso19111.model.ParameterValue.Filename filename =>
    some filename
  | _ =>
    none

@[nospecialize] def Gen.iso19111.proj_grid_substitution.similar_operation {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) (method : (Gen.iso19111.model.OperationMethod α)) (parameters : (Array (Gen.iso19111.model.Parameter α))) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) : (Gen.iso19111.model.Transformation α) := Id.run do
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) (Gen.iso19111.model.Transformation.name (α := α) transformation)
  identified := ({ identified with identifiers := transformation.identified.identifiers.map (fun (identifier : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.new (α := α)) ("DERIVED_FROM(" ++ (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) ++ ")") (Gen.iso19111.model.Identifier.code' (α := α) identifier)) } : (Gen.iso19111.model.Identified α))
  identified := ({ identified with remarks := transformation.identified.remarks } : (Gen.iso19111.model.Identified α))
  identified := ({ identified with domains := transformation.identified.domains } : (Gen.iso19111.model.Identified α))
  return ({ identified := identified, method := method, parameters := parameters, source := source, target := target, interpolation := transformation.interpolation, accuracy := transformation.accuracy, accuracy_text := transformation.accuracy_text, version := none, point_motion := false, forward := none, ballpark := false, inverted := false, source_epoch := none, target_epoch := none } : (Gen.iso19111.model.Transformation α))

@[nospecialize] def Gen.iso19111.proj_grid_substitution.gtiff_horizontal {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) (method : Int) (proj_filename : String) : (Gen.iso19111.model.Transformation α) :=
  (let method_name := if (decide ((method = (Gen.iso19111.proj_grid_substitution.METHOD_NADCON5_2D (α := α) : Int)) ∨ (method = (Gen.iso19111.proj_grid_substitution.METHOD_NADCON5_3D (α := α) : Int)))) = true then (Gen.iso19111.proj_grid_substitution.GENERAL_SHIFT_GTIFF (α := α) : String) else (Gen.iso19111.bound.HORIZONTAL_SHIFT_GTIFF (α := α) : String); let parameter := if method = (Gen.iso19111.proj_grid_substitution.METHOD_NADCON5_3D (α := α) : Int) then ({ name := (Gen.iso19111.proj_grid_substitution.NAME_LATITUDE_LONGITUDE_ELLIPOISDAL_HEIGHT_DIFFERENCE_FILE (α := α) : String), code_space := "", code := "", value := (Gen.iso19111.model.ParameterValue.filename (α := α)) proj_filename } : (Gen.iso19111.model.Parameter α)) else ((Gen.iso19111.proj_grid_substitution.epsg_parameter (α := α)) (Gen.iso19111.proj_grid_substitution.PARAMETER_LATITUDE_LONGITUDE_DIFFERENCE_FILE (α := α) : Int) (Gen.iso19111.proj_grid_substitution.NAME_LATITUDE_LONGITUDE_DIFFERENCE_FILE (α := α) : String) proj_filename); let method'1 := (Gen.iso19111.model.OperationMethod.named_code (α := α)) method_name "" ""; (Gen.iso19111.proj_grid_substitution.similar_operation (α := α)) transformation method'1 #[parameter] transformation.source transformation.target)

@[nospecialize] def Gen.iso19111.proj_grid_substitution.similar_method {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) : (Gen.iso19111.model.OperationMethod α) :=
  (let method := Gen.iso19111.model.Transformation.method' (α := α) transformation; (Gen.iso19111.model.OperationMethod.named_code (α := α)) (Gen.iso19111.model.OperationMethod.name' (α := α) method) (Gen.iso19111.model.OperationMethod.code_space' (α := α) method) (Gen.iso19111.model.OperationMethod.code' (α := α) method))

end ProjModel

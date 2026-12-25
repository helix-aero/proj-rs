-- Written by formal/extract from src/proj_info.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.engine.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj_info.s00
import ProjModel.Gen.proj_info.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj_info.crs_area_of_use {α : Type} [Num α] (text : String) : (Except Gen.proj.ProjError ((Option (Gen.proj.Area α)) × (Option String))) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.proj.ProjError.UnknownAreaOfUse) (Gen.iso19111.factory.DatabaseContext.create (α := α))
  let db := t'1
  let t'2 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.proj.ProjError.UnknownAreaOfUse) ((Gen.iso19111.json.create_from_user_input (α := α)) text db)
  let crs := t'2
  let some usage := Rs.getO (Gen.iso19111.model.Crs.domains (α := α) crs) 0
    | return (none, none)
  let area := match (Gen.iso19111.model.ObjectDomain.west_bound_longitude (α := α) usage, Gen.iso19111.model.ObjectDomain.south_bound_latitude (α := α) usage, Gen.iso19111.model.ObjectDomain.east_bound_longitude (α := α) usage, Gen.iso19111.model.ObjectDomain.north_bound_latitude (α := α) usage) with | (some west, some south, some east, some north) => some ((Gen.proj.Area.new (α := α)) west south east north) | _ => none
  return (area, Option.map (fun (x__ : String) => x__) (Gen.iso19111.model.ObjectDomain.description (α := α) usage))

@[nospecialize] def Gen.proj_info.operation_definition {α : Type} [Num α] (text : String) (parameters : (Array Gen.engine.ParamUse)) : (Except Gen.proj.ProjError String) := do
  match (Gen.proj_info.lone_init (α := α)) text with
  | some spec =>
    let t'1 ← Except.mapError (fun (_ : Gen.engine.CreateError) => Gen.proj.ProjError.Definition) ((Gen.crs.init_definition (α := α)) spec)
    let expanded := t'1
    return (← (Gen.proj_info.raw_parameters (α := α)) expanded)
  | _ =>
    pure ()
  if parameters.isEmpty = true then
    return (← (Gen.proj_info.parameters_of_operation (α := α)) (Rs.replace text (Rs.pChar ';') " "))
  let used := (parameters.filter (fun (parameter : Gen.engine.ParamUse) => parameter.used)).map (fun (parameter : Gen.engine.ParamUse) => parameter.text)
  match used.findSome? (fun (item : String) => Rs.stripPrefix item (Rs.pStr "datum=")) with
  | some name =>
    if ¬ (((Gen.proj_info.PROJ_DATUMS (α := α) : (Array (String × String × String))).any (fun ((id', _, _) : (String × String × String)) => decide (id' = name))) = true) then
      throw Gen.proj.ProjError.Definition
  | _ =>
    pure ()
  return Rs.join used " "

end ProjModel

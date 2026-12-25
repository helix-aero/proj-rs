-- Written by formal/extract from src/iso19111/json.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.coordinate_metadata.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s02
import ProjModel.Gen.iso19111.json.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.json.dated_crs {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (epoch_text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) := do
  let t'1 ← Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Format "non-numeric value after @") (Rs.parseF epoch_text : Except Unit α)
  let epoch := t'1
  Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.iso19111.model.FactoryError.Format ("CoordinateMetadata::create() failed with: " ++ ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD ""))) ((Gen.iso19111.coordinate_metadata.CoordinateMetadata.create (α := α)) crs epoch db)

@[nospecialize] def Gen.iso19111.json.create_object_from_user_input_with_init_rules {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) (rules : Gen.iso19111.json.InitRules) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) := do
  let text'1 := Rs.trim text
  match Rs.splitOnce text'1 (Rs.pChar '@') with
  | some (crs_text, epoch_text) =>
    match (Gen.iso19111.json.read_user_object (α := α)) text'1 (some db) rules with
    | .ok object =>
      return object
    | _ =>
      pure ()
    let epoch_text'2 := Rs.trimStart epoch_text
    if ¬ (epoch_text'2.isEmpty = true) then
      let t'3 ← (Gen.iso19111.json.read_user_object (α := α)) (Rs.trimEnd crs_text) (some db) rules
      match t'3 with
      | Gen.iso19111.json.UserObject.Crs crs =>
        return (← Except.map Gen.iso19111.json.UserObject.CoordinateMetadata ((Gen.iso19111.json.dated_crs (α := α)) crs epoch_text'2 db))
      | _ =>
        pure ()
  | _ =>
    pure ()
  (Gen.iso19111.json.read_user_object (α := α)) text'1 (some db) rules

@[nospecialize] def Gen.iso19111.json.create_object_from_user_input {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) :=
  (Gen.iso19111.json.create_object_from_user_input_with_init_rules (α := α)) text db Gen.iso19111.json.InitRules.Iso19111

@[nospecialize] def Gen.iso19111.json.create_user_object {α : Type} [Num α] (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (rules : Gen.iso19111.json.InitRules) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) :=
  (Gen.iso19111.json.read_user_object (α := α)) text db rules

@[nospecialize] def Gen.iso19111.json.epsg_identity {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option String)) := do
  let t'1 ← (Gen.iso19111.json.create_from_user_input (α := α)) text db
  let crs := t'1
  match (Gen.iso19111.json.epsg_code_of (α := α)) crs with
  | some code =>
    return some ("EPSG:" ++ code)
  | _ =>
    pure ()
  match crs with
  | Gen.iso19111.model.Crs.Compound compound =>
    let parts := (Gen.iso19111.model.CompoundCRS.components' (α := α) compound).map (Gen.iso19111.json.epsg_code_of (α := α))
    let t'3 := parts
    let part__4 := t'3
    if ((part__4.size = 2) ∧ ((match Rs.idx part__4 0 with | some first => true | _ => false) = true) ∧ ((match Rs.idx part__4 1 with | some second => true | _ => false) = true)) then
      let (first) := (match Rs.idx part__4 0 with | some first => (first) | _ => default : String)
      let (second) := (match Rs.idx part__4 1 with | some second => (second) | _ => default : String)
      return some ("EPSG:" ++ first ++ "+" ++ second)
    else
      match t'3 with
      | _ =>
        pure ()
  | _ =>
    pure ()
  return none

end ProjModel

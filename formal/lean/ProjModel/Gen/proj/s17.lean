-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s02
import ProjModel.Gen.proj.bounds.s00
import ProjModel.Gen.proj.bounds.s01
import ProjModel.Gen.proj.proj_export.s16
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj_info.s00
import ProjModel.Gen.proj_info.s16
import ProjModel.Gen.proj_iso.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.proj.Proj.area_of_use {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError ((Option (Gen.proj.Area α)) × (Option String))) := do
  if (match self.body with | Gen.proj.Body.Single => true | _ => false) = true then
    return (← (Gen.proj_info.crs_area_of_use (α := α)) self.definition)
  throw Gen.proj.ProjError.UnknownAreaOfUse

def Gen.proj.Proj.def' {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError String) := do
  if self.definition.isEmpty = true then
    throw Gen.proj.ProjError.Definition
  match self.body with
  | Gen.proj.Body.Native op =>
    (Gen.proj_info.operation_definition (α := α)) self.definition (Gen.engine.Operation.parameters' (α := α) op)
  | Gen.proj.Body.Single =>
    throw Gen.proj.ProjError.Definition
  | Gen.proj.Body.Iso pipeline =>
    Gen.proj_iso.IsoPipeline.reported_definition (α := α) pipeline

def Gen.proj.Proj.is_noop {α : Type} [Num α] (self : (Gen.proj.Proj α)) : Bool :=
  match self.body with | Gen.proj.Body.Native _ => decide ((Rs.trim self.definition) = "+proj=noop") | Gen.proj.Body.Iso _ => (Option.map (fun (name : String) => decide (name = "noop")) ((Gen.proj.Proj.def' (α := α) self).toOption.bind (Gen.proj_info.proj_name (α := α)))).getD false | Gen.proj.Body.Single => false

def Gen.proj.Proj.bounds {α : Type} [Num α] (self : (Gen.proj.Proj α)) (direction : Gen.proj.Direction) (min' : (Array α)) (max' : (Array α)) (densify_pts : Int) (dims : Gen.proj.bounds.Dims) : (Except Gen.proj.ProjError ((Array α) × (Array α))) := do
  if ¬ ((decide ((0 : Int) ≤ densify_pts) && decide (densify_pts ≤ (10000 : Int))) = true) then
    throw (Gen.proj.ProjError.Conversion "densify_pts must be between 0-10000.")
  if (match self.body with | Gen.proj.Body.Single => true | _ => false) = true then
    throw (Gen.proj.ProjError.Conversion "NULL transformation not allowed.")
  if (Gen.proj.Proj.is_noop (α := α) self) = true then
    return (min', max')
  let t'1 ← Except.mapError (fun (_ : Unit) => Gen.proj.ProjError.Conversion "densify_pts is negative") (if 0 ≤ densify_pts ∧ densify_pts ≤ (2 ^ 64 - 1) then Except.ok densify_pts else Except.error ())
  let densify := t'1
  let opposite := Gen.proj.Direction.opposite (α := α) direction
  let degree_output := Gen.proj.Proj.degree_output (α := α) self direction
  let degree_input := Gen.proj.Proj.degree_output (α := α) self opposite
  if (degree_output = true) ∧ (densify < (2 : Int)) then
    throw (Gen.proj.ProjError.Conversion "densify_pts must be at least 2 if the output is geographic.")
  let mut t'2 : Gen.proj.bounds.Order := default
  if degree_input = true then
    let t'3 ← Gen.proj.Proj.axis_order (α := α) self opposite
    t'2 := t'3
  else
    t'2 := Gen.proj.bounds.Order.LonLat
  let mut t'4 : Gen.proj.bounds.Order := default
  if degree_output = true then
    let t'5 ← Gen.proj.Proj.axis_order (α := α) self direction
    t'4 := t'5
  else
    t'4 := Gen.proj.bounds.Order.LonLat
  let sides := ({ degree_input := degree_input, degree_output := degree_output, input_order := t'2, output_order := t'4, input_geocentric := false } : Gen.proj.bounds.Sides)
  let forward := fun (x : α) (y : α) (z : α) => Gen.proj.Proj.map_or_inf (α := α) self x y z direction
  let backward := fun (x : α) (y : α) (z : α) => Gen.proj.Proj.map_or_inf (α := α) self x y z opposite
  (Gen.proj.bounds.walk (α := α)) forward backward sides min' max' densify dims

def Gen.proj.Proj.definition_in_authority_order {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError String) :=
  match self.body with | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.authority_definition (α := α) pipeline | _ => Gen.proj.Proj.def' (α := α) self

def Gen.proj.Proj.proj_info {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Gen.proj.ProjInfo α) := Id.run do
  if (match self.body with | Gen.proj.Body.Native _ => true | _ => false) = true then
    let definition := (Gen.proj.Proj.def' (α := α) self).toOption
    let id' := definition.bind (Gen.proj_info.proj_name (α := α))
    let description := self.candidate_name.getD (Gen.proj_info.OPERATION_DESCRIPTION (α := α) : String)
    return ({ id' := id', description := some description, definition := definition, has_inverse := Gen.proj.Proj.has_inverse (α := α) self, accuracy := (-1.0 : α) } : (Gen.proj.ProjInfo α))
  let definition := (Gen.proj.Proj.def' (α := α) self).toOption
  let deferred := decide (definition = (some "unavailable until proj_trans is called"))
  let id' := if deferred = true then (some "unknown") else (definition.bind (Gen.proj_info.proj_name (α := α)))
  let description := (let t'1 := self.body; match t'1 with | Gen.proj.Body.Iso _ => (if (deferred = true) then (some "unavailable until proj_trans is called") else (match t'1 with | Gen.proj.Body.Iso pipeline => some (Gen.proj_iso.IsoPipeline.description (α := α) pipeline) | _ => some self.definition)) | _ => (match t'1 with | Gen.proj.Body.Iso pipeline => some (Gen.proj_iso.IsoPipeline.description (α := α) pipeline) | _ => some self.definition))
  return ({ id' := id', description := description, definition := definition, has_inverse := (!deferred) && (Gen.proj.Proj.has_inverse (α := α) self), accuracy := (-1.0 : α) } : (Gen.proj.ProjInfo α))

def Gen.proj.Proj.to_projjson {α : Type} [Num α] (self : (Gen.proj.Proj α)) (multiline : (Option Bool)) (indentation_width : (Option Int)) (schema : (Option String)) : (Except Gen.proj.ProjError String) :=
  (Gen.proj.proj_export.to_projjson (α := α)) self multiline indentation_width schema

def Gen.proj.Proj.transform_bounds_3d {α : Type} [Num α] (self : (Gen.proj.Proj α)) (direction : Gen.proj.Direction) (min' : (Array α)) (max' : (Array α)) (densify_pts : Int) : (Except Gen.proj.ProjError ((Array α) × (Array α))) :=
  Gen.proj.Proj.bounds (α := α) self direction min' max' densify_pts Gen.proj.bounds.Dims.Three

end ProjModel

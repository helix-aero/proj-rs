-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s02
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj_info.s00
import ProjModel.Gen.proj_info.s16
import ProjModel.Gen.proj_iso.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.Proj.area_of_use {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError ((Option (Gen.proj.Area α)) × (Option String))) := do
  if (match self.body with | Gen.proj.Body.Single => true | _ => false) = true then
    return (← (Gen.proj_info.crs_area_of_use (α := α)) self.definition)
  throw Gen.proj.ProjError.UnknownAreaOfUse

@[nospecialize] def Gen.proj.Proj.def' {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError String) := do
  if self.definition.isEmpty = true then
    throw Gen.proj.ProjError.Definition
  match self.body with
  | Gen.proj.Body.Native op =>
    (Gen.proj_info.operation_definition (α := α)) self.definition (Gen.engine.Operation.parameters' (α := α) op)
  | Gen.proj.Body.Single =>
    throw Gen.proj.ProjError.Definition
  | Gen.proj.Body.Iso pipeline =>
    Gen.proj_iso.IsoPipeline.reported_definition (α := α) pipeline

@[nospecialize] def Gen.proj.Proj.is_noop {α : Type} [Num α] (self : (Gen.proj.Proj α)) : Bool :=
  match self.body with | Gen.proj.Body.Native _ => decide ((Rs.trim self.definition) = "+proj=noop") | Gen.proj.Body.Iso _ => (Option.map (fun (name : String) => decide (name = "noop")) ((Gen.proj.Proj.def' (α := α) self).toOption.bind (Gen.proj_info.proj_name (α := α)))).getD false | Gen.proj.Body.Single => false

@[nospecialize] def Gen.proj.Proj.definition_in_authority_order {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError String) :=
  match self.body with | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.authority_definition (α := α) pipeline | _ => Gen.proj.Proj.def' (α := α) self

end ProjModel

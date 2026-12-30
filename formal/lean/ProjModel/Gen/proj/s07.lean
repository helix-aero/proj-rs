-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.network.s02
import ProjModel.Gen.network.s06
import ProjModel.Gen.proj.convert_iter.s06
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s03
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj_meta.s06

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.Proj.convert_iter {α : Type} [Num α] (self : (Gen.proj.Proj α)) (points : (Array (α × α))) : (Gen.proj.convert_iter.ConvertIter α) :=
  (Gen.proj.convert_iter.convert_iter (α := α)) self points

@[nospecialize] def Gen.proj.Proj.coordinate_metadata_create {α : Type} [Num α] (self : (Gen.proj.Proj α)) (epoch : α) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) := do
  if ¬ ((match self.body with | Gen.proj.Body.Single => true | _ => false) = true) then
    throw Gen.proj.ProjCreateError.MetadataObjectCreation
  return (Gen.proj_meta.with_epoch (α := α)) self epoch

@[nospecialize] def Gen.proj.Proj.coordinate_metadata_get_epoch {α : Type} [Num α] (self : (Gen.proj.Proj α)) : α :=
  (Gen.proj_meta.epoch_of (α := α)) self

@[nospecialize] def Gen.proj.ProjBuilder.find_local_file {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (name : String) : (Option String) :=
  ((Gen.network.with_context (α := α)) self.net (fun (_ : Unit) => (Gen.network.find_file (α := α)) name) : (Option String))

end ProjModel

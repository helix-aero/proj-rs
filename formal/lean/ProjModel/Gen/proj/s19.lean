-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.select.s01
import ProjModel.Gen.network.s02
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s03
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj_iso.s18

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.Proj.new_known_crs {α : Type} [Num α] (from' : String) (to : String) (area : (Option (Gen.proj.Area α))) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) := do
  let t'1 ← (Gen.proj.reject_nul (α := α)) from'
  let t'2 ← (Gen.proj.reject_nul (α := α)) to
  let filter := ({ (Gen.iso19111.select.CandidateFilter.NONE (α := α) : (Gen.iso19111.select.CandidateFilter α)) with area_of_interest := (Gen.proj.area_of_interest (α := α)) area } : (Gen.iso19111.select.CandidateFilter α))
  let request : (Gen.iso19111.select.FacadeRequest α) := ({ (Gen.iso19111.select.FacadeRequest.default_options (α := α)) with filter := filter } : (Gen.iso19111.select.FacadeRequest α))
  match (Gen.proj_iso.iso_pipeline_at (α := α)) from' to Gen.proj.ForceOver.No request with
  | some pipeline =>
    return (Gen.proj.built (α := α)) (Gen.proj.Body.Iso pipeline) (from' ++ " -> " ++ to) area
  | _ =>
    pure ()
  throw (Gen.proj.ProjCreateError.ProjError ("no transformation from " ++ from' ++ " to " ++ to ++ ": the selection writes no pipeline for it"))

@[nospecialize] def Gen.proj.Proj.TryFrom_try_from {α : Type} [Num α] (p'0 : (String × String)) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) := do
  let (source_crs, target_crs) := p'0
  (Gen.proj.Proj.new_known_crs (α := α)) source_crs target_crs none

@[nospecialize] def Gen.proj.Proj.create_crs_to_crs_from_pj {α : Type} [Num α] (self : (Gen.proj.Proj α)) (target_crs : (Gen.proj.Proj α)) (area : (Option (Gen.proj.Area α))) (options : (Option (Array String))) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) := do
  let t'1 ← (Gen.proj.crs_to_crs_options (α := α)) options
  let (over, request) := t'1
  let mut request := request
  request := ({ request with filter := ({ request.filter with area_of_interest := (Gen.proj.area_of_interest (α := α)) area } : (Gen.iso19111.select.CandidateFilter α)) } : (Gen.iso19111.select.FacadeRequest α))
  if ¬ ((Gen.proj.Proj.is_single_crs (α := α) self) = true) then
    throw (Gen.proj.ProjCreateError.ProjError "source is not a single CRS")
  if ¬ ((Gen.proj.Proj.is_single_crs (α := α) target_crs) = true) then
    throw (Gen.proj.ProjCreateError.ProjError "target is not a single CRS")
  request := ({ request with epochs := (self.epoch, target_crs.epoch) } : (Gen.iso19111.select.FacadeRequest α))
  match (Gen.proj_iso.iso_pipeline_at (α := α)) self.definition target_crs.definition over request with
  | some pipeline =>
    let mut transform := (Gen.proj.built (α := α)) (Gen.proj.Body.Iso pipeline) (self.definition ++ " -> " ++ target_crs.definition) area
    transform := ({ transform with over := over } : (Gen.proj.Proj α))
    return transform
  | _ =>
    pure ()
  throw (Gen.proj.ProjCreateError.ProjError ("no transformation from " ++ self.definition ++ " to " ++ target_crs.definition ++ ": the selection writes no pipeline for it"))

@[nospecialize] def Gen.proj.ProjBuilder.proj_create_crs_to_crs_from_pj {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (source_crs : (Gen.proj.Proj α)) (target_crs : (Gen.proj.Proj α)) (area : (Option (Gen.proj.Area α))) (options : (Option (Array String))) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) :=
  ((Gen.network.with_context (α := α)) self.net (fun (_ : Unit) => Gen.proj.Proj.create_crs_to_crs_from_pj (α := α) source_crs target_crs area options) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)))

@[nospecialize] def Gen.proj.ProjBuilder.proj_known_crs {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (from' : String) (to : String) (area : (Option (Gen.proj.Area α))) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) :=
  ((Gen.network.with_context (α := α)) self.net (fun (_ : Unit) => (Gen.proj.Proj.new_known_crs (α := α)) from' to area) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)))

end ProjModel

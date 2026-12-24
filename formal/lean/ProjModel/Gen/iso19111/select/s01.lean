-- Written by formal/extract from src/iso19111/select.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.select.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.select.CandidateFilter (α : Type) where
  accuracy : (Option α)
  ballpark : Gen.iso19111.select.Ballpark
  area_of_interest : (Option (Gen.iso19111.model.BoundingBox α))
deriving Inhabited

structure Gen.iso19111.select.SelectionRequest (α : Type) where
  policy : Gen.iso19111.alternatives.BestPolicy
  filter : (Gen.iso19111.select.CandidateFilter α)
  authority : String
  area : (Option (Gen.iso19111.model.ObjectDomain α))
  epochs : ((Option α) × (Option α))
deriving Inhabited

def Gen.iso19111.select.CandidateFilter.NONE {α : Type} [Num α] : (Gen.iso19111.select.CandidateFilter α) :=
  ({ accuracy := none, ballpark := Gen.iso19111.select.Ballpark.Allowed, area_of_interest := none } : (Gen.iso19111.select.CandidateFilter α))

def Gen.iso19111.select.CandidateFilter.beq {α : Type} [Num α] (a b : (Gen.iso19111.select.CandidateFilter α)) : Bool :=
  (match a.accuracy, b.accuracy with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (decide (a.ballpark = b.ballpark)) && (match a.area_of_interest, b.area_of_interest with | some x, some y => (Gen.iso19111.model.BoundingBox.beq (α := α) x y) | none, none => true | _, _ => false)

structure Gen.iso19111.select.PipelineLog where
  creation : (Array Gen.iso19111.alternatives.LogLine)
  first_use : (Option Gen.iso19111.alternatives.LogLine)
deriving Inhabited, Repr, DecidableEq

structure Gen.iso19111.select.Chosen (α : Type) where
  best : (Gen.iso19111.select.BestOperation α)
  log : Gen.iso19111.select.PipelineLog
deriving Inhabited

structure Gen.iso19111.select.FacadeRequest (α : Type) where
  filter : (Gen.iso19111.select.CandidateFilter α)
  policy : Gen.iso19111.alternatives.BestPolicy
  authority : String
  epochs : ((Option α) × (Option α))
deriving Inhabited

def Gen.iso19111.select.FacadeRequest.default_options {α : Type} [Num α] : (Gen.iso19111.select.FacadeRequest α) :=
  ({ filter := (Gen.iso19111.select.CandidateFilter.NONE (α := α) : (Gen.iso19111.select.CandidateFilter α)), policy := Gen.iso19111.alternatives.BestPolicy.Warn, authority := "", epochs := (none, none) } : (Gen.iso19111.select.FacadeRequest α))

opaque Gen.iso19111.select.best_operation_filtered {α : Type} [Num α] (a0 : String) (a1 : String) (a2 : Gen.iso19111.select.OnlyBest) (a3 : (Gen.iso19111.select.CandidateFilter α)) (a4 : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.Chosen α))

def Gen.iso19111.select.best_pipeline_with_authority {α : Type} [Num α] (source : String) (target : String) (only_best : Gen.iso19111.select.OnlyBest) (authority : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.BestOperation α)) :=
  Except.map (fun (chosen : (Gen.iso19111.select.Chosen α)) => chosen.best) ((Gen.iso19111.select.best_operation_filtered (α := α)) source target only_best (Gen.iso19111.select.CandidateFilter.NONE (α := α) : (Gen.iso19111.select.CandidateFilter α)) authority)

def Gen.iso19111.select.best_pipeline_with {α : Type} [Num α] (source : String) (target : String) (only_best : Gen.iso19111.select.OnlyBest) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.BestOperation α)) :=
  (Gen.iso19111.select.best_pipeline_with_authority (α := α)) source target only_best ""

def Gen.iso19111.select.best_pipeline {α : Type} [Num α] (source : String) (target : String) : (Except Gen.iso19111.model.FactoryError (String × Bool)) := do
  let t'1 ← (Gen.iso19111.select.best_pipeline_with (α := α)) source target Gen.iso19111.select.OnlyBest.Off
  match t'1 with
  | Gen.iso19111.select.BestOperation.Pipeline definition lat_or_northing_first _ _ _ =>
    return (definition, lat_or_northing_first)
  | Gen.iso19111.select.BestOperation.MissingGrid message | Gen.iso19111.select.BestOperation.Refused message =>
    throw (Gen.iso19111.model.FactoryError.Format message)

def Gen.iso19111.select.best_pipeline_filtered_with_authority {α : Type} [Num α] (source : String) (target : String) (only_best : Gen.iso19111.select.OnlyBest) (filter : (Gen.iso19111.select.CandidateFilter α)) (authority : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.BestOperation α)) :=
  Except.map (fun (chosen : (Gen.iso19111.select.Chosen α)) => chosen.best) ((Gen.iso19111.select.best_operation_filtered (α := α)) source target only_best filter authority)

def Gen.iso19111.select.best_pipeline_filtered {α : Type} [Num α] (source : String) (target : String) (only_best : Gen.iso19111.select.OnlyBest) (filter : (Gen.iso19111.select.CandidateFilter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.BestOperation α)) :=
  (Gen.iso19111.select.best_pipeline_filtered_with_authority (α := α)) source target only_best filter ""

def Gen.iso19111.select.best_pipeline_logged_with_authority {α : Type} [Num α] (source : String) (target : String) (only_best : Gen.iso19111.select.OnlyBest) (filter : (Gen.iso19111.select.CandidateFilter α)) (authority : String) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.select.BestOperation α) × Gen.iso19111.select.PipelineLog)) :=
  Except.map (fun (chosen : (Gen.iso19111.select.Chosen α)) => (chosen.best, chosen.log)) ((Gen.iso19111.select.best_operation_filtered (α := α)) source target only_best filter authority)

def Gen.iso19111.select.best_pipeline_logged {α : Type} [Num α] (source : String) (target : String) (only_best : Gen.iso19111.select.OnlyBest) (filter : (Gen.iso19111.select.CandidateFilter α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.select.BestOperation α) × Gen.iso19111.select.PipelineLog)) :=
  (Gen.iso19111.select.best_pipeline_logged_with_authority (α := α)) source target only_best filter ""

end ProjModel

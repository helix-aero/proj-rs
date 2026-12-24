-- Written by formal/extract from src/iso19111/select.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.iso19111.alternatives
import ProjModel.Gen.iso19111.buildop
import ProjModel.Gen.iso19111.factory

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.select

def BALLPARK_GEOCENTRIC_TRANSLATION {α : Type} [Num α] : String :=
  "Ballpark geocentric translation"

def BALLPARK_GEOGRAPHIC_OFFSET {α : Type} [Num α] : String :=
  "Ballpark geographic offset"

def BALLPARK_VERTICAL_TRANSFORMATION {α : Type} [Num α] : String :=
  "ballpark vertical transformation"

inductive Ballpark where
  | Allowed
  | Forbidden
deriving Inhabited, Repr, DecidableEq
def Ballpark.toIdx : Ballpark → Int
  | .Allowed => 0
  | .Forbidden => 1

inductive BestOperation (α : Type) where
  | Pipeline (definition : String) (lat_or_northing_first : Bool) (name : String) (accuracy : (Option α)) (ballpark : Bool)
  | MissingGrid (message : String)
  | Refused (message : String)
deriving Inhabited

structure CandidateFilter (α : Type) where
  accuracy : (Option α)
  ballpark : Gen.iso19111.select.Ballpark
  area_of_interest : (Option (Gen.iso19111.model.BoundingBox α))
deriving Inhabited

def CandidateFilter.NONE {α : Type} [Num α] : (Gen.iso19111.select.CandidateFilter α) :=
  ({ accuracy := none, ballpark := Gen.iso19111.select.Ballpark.Allowed, area_of_interest := none } : (Gen.iso19111.select.CandidateFilter α))

structure Characteristics (α : Type) where
  name : String
  area : α
  accuracy : α
  exportable : Bool
  has_grids : Bool
  grids_available : Bool
  grids_known : Bool
  step_count : Int
  proj_step_count : Int
  approx : Bool
  ballpark_vertical : Bool
  null : Bool
  xyz_gridshift : Bool
  etrs_pair : Bool
  uses_etrf2000 : Bool
  uses_etrs89_generic : Bool
deriving Inhabited

structure PipelineLog where
  creation : (Array Gen.iso19111.alternatives.LogLine)
  first_use : (Option Gen.iso19111.alternatives.LogLine)
deriving Inhabited, Repr, DecidableEq

structure Chosen (α : Type) where
  best : (Gen.iso19111.select.BestOperation α)
  log : Gen.iso19111.select.PipelineLog
deriving Inhabited

structure FacadeRequest (α : Type) where
  filter : (Gen.iso19111.select.CandidateFilter α)
  policy : Gen.iso19111.alternatives.BestPolicy
  authority : String
  epochs : ((Option α) × (Option α))
deriving Inhabited

def NADCON_LONGITUDE_FILE_PARAMETER {α : Type} [Num α] : String :=
  "8658"

def NULL_GEOCENTRIC_TRANSLATION {α : Type} [Num α] : String :=
  "Null geocentric translation"

def NULL_GEOGRAPHIC_OFFSET {α : Type} [Num α] : String :=
  "Null geographic offset"

inductive OnlyBest where
  | Off
  | Unset
  | On
  | Discard
deriving Inhabited, Repr, DecidableEq
def OnlyBest.toIdx : OnlyBest → Int
  | .Off => 0
  | .Unset => 1
  | .On => 2
  | .Discard => 3

structure SelectionRequest (α : Type) where
  policy : Gen.iso19111.alternatives.BestPolicy
  filter : (Gen.iso19111.select.CandidateFilter α)
  authority : String
  area : (Option (Gen.iso19111.model.ObjectDomain α))
  epochs : ((Option α) × (Option α))
deriving Inhabited

def pseudo_area_of {α : Type} [Num α] (operation : (Option (Gen.iso19111.model.BoundingBox α))) (extents : (Gen.iso19111.factory.SortExtents α)) : α := Id.run do
  let .some operation := operation
    | return (0.0 : α)
  let bbox_of := fun (domain : (Option (Gen.iso19111.model.ObjectDomain α))) => domain.bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α))
  let area_of := fun (bbox : (Option (Gen.iso19111.model.BoundingBox α))) => (Option.map (fun (bbox : (Gen.iso19111.model.BoundingBox α)) => Gen.iso19111.model.BoundingBox.pseudo_area (α := α) bbox) bbox).getD (0.0 : α)
  match bbox_of extents.area with
  | .some area =>
    return area_of (Gen.iso19111.model.BoundingBox.extent_intersection (α := α) operation area)
  | _ =>
    pure ()
  let source := bbox_of extents.source
  let target := bbox_of extents.target
  match (source, target) with
  | (.some source, .some target) =>
    let x := Gen.iso19111.model.BoundingBox.extent_intersection (α := α) operation source
    let y := Gen.iso19111.model.BoundingBox.extent_intersection (α := α) operation target
    let both := match (x, y) with | (.some x, .some y) => (Option.map (fun (bbox : (Gen.iso19111.model.BoundingBox α)) => Gen.iso19111.model.BoundingBox.pseudo_area (α := α) bbox) (Gen.iso19111.model.BoundingBox.extent_intersection (α := α) x y)).getD (0.0 : α) | _ => (0.0 : α)
    return ((area_of x) + (area_of y)) - both
  | (.some source, .none) =>
    return area_of (Gen.iso19111.model.BoundingBox.extent_intersection (α := α) operation source)
  | (.none, .some target) =>
    return area_of (Gen.iso19111.model.BoundingBox.extent_intersection (α := α) operation target)
  | (.none, .none) =>
    return Gen.iso19111.model.BoundingBox.pseudo_area (α := α) operation

end Gen.iso19111.select

end ProjModel

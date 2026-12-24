-- Written by formal/extract from src/iso19111/select.rs. Do not edit.
import ProjModel.Text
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

def BestOperation.beq {α : Type} [Num α] (a b : (Gen.iso19111.select.BestOperation α)) : Bool :=
  match a, b with
  | .Pipeline x0 x1 x2 x3 x4, .Pipeline y0 y1 y2 y3 y4 => (decide (x0 = y0)) && (decide (x1 = y1)) && (decide (x2 = y2)) && (match x3, y3 with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (decide (x4 = y4))
  | .MissingGrid x0, .MissingGrid y0 => (decide (x0 = y0))
  | .Refused x0, .Refused y0 => (decide (x0 = y0))
  | _, _ => false

structure CandidateFilter (α : Type) where
  accuracy : (Option α)
  ballpark : Gen.iso19111.select.Ballpark
  area_of_interest : (Option (Gen.iso19111.model.BoundingBox α))
deriving Inhabited

def CandidateFilter.NONE {α : Type} [Num α] : (Gen.iso19111.select.CandidateFilter α) :=
  ({ accuracy := none, ballpark := Gen.iso19111.select.Ballpark.Allowed, area_of_interest := none } : (Gen.iso19111.select.CandidateFilter α))

def CandidateFilter.beq {α : Type} [Num α] (a b : (Gen.iso19111.select.CandidateFilter α)) : Bool :=
  (match a.accuracy, b.accuracy with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (decide (a.ballpark = b.ballpark)) && (match a.area_of_interest, b.area_of_interest with | some x, some y => (Gen.iso19111.model.BoundingBox.beq (α := α) x y) | none, none => true | _, _ => false)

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

def FacadeRequest.default_options {α : Type} [Num α] : (Gen.iso19111.select.FacadeRequest α) :=
  ({ filter := (Gen.iso19111.select.CandidateFilter.NONE (α := α) : (Gen.iso19111.select.CandidateFilter α)), policy := Gen.iso19111.alternatives.BestPolicy.Warn, authority := "", epochs := (none, none) } : (Gen.iso19111.select.FacadeRequest α))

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

def ballpark_similarity {α : Type} [Num α] (a : String) (b : String) : (Option Bool) := do
  let from_of := fun (name : String) => (do
          let t'1 ← Rs.find name (Rs.pStr (Gen.iso19111.select.BALLPARK_GEOGRAPHIC_OFFSET (α := α) : String))
          let start := t'1 + (Rs.slen (Gen.iso19111.select.BALLPARK_GEOGRAPHIC_OFFSET (α := α) : String))
          let t'2 ← Rs.stripPrefix (Rs.sliceStr name start (Rs.slen name)) (Rs.pStr " from ")
          let rest := t'2
          let t'3 ← Rs.find rest (Rs.pStr " to ")
          let split := t'3
          let (from', after) := (Rs.sliceStr rest 0 split, Rs.sliceStr rest split (Rs.slen rest))
          let after := Rs.sliceStr after (Rs.slen " to ") (Rs.slen after)
          let to := match Rs.find after (Rs.pStr " + ") with | .some end' => Rs.sliceStr after 0 end' | .none => after
          some (from', to))
  let t'4 ← from_of a
  let (from_a, to_a) := t'4
  let t'5 ← from_of b
  let (from_b, to_b) := t'5
  let similar_a := (Rs.startsWith from_a (Rs.pStr to_a)) || (Rs.startsWith to_a (Rs.pStr from_a))
  let similar_b := (Rs.startsWith from_b (Rs.pStr to_b)) || (Rs.startsWith to_b (Rs.pStr from_b))
  match (similar_a, similar_b) with
  | (true, false) =>
    some true
  | (false, true) =>
    some false
  | _ =>
    none

def endpoint_url {α : Type} [Num α] (endpoint : String) (url : String) : String :=
  (let CDN : String := "https://cdn.proj.org/"; match Rs.stripPrefix url (Rs.pStr CDN) with | .some rest => if (Rs.endsWith endpoint (Rs.pChar '/')) = true then (endpoint ++ rest) else (endpoint ++ "/" ++ rest) | _ => url)

def is_null_transformation {α : Type} [Num α] (name : String) : Bool := Id.run do
  if (Rs.contains name (Rs.pStr " + ")) = true then
    return false
  return #[(Gen.iso19111.select.BALLPARK_GEOCENTRIC_TRANSLATION (α := α) : String), (Gen.iso19111.select.BALLPARK_GEOGRAPHIC_OFFSET (α := α) : String), (Gen.iso19111.select.NULL_GEOGRAPHIC_OFFSET (α := α) : String), (Gen.iso19111.select.NULL_GEOCENTRIC_TRANSLATION (α := α) : String)].any (fun (prefix' : String) => Rs.startsWith name (Rs.pStr prefix'))

def ntf_preference {α : Type} [Num α] (a : String) (b : String) : (Option Bool) := Id.run do
  let PAIRS : (Array (String × String)) := #[("NTF (Paris) to NTF (1)", "NTF (Paris) to NTF (2)"), ("NTF (Paris) to ETRS89-FRA [RGF93 v1] (1)", "NTF (Paris) to ETRS89-FRA [RGF93 v1] (2)")]
  for (first, second) in PAIRS do
    if ((Rs.contains a (Rs.pStr first)) = true) ∧ ((Rs.contains b (Rs.pStr second)) = true) then
      return some true
    if ((Rs.contains a (Rs.pStr second)) = true) ∧ ((Rs.contains b (Rs.pStr first)) = true) then
      return some false
  return none

def precedes {α : Type} [Num α] (a : (Gen.iso19111.select.Characteristics α)) (b : (Gen.iso19111.select.Characteristics α)) : Bool := Id.run do
  if a.exportable ≠ b.exportable then
    return a.exportable
  if a.approx ≠ b.approx then
    return !a.approx
  if a.ballpark_vertical ≠ b.ballpark_vertical then
    return !a.ballpark_vertical
  if a.null ≠ b.null then
    return !a.null
  if a.grids_available ≠ b.grids_available then
    return a.grids_available
  if a.grids_known ≠ b.grids_known then
    return a.grids_known
  if (decide (a.accuracy ≥ (0.0 : α))) ≠ (decide (b.accuracy ≥ (0.0 : α))) then
    return decide (a.accuracy ≥ (0.0 : α))
  if ((a.accuracy < (0.0 : α)) ∧ (b.accuracy < (0.0 : α))) ∧ (a.has_grids ≠ b.has_grids) then
    return a.has_grids
  if a.area > (0.0 : α) then
    if a.area > b.area then
      return true
    if a.area < b.area then
      return false
  else
    if b.area > (0.0 : α) then
      return false
  if (a.accuracy ≥ (0.0 : α)) ∧ (a.accuracy < b.accuracy) then
    return true
  if (b.accuracy ≥ (0.0 : α)) ∧ (b.accuracy < a.accuracy) then
    return false
  if ((a.accuracy ≥ (0.0 : α)) ∧ (Num.eq a.accuracy b.accuracy)) ∧ (a.has_grids ≠ b.has_grids) then
    return !a.has_grids
  if a.xyz_gridshift ≠ b.xyz_gridshift then
    return a.xyz_gridshift
  if (a.etrs_pair = true) ∧ (b.etrs_pair = true) then
    if (((b.uses_etrs89_generic = true) ∧ (¬ (b.uses_etrf2000 = true))) ∧ (a.uses_etrf2000 = true)) ∧ (¬ (a.uses_etrs89_generic = true)) then
      return true
    if (((a.uses_etrs89_generic = true) ∧ (¬ (a.uses_etrf2000 = true))) ∧ (b.uses_etrf2000 = true)) ∧ (¬ (b.uses_etrs89_generic = true)) then
      return false
  if a.step_count ≠ b.step_count then
    return decide (a.step_count < b.step_count)
  if ((a.proj_step_count ≠ (0 : Int)) ∧ (b.proj_step_count ≠ (0 : Int))) ∧ (a.proj_step_count ≠ b.proj_step_count) then
    return decide (a.proj_step_count < b.proj_step_count)
  match (Gen.iso19111.select.ballpark_similarity (α := α)) a.name b.name with
  | .some order =>
    return order
  | _ =>
    pure ()
  if (Rs.slen a.name) ≠ (Rs.slen b.name) then
    return decide ((Rs.slen a.name) < (Rs.slen b.name))
  match (Gen.iso19111.select.ntf_preference (α := α)) a.name b.name with
  | .some order =>
    return order
  | _ =>
    pure ()
  return decide (a.name > b.name)

def proj_based_grid_names {α : Type} [Num α] (text : String) : (Array String) := Id.run do
  let mut names := #[]
  for token in Rs.words text do
    let token := Rs.trimStartMatches token (Rs.pChar '+')
    let .some (key, value) := Rs.splitOnce token (Rs.pChar '=')
      | continue
    if (key = "grids") ∨ (key = "file") then
      names := names ++ (((Rs.split value (Rs.pChar ',')).filter (fun (name : String) => !name.isEmpty)).map (fun (x__ : String) => x__))
  return names

def proj_steps {α : Type} [Num α] (text : String) : Int := Id.run do
  if ¬ ((Rs.contains text (Rs.pStr "+proj=pipeline")) = true) then
    return (1 : Int)
  return Int.ofNat ((Rs.words text).filter (fun (token : String) => decide (token = "+step"))).size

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

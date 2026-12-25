-- Written by formal/extract from src/iso19111/select.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.select.proj_based_grid_names {α : Type} [Num α] (text : String) : (Array String) := Id.run do
  let mut names : (Array String) := #[]
  for token in Rs.words text do
    let token'1 := Rs.trimStartMatches token (Rs.pChar '+')
    let some (key, value) := Rs.splitOnce token'1 (Rs.pChar '=')
      | continue
    if (key = "grids") ∨ (key = "file") then
      names := names ++ (((Rs.split value (Rs.pChar ',')).filter (fun (name : String) => !name.isEmpty)).map (fun (x__ : String) => x__))
  return names

@[nospecialize] def Gen.iso19111.select.endpoint_url {α : Type} [Num α] (endpoint : String) (url : String) : String :=
  (let CDN : String := "https://cdn.proj.org/"; (let t'1 := Rs.stripPrefix url (Rs.pStr CDN); match t'1 with | some rest => (if (¬ (endpoint.isEmpty = true)) then (if (Rs.endsWith endpoint (Rs.pChar '/')) = true then (endpoint ++ rest) else (endpoint ++ "/" ++ rest)) else (match t'1 with | _ => url)) | _ => (match t'1 with | _ => url)))

@[nospecialize] def Gen.iso19111.select.NADCON_LONGITUDE_FILE_PARAMETER {α : Type} [Num α] : String :=
  "8658"

@[nospecialize] def Gen.iso19111.select.BALLPARK_GEOCENTRIC_TRANSLATION {α : Type} [Num α] : String :=
  "Ballpark geocentric translation"

@[nospecialize] def Gen.iso19111.select.BALLPARK_GEOGRAPHIC_OFFSET {α : Type} [Num α] : String :=
  "Ballpark geographic offset"

@[nospecialize] def Gen.iso19111.select.NULL_GEOCENTRIC_TRANSLATION {α : Type} [Num α] : String :=
  "Null geocentric translation"

@[nospecialize] def Gen.iso19111.select.NULL_GEOGRAPHIC_OFFSET {α : Type} [Num α] : String :=
  "Null geographic offset"

@[nospecialize] def Gen.iso19111.select.is_null_transformation {α : Type} [Num α] (name : String) : Bool := Id.run do
  if (Rs.contains name (Rs.pStr " + ")) = true then
    return false
  return #[(Gen.iso19111.select.BALLPARK_GEOCENTRIC_TRANSLATION (α := α) : String), (Gen.iso19111.select.BALLPARK_GEOGRAPHIC_OFFSET (α := α) : String), (Gen.iso19111.select.NULL_GEOGRAPHIC_OFFSET (α := α) : String), (Gen.iso19111.select.NULL_GEOCENTRIC_TRANSLATION (α := α) : String)].any (fun (prefix' : String) => Rs.startsWith name (Rs.pStr prefix'))

structure Gen.iso19111.select.Characteristics (α : Type) where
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

@[nospecialize] def Gen.iso19111.select.BALLPARK_VERTICAL_TRANSFORMATION {α : Type} [Num α] : String :=
  "ballpark vertical transformation"

@[nospecialize] def Gen.iso19111.select.proj_steps {α : Type} [Num α] (text : String) : Int := Id.run do
  if ¬ ((Rs.contains text (Rs.pStr "+proj=pipeline")) = true) then
    return (1 : Int)
  return Int.ofNat ((Rs.words text).filter (fun (token : String) => decide (token = "+step"))).size

@[nospecialize] def Gen.iso19111.select.ballpark_similarity {α : Type} [Num α] (a : String) (b : String) : (Option Bool) := do
  let from_of := (fun (name : String) => (do
          let t'1 ← Rs.find name (Rs.pStr (Gen.iso19111.select.BALLPARK_GEOGRAPHIC_OFFSET (α := α) : String))
          let start := t'1 + (Rs.slen (Gen.iso19111.select.BALLPARK_GEOGRAPHIC_OFFSET (α := α) : String))
          let t'2 ← Rs.stripPrefix (Rs.sliceStr name start (Rs.slen name)) (Rs.pStr " from ")
          let rest := t'2
          let t'3 ← Rs.find rest (Rs.pStr " to ")
          let split := t'3
          let (from', after) := (Rs.sliceStr rest 0 split, Rs.sliceStr rest split (Rs.slen rest))
          let after'4 := Rs.sliceStr after (Rs.slen " to ") (Rs.slen after)
          let to := match Rs.find after'4 (Rs.pStr " + ") with | some end' => Rs.sliceStr after'4 0 end' | none => after'4
          some (from', to)))
  let t'5 ← from_of a
  let (from_a, to_a) := t'5
  let t'6 ← from_of b
  let (from_b, to_b) := t'6
  let similar_a := (Rs.startsWith from_a (Rs.pStr to_a)) || (Rs.startsWith to_a (Rs.pStr from_a))
  let similar_b := (Rs.startsWith from_b (Rs.pStr to_b)) || (Rs.startsWith to_b (Rs.pStr from_b))
  match (similar_a, similar_b) with
  | (true, false) =>
    some true
  | (false, true) =>
    some false
  | _ =>
    none

@[nospecialize] def Gen.iso19111.select.ntf_preference {α : Type} [Num α] (a : String) (b : String) : (Option Bool) := Id.run do
  let PAIRS : (Array (String × String)) := #[("NTF (Paris) to NTF (1)", "NTF (Paris) to NTF (2)"), ("NTF (Paris) to ETRS89-FRA [RGF93 v1] (1)", "NTF (Paris) to ETRS89-FRA [RGF93 v1] (2)")]
  for (first, second) in PAIRS do
    if ((Rs.contains a (Rs.pStr first)) = true) ∧ ((Rs.contains b (Rs.pStr second)) = true) then
      return some true
    if ((Rs.contains a (Rs.pStr second)) = true) ∧ ((Rs.contains b (Rs.pStr first)) = true) then
      return some false
  return none

@[nospecialize] def Gen.iso19111.select.precedes {α : Type} [Num α] (a : (Gen.iso19111.select.Characteristics α)) (b : (Gen.iso19111.select.Characteristics α)) : Bool := Id.run do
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
    if (((a.uses_etrs89_generic = true) ∧ (¬ (a.uses_etrf2000 = true))) ∧ (b.uses_etrf2000 = true)) ∧ (¬ (b.uses_etrs89_generic = true)) then
      return false
  if a.step_count ≠ b.step_count then
    return decide (a.step_count < b.step_count)
  if ((a.proj_step_count ≠ (0 : Int)) ∧ (b.proj_step_count ≠ (0 : Int))) ∧ (a.proj_step_count ≠ b.proj_step_count) then
    return decide (a.proj_step_count < b.proj_step_count)
  match (Gen.iso19111.select.ballpark_similarity (α := α)) a.name b.name with
  | some order =>
    return order
  | _ =>
    pure ()
  if (Rs.slen a.name) ≠ (Rs.slen b.name) then
    return decide ((Rs.slen a.name) < (Rs.slen b.name))
  match (Gen.iso19111.select.ntf_preference (α := α)) a.name b.name with
  | some order =>
    return order
  | _ =>
    pure ()
  return decide (a.name > b.name)

inductive Gen.iso19111.select.Ballpark where
  | Allowed
  | Forbidden
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.select.Ballpark.toIdx : Gen.iso19111.select.Ballpark → Int
  | .Allowed => 0
  | .Forbidden => 1

inductive Gen.iso19111.select.BestOperation (α : Type) where
  | Pipeline (definition : String) (lat_or_northing_first : Bool) (name : String) (accuracy : (Option α)) (ballpark : Bool)
  | MissingGrid (message : String)
  | Refused (message : String)
deriving Inhabited

@[nospecialize] def Gen.iso19111.select.BestOperation.beq {α : Type} [Num α] (a b : (Gen.iso19111.select.BestOperation α)) : Bool :=
  match a, b with
  | .Pipeline x0 x1 x2 x3 x4, .Pipeline y0 y1 y2 y3 y4 => (decide (x0 = y0)) && (decide (x1 = y1)) && (decide (x2 = y2)) && (match x3, y3 with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (decide (x4 = y4))
  | .MissingGrid x0, .MissingGrid y0 => (decide (x0 = y0))
  | .Refused x0, .Refused y0 => (decide (x0 = y0))
  | _, _ => false

inductive Gen.iso19111.select.OnlyBest where
  | Off
  | Unset
  | On
  | Discard
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.select.OnlyBest.toIdx : Gen.iso19111.select.OnlyBest → Int
  | .Off => 0
  | .Unset => 1
  | .On => 2
  | .Discard => 3

end ProjModel

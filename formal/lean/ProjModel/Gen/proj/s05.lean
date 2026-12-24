-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.engine.s03
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.alternatives.s03
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.select.s00
import ProjModel.Gen.iso19111.select.s01
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s02
import ProjModel.Gen.network.s04
import ProjModel.Gen.proj.bounds.s00
import ProjModel.Gen.proj.raw.s01
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s03
import ProjModel.Gen.proj_iso.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.proj.Body (α : Type) where
  | Native (f0 : (Gen.engine.Operation α))
  | Iso (f0 : (Gen.proj_iso.IsoPipeline α))
  | Single
deriving Inhabited

structure Gen.proj.Proj (α : Type) where
  body : (Gen.proj.Body α)
  definition : String
  area : (Option (Gen.proj.Area α))
  known : Bool
  net : (Gen.network.GridContext α)
  epoch : (Option α)
  over : Gen.proj.ForceOver
  pipeline : (Option Gen.iso19111.pipeline.Pipeline)
  candidate_name : (Option String)
deriving Inhabited

def Gen.proj.built {α : Type} [Num α] (body : (Gen.proj.Body α)) (definition : String) (area : (Option (Gen.proj.Area α))) : (Gen.proj.Proj α) :=
  (let known := match body with | Gen.proj.Body.Iso _ => true | _ => false; ({ body := body, definition := definition, area := area, known := known, net := Gen.network.context (α := α), epoch := none, over := Gen.proj.ForceOver.No, pipeline := none, candidate_name := none } : (Gen.proj.Proj α)))

def Gen.proj.Proj.new_known_crs {α : Type} [Num α] (from' : String) (to : String) (area : (Option (Gen.proj.Area α))) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) := do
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

def Gen.proj.Proj.TryFrom_try_from {α : Type} [Num α] (p'0 : (String × String)) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) := do
  let (source_crs, target_crs) := p'0
  (Gen.proj.Proj.new_known_crs (α := α)) source_crs target_crs none

def Gen.proj.Proj.alternatives_force_over {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Array Gen.proj.ForceOver) :=
  match self.body with | Gen.proj.Body.Iso pipeline => Array.replicate (Int.toNat (Gen.proj_iso.IsoPipeline.alternative_count (α := α) pipeline)) self.over | Gen.proj.Body.Native _ | Gen.proj.Body.Single => #[]

def Gen.proj.Proj.area_set_bbox {α : Type} [Num α] (self : (Gen.proj.Proj α)) (new_bbox : (Gen.proj.Area α)) : (Gen.proj.Proj α) := Id.run do
  let mut self := self
  if self.known = true then
    self := ({ self with area := some new_bbox } : (Gen.proj.Proj α))
  return self

def Gen.proj.Proj.as_proj_string {α : Type} [Num α] (self : (Gen.proj.Proj α)) (layout : Gen.iso19111.pipeline.ProjStringLayout) : (Except Gen.proj.ProjError String) :=
  match (self.body, self.pipeline) with | (Gen.proj.Body.Native _, some pipeline) => .ok (Gen.iso19111.pipeline.Pipeline.render (α := α) pipeline layout) | _ => .error Gen.proj.ProjError.Definition

def Gen.proj.Proj.axis_order {α : Type} [Num α] (self : (Gen.proj.Proj α)) (direction : Gen.proj.Direction) : (Except Gen.proj.ProjError Gen.proj.bounds.Order) :=
  match self.body with | Gen.proj.Body.Iso _ => .ok Gen.proj.bounds.Order.LonLat | Gen.proj.Body.Native _ => (let text := Rs.join (Rs.words self.definition) " "; let order := match direction with | Gen.proj.Direction.Forward => (if (Rs.endsWith text (Rs.pStr (Gen.proj.bounds.FORWARD_LON_LAT (α := α) : String))) = true then (some Gen.proj.bounds.Order.LonLat) else (if (Rs.endsWith text (Rs.pStr (Gen.proj.bounds.FORWARD_LAT_LON (α := α) : String))) = true then (some Gen.proj.bounds.Order.LatLon) else none)) | Gen.proj.Direction.Inverse => (if (Rs.startsWith text (Rs.pStr (Gen.proj.bounds.INVERSE_LON_LAT (α := α) : String))) = true then (some Gen.proj.bounds.Order.LonLat) else (if (Rs.startsWith text (Rs.pStr (Gen.proj.bounds.INVERSE_LAT_LON (α := α) : String))) = true then (some Gen.proj.bounds.Order.LatLon) else none)); Rs.okOr order (Gen.proj.ProjError.Conversion "Unable to retrieve target CRS")) | Gen.proj.Body.Single => .error (Gen.proj.ProjError.Conversion "NULL transformation not allowed.")

def Gen.proj.Proj.degree_output {α : Type} [Num α] (self : (Gen.proj.Proj α)) (direction : Gen.proj.Direction) : Bool :=
  match self.body with | Gen.proj.Body.Native op => Gen.engine.Operation.degree_output (α := α) op (decide (direction = Gen.proj.Direction.Inverse)) | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.degree_output (α := α) pipeline direction | Gen.proj.Body.Single => false

def Gen.proj.Proj.map_xyzt {α : Type} [Num α] (self : (Gen.proj.Proj α)) (x : α) (y : α) (z : α) (t : α) (way : Gen.proj.Direction) (report : Gen.proj.Report) : (Except Gen.proj.ProjError (Gen.engine.Coord α)) := do
  let mut t'1 : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := default
  match self.body with
  | Gen.proj.Body.Single =>
    throw Gen.proj.ProjError.NotATransform
  | Gen.proj.Body.Native op =>
    let coord := ({ x := x, y := y, z := z, t := t } : (Gen.engine.Coord α))
    match way with
    | Gen.proj.Direction.Inverse =>
      t'1 := Gen.engine.Operation.inverse (α := α) op coord
    | Gen.proj.Direction.Forward =>
      t'1 := Gen.engine.Operation.forward (α := α) op coord
  | Gen.proj.Body.Iso pipeline =>
    t'1 := Gen.proj_iso.IsoPipeline.map (α := α) pipeline ({ x := x, y := y, z := z, t := t } : (Gen.engine.Coord α)) way
  let mapped := t'1
  Except.mapError (fun (error : Gen.engine.TransformError) => (Gen.proj.Proj.facade_error (α := α)) error report) mapped

def Gen.proj.Proj.map_xyz {α : Type} [Num α] (self : (Gen.proj.Proj α)) (x : α) (y : α) (z : α) (way : Gen.proj.Direction) (report : Gen.proj.Report) : (Except Gen.proj.ProjError (Gen.engine.Coord α)) :=
  Gen.proj.Proj.map_xyzt (α := α) self x y z (0.0 : α) way report

def Gen.proj.Proj.map_or_inf {α : Type} [Num α] (self : (Gen.proj.Proj α)) (x : α) (y : α) (z : α) (direction : Gen.proj.Direction) : (α × α × α) :=
  match Gen.proj.Proj.map_xyz (α := α) self x y z direction Gen.proj.Report.Conversion with | .ok coord => (coord.x, coord.y, coord.z) | .error _ => ((Gen.proj.bounds.HUGE (α := α) : α), (Gen.proj.bounds.HUGE (α := α) : α), (Gen.proj.bounds.HUGE (α := α) : α))

def Gen.proj.Proj.convert_xyz {α : Type} [Num α] (self : (Gen.proj.Proj α)) (x : α) (y : α) (z : α) : (Except Gen.proj.ProjError (α × α × α)) := do
  let t'1 ← Gen.proj.Proj.map_xyz (α := α) self x y z Gen.proj.Direction.Forward Gen.proj.Report.Conversion
  let coord := t'1
  return (coord.x, coord.y, coord.z)

def Gen.proj.Proj.convert_xyzt {α : Type} [Num α] (self : (Gen.proj.Proj α)) (x : α) (y : α) (z : α) (t : α) : (Except Gen.proj.ProjError (α × α × α × α)) := do
  let t'1 ← Gen.proj.Proj.map_xyzt (α := α) self x y z t Gen.proj.Direction.Forward Gen.proj.Report.Conversion
  let coord := t'1
  return (coord.x, coord.y, coord.z, coord.t)

def Gen.proj.Proj.is_single_crs {α : Type} [Num α] (self : (Gen.proj.Proj α)) : Bool :=
  match self.body with | Gen.proj.Body.Single => true | Gen.proj.Body.Native _ => (Rs.words self.definition).any (fun (word : String) => decide (((Rs.stripPrefix word (Rs.pChar '+')).getD word) = "type=crs")) | Gen.proj.Body.Iso _ => false

def Gen.proj.crs_to_crs_options {α : Type} [Num α] (options : (Option (Array String))) : (Except Gen.proj.ProjCreateError (Gen.proj.ForceOver × (Gen.iso19111.select.FacadeRequest α))) := do
  let mut over := Gen.proj.ForceOver.No
  let mut filter := (Gen.iso19111.select.CandidateFilter.NONE (α := α) : (Gen.iso19111.select.CandidateFilter α))
  let mut policy : Gen.iso19111.alternatives.BestPolicy := match (Gen.network.active_or_environment (α := α)).only_best_default with | none => Gen.iso19111.alternatives.BestPolicy.Warn | some true => Gen.iso19111.alternatives.BestPolicy.Error | some false => Gen.iso19111.alternatives.BestPolicy.Discard
  let mut authority : String := ""
  for item in (options.getD default).filter (fun (item : String) => !item.isEmpty) do
    match (Gen.proj.option_value (α := α)) item "FORCE_OVER=" with
    | some value =>
      if (Rs.eqIgnoreCase value "yes") = true then
        over := Gen.proj.ForceOver.Yes
    | _ =>
      match (Gen.proj.option_value (α := α)) item "ACCURACY=" with
      | some value =>
        let t'1 ← Except.mapError (fun (_ : Unit) => Gen.proj.ProjCreateError.ProjError ("invalid ACCURACY option: " ++ value)) (Rs.parseF (Rs.trim value) : Except Unit α)
        let accuracy := t'1
        filter := ({ filter with accuracy := if (decide (accuracy ≥ (0.0 : α))) then some accuracy else none } : (Gen.iso19111.select.CandidateFilter α))
      | _ =>
        match (Gen.proj.option_value (α := α)) item "ALLOW_BALLPARK=" with
        | some value =>
          let mut t'2 : Gen.iso19111.select.Ballpark := default
          if (Rs.eqIgnoreCase value "yes") = true then
            t'2 := Gen.iso19111.select.Ballpark.Allowed
          else
            if (Rs.eqIgnoreCase value "no") = true then
              t'2 := Gen.iso19111.select.Ballpark.Forbidden
            else
              throw (Gen.proj.ProjCreateError.ProjError "Invalid value for ALLOW_BALLPARK option.")
          filter := ({ filter with ballpark := t'2 } : (Gen.iso19111.select.CandidateFilter α))
        | _ =>
          match (Gen.proj.option_value (α := α)) item "ONLY_BEST=" with
          | some value =>
            let mut t'3 : Gen.iso19111.alternatives.BestPolicy := default
            if (Rs.eqIgnoreCase value "yes") = true then
              t'3 := Gen.iso19111.alternatives.BestPolicy.Error
            else
              if (Rs.eqIgnoreCase value "no") = true then
                t'3 := Gen.iso19111.alternatives.BestPolicy.Discard
              else
                throw (Gen.proj.ProjCreateError.ProjError "Invalid value for ONLY_BEST option.")
            policy := t'3
          | _ =>
            match (Gen.proj.option_value (α := α)) item "AUTHORITY=" with
            | some value =>
              authority := value
            | _ =>
              throw (Gen.proj.ProjCreateError.ProjError ("Unknown option :" ++ item))
  return (over, ({ filter := filter, policy := policy, authority := authority, epochs := (none, none) } : (Gen.iso19111.select.FacadeRequest α)))

def Gen.proj.Proj.create_crs_to_crs_from_pj {α : Type} [Num α] (self : (Gen.proj.Proj α)) (target_crs : (Gen.proj.Proj α)) (area : (Option (Gen.proj.Area α))) (options : (Option (Array String))) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) := do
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

def Gen.proj.Proj.degree_input {α : Type} [Num α] (self : (Gen.proj.Proj α)) (direction : Gen.proj.Direction) : Bool :=
  Gen.proj.Proj.degree_output (α := α) self (Gen.proj.Direction.opposite (α := α) direction)

opaque Gen.proj.Proj.fmt {α : Type} [Num α] (a0 : (Gen.proj.Proj α)) (a1 : String) : (Except Unit String)

def Gen.proj.Proj.force_over {α : Type} [Num α] (self : (Gen.proj.Proj α)) : Gen.proj.ForceOver :=
  self.over

def Gen.proj.Proj.get_url_endpoint {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError String) :=
  .ok self.net.endpoint

def Gen.proj.Proj.has_inverse {α : Type} [Num α] (self : (Gen.proj.Proj α)) : Bool :=
  match self.body with | Gen.proj.Body.Single => false | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.has_inverse (α := α) pipeline | Gen.proj.Body.Native op => (let probe := ((Gen.network.with_inverse_probe (α := α)) (fun (_ : Unit) => Gen.engine.Operation.inverse (α := α) op ((Gen.engine.Coord.xy (α := α)) (0.0 : α) (0.0 : α))) : (Except Gen.engine.TransformError (Gen.engine.Coord α))); !(match probe with | .error Gen.engine.TransformError.NoInverse => true | _ => false))

def Gen.proj.Proj.is_equivalent_to {α : Type} [Num α] (self : (Gen.proj.Proj α)) (other : (Gen.proj.Proj α)) : Bool :=
  match (self.body, other.body) with | (Gen.proj.Body.Iso a, Gen.proj.Body.Iso b) => Gen.proj_iso.IsoPipeline.is_equivalent_to (α := α) a b | (Gen.proj.Body.Native _, Gen.proj.Body.Native _) | (Gen.proj.Body.Single, Gen.proj.Body.Single) => decide (self.definition = other.definition) | _ => false

def Gen.proj.Proj.is_transform {α : Type} [Num α] (self : (Gen.proj.Proj α)) : Bool :=
  !(match self.body with | Gen.proj.Body.Single => true | _ => false)

def Gen.proj.Proj.last_used_iso {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) :=
  match self.body with | Gen.proj.Body.Iso pipeline => Option.map (fun (item : (Gen.iso19111.alternatives.Item α)) => item.iso) (Gen.proj_iso.IsoPipeline.current_item (α := α) pipeline) | _ => none

def Gen.proj.Proj.last_used_operation {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option (Gen.proj.Proj α)) := do
  match self.body with
  | Gen.proj.Body.Iso pipeline =>
    let t'2 := Gen.proj_iso.IsoPipeline.current_item (α := α) pipeline
    match t'2 with
    | some item =>
      let t'4 ← item.definition
      let definition := t'4
      let t'5 ← item.operation
      let t'6 ← item.operation
      let t'7 ← t'6
      let op := t'7
      let mut proj := (Gen.proj.built (α := α)) (Gen.proj.Body.Native op) definition none
      proj := ({ proj with pipeline := some ((Gen.iso19111.pipeline.Pipeline.parse (α := α)) definition) } : (Gen.proj.Proj α))
      proj := ({ proj with candidate_name := some item.name } : (Gen.proj.Proj α))
      some proj
    | none =>
      if ((Gen.proj_iso.IsoPipeline.is_alternatives (α := α) pipeline) = true) then
        none
      else
        match t'2 with
        | none =>
          some self
        | _ =>
          return default
    | _ =>
      match t'2 with
      | none =>
        some self
      | _ =>
        return default
  | _ =>
    none

def Gen.proj.Proj.lib_info {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError Gen.proj.Info) :=
  .ok ((Gen.proj.port_info (α := α)) (Gen.network.GridContext.searchpath (α := α) self.net))

def Gen.proj.Proj.map_f64 {α : Type} [Num α] (self : (Gen.proj.Proj α)) (x : α) (y : α) (way : Gen.proj.Direction) (report : Gen.proj.Report) : (Except Gen.proj.ProjError (α × α)) := do
  let t'1 ← Gen.proj.Proj.map_xyz (α := α) self x y (0.0 : α) way report
  let coord := t'1
  return (coord.x, coord.y)

def Gen.proj.Proj.name {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option String) :=
  match self.body with | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.operation_name (α := α) pipeline | Gen.proj.Body.Native _ => self.candidate_name | Gen.proj.Body.Single => none

def Gen.proj.Proj.native_operation {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option (Gen.engine.Operation α)) :=
  match self.body with | Gen.proj.Body.Native operation => some operation | _ => none

def Gen.proj.Proj.network_enabled {α : Type} [Num α] (self : (Gen.proj.Proj α)) : Bool :=
  self.net.enabled

def Gen.proj.Proj.normalized_description {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option String) :=
  match self.body with | Gen.proj.Body.Iso pipeline => some (Gen.proj_iso.IsoPipeline.normalized_description (α := α) pipeline) | _ => none

def Gen.proj.Proj.normalized_time {α : Type} [Num α] (self : (Gen.proj.Proj α)) (direction : Gen.proj.Direction) : (Option α) :=
  match self.body with | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.normalized_time (α := α) pipeline direction | _ => none

def Gen.proj.Proj.pair_axis_swaps {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option (Bool × Bool)) :=
  match self.body with | Gen.proj.Body.Iso pipeline => some (Gen.proj_iso.IsoPipeline.axis_swaps (α := α) pipeline) | _ => none

def Gen.proj.Proj.single_operation {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) :=
  match self.body with | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.single_operation (α := α) pipeline | _ => none

def Gen.proj.Proj.source_crs {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match self.body with | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.source_crs (α := α) pipeline | _ => none

def Gen.proj.Proj.target_crs {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match self.body with | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.target_crs (α := α) pipeline | _ => none

def Gen.proj.Proj.trans_batch {α : Type} [Num α] (self : (Gen.proj.Proj α)) (coords : (Array (Gen.engine.Coord α))) (direction : Gen.proj.Direction) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  match self.body with
  | Gen.proj.Body.Single =>
    for t'3 in Rs.rangeI 0 (Int.ofNat failed.size) do
      let t'6 := t'3
      failed := Rs.setIdx failed t'6 (some Gen.engine.TransformError.NoInverse)
  | Gen.proj.Body.Native operation =>
    match direction with
    | Gen.proj.Direction.Forward =>
      let (t'10, t'11) := Gen.engine.Operation.forward_batch (α := α) operation coords failed
      coords := t'10
      failed := t'11
    | Gen.proj.Direction.Inverse =>
      let (t'14, t'15) := Gen.engine.Operation.inverse_batch (α := α) operation coords failed
      coords := t'14
      failed := t'15
  | Gen.proj.Body.Iso pipeline =>
    let (t'18, t'19) := Gen.proj_iso.IsoPipeline.map_batch (α := α) pipeline coords direction failed
    coords := t'18
    failed := t'19
  return (coords, failed)

def Gen.proj.Proj.trans_coord {α : Type} [Num α] (self : (Gen.proj.Proj α)) (coord : (Gen.engine.Coord α)) (direction : Gen.proj.Direction) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  match self.body with | Gen.proj.Body.Single => .error Gen.engine.TransformError.NoInverse | Gen.proj.Body.Native operation => (match direction with | Gen.proj.Direction.Forward => Gen.engine.Operation.forward (α := α) operation coord | Gen.proj.Direction.Inverse => Gen.engine.Operation.inverse (α := α) operation coord) | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.map (α := α) pipeline coord direction

def Gen.proj.Proj.trans_coord_logged {α : Type} [Num α] (self : (Gen.proj.Proj α)) (coord : (Gen.engine.Coord α)) (direction : Gen.proj.Direction) (log : (Array Gen.iso19111.alternatives.LogLine)) : (Except Gen.proj.raw.PairError ((Gen.engine.Coord α) × (Array Gen.iso19111.alternatives.LogLine))) := do
  let mut log := log
  match self.body with
  | Gen.proj.Body.Iso pipeline =>
    let t'4 := Gen.proj_iso.IsoPipeline.map_logged (α := α) pipeline coord direction log
    match t'4 with
    | .ok (t'2, t'3) =>
      log := t'3
    | .error _ => pure ()
    let t'5 ← Except.map (fun x => x.1) t'4
    return (t'5, log)
  | Gen.proj.Body.Native operation =>
    let done := Gen.proj.Proj.trans_coord (α := α) self coord direction
    if done.toOption.isNone = true then
      match Gen.engine.Operation.failure_message (α := α) operation coord direction with
      | some text =>
        log := log.push ((Gen.iso19111.alternatives.LogLine.error (α := α)) text)
      | _ =>
        pure ()
    let t'7 ← Except.mapError Gen.proj.raw.PairError.Step done
    return (t'7, log)
  | Gen.proj.Body.Single =>
    let t'9 ← Except.mapError Gen.proj.raw.PairError.Step (Gen.proj.Proj.trans_coord (α := α) self coord direction)
    return (t'9, log)

def Gen.proj.ProjBuilder.new {α : Type} [Num α] : (Gen.proj.ProjBuilder α) :=
  ({ net := Gen.network.GridContext.load (α := α) } : (Gen.proj.ProjBuilder α))

def Gen.proj.ProjBuilder.default' {α : Type} [Num α] : (Gen.proj.ProjBuilder α) :=
  Gen.proj.ProjBuilder.new (α := α)

def Gen.proj.ProjBuilder.lib_info {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) : (Except Gen.proj.ProjError Gen.proj.Info) :=
  .ok ((Gen.proj.port_info (α := α)) (Gen.network.GridContext.searchpath (α := α) self.net))

def Gen.proj.ProjBuilder.proj_create_crs_to_crs_from_pj {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (source_crs : (Gen.proj.Proj α)) (target_crs : (Gen.proj.Proj α)) (area : (Option (Gen.proj.Area α))) (options : (Option (Array String))) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) :=
  ((Gen.network.with_context (α := α)) self.net (fun (_ : Unit) => Gen.proj.Proj.create_crs_to_crs_from_pj (α := α) source_crs target_crs area options) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)))

def Gen.proj.ProjBuilder.proj_known_crs {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) (from' : String) (to : String) (area : (Option (Gen.proj.Area α))) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)) :=
  ((Gen.network.with_context (α := α)) self.net (fun (_ : Unit) => (Gen.proj.Proj.new_known_crs (α := α)) from' to area) : (Except Gen.proj.ProjCreateError (Gen.proj.Proj α)))

end ProjModel

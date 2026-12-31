-- Written by formal/extract from src/proj.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s02
import ProjModel.Gen.gpu.device.s01
import ProjModel.Gen.gpu.program
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.alternatives.s03
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.select.s00
import ProjModel.Gen.iso19111.select.s01
import ProjModel.Gen.network.s02
import ProjModel.Gen.network.s04
import ProjModel.Gen.proj.bounds.s00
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

@[nospecialize] def Gen.proj.built {α : Type} [Num α] (body : (Gen.proj.Body α)) (definition : String) (area : (Option (Gen.proj.Area α))) : (Gen.proj.Proj α) :=
  (let known := match body with | Gen.proj.Body.Iso _ => true | _ => false; ({ body := body, definition := definition, area := area, known := known, net := Gen.network.context (α := α), epoch := none, over := Gen.proj.ForceOver.No, pipeline := none, candidate_name := none } : (Gen.proj.Proj α)))

@[nospecialize] def Gen.proj.Proj.get_url_endpoint {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError String) :=
  .ok self.net.endpoint

@[nospecialize] def Gen.proj.Proj.network_enabled {α : Type} [Num α] (self : (Gen.proj.Proj α)) : Bool :=
  self.net.enabled

@[nospecialize] def Gen.proj.Proj.lib_info {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Except Gen.proj.ProjError Gen.proj.Info) :=
  .ok ((Gen.proj.port_info (α := α)) (Gen.network.GridContext.searchpath (α := α) self.net))

@[nospecialize] def Gen.proj.ProjBuilder.new {α : Type} [Num α] : (Gen.proj.ProjBuilder α) :=
  ({ net := Gen.network.GridContext.load (α := α) } : (Gen.proj.ProjBuilder α))

@[nospecialize] def Gen.proj.Proj.gpu_program {α : Type} [Num α] (self : (Gen.proj.Proj α)) (way : Gen.proj.Direction) : (Option (Gen.gpu.program.GpuProgram α)) := Id.run do
  let mut program : (Gen.gpu.program.GpuProgram α) := (default : (Gen.gpu.program.GpuProgram α))
  let mut t'1 : Bool := default
  match self.body with
  | Gen.proj.Body.Native operation =>
    let (t'3, t'4) := Gen.engine.Operation.lower_gpu (α := α) operation way program
    program := t'4
    t'1 := t'3
  | Gen.proj.Body.Iso pipeline =>
    let (t'6, t'7) := Gen.proj_iso.IsoPipeline.lower_gpu (α := α) pipeline way program
    program := t'7
    t'1 := t'6
  | Gen.proj.Body.Single =>
    t'1 := false
  let lowered := t'1
  return if lowered then some program else none

@[nospecialize] def Gen.proj.Proj.gpu_dispatch_seconds {α : Type} [Num α] (self : (Gen.proj.Proj α)) (points : (Array (α × α))) (direction : Gen.proj.Direction) (gpu : Gen.gpu.device.GpuContext) (repeats : Int) : (Option (Int × α)) := do
  let t'1 ← Gen.proj.Proj.gpu_program (α := α) self direction
  let program := t'1
  let count := Rs.imin (Int.ofNat points.size) (Gen.gpu.device.GpuContext.chunk_points' (α := α) gpu)
  let block := (Rs.slice points (0 : Int) count).map (fun ((x, y) : (α × α)) => #[x, y])
  let t'2 ← (Gen.gpu.device.GpuContext.session (α := α) gpu (Gen.gpu.program.GpuProgram.encode (α := α) program) count (1 : Int)).toOption
  let mut session := t'2
  let t'5 := Gen.gpu.device.Session.time_dispatches (α := α) session block (1 : Int)
  match t'5 with
  | .ok (t'3, t'4) =>
    session := t'4
  | .error _ => pure ()
  let t'6 ← (Except.map (fun x => x.1) t'5).toOption
  let t'9 := Gen.gpu.device.Session.time_dispatches (α := α) session block repeats
  match t'9 with
  | .ok (t'7, t'8) =>
    session := t'8
  | .error _ => pure ()
  let t'10 ← (Except.map (fun x => x.1) t'9).toOption
  let seconds := t'10
  some (count, seconds / (Num.ofInt repeats : α))

@[nospecialize] def Gen.proj.Proj.alternatives_force_over {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Array Gen.proj.ForceOver) :=
  match self.body with | Gen.proj.Body.Iso pipeline => Array.replicate (Int.toNat (Gen.proj_iso.IsoPipeline.alternative_count (α := α) pipeline)) self.over | Gen.proj.Body.Native _ | Gen.proj.Body.Single => #[]

@[nospecialize] def Gen.proj.Proj.area_set_bbox {α : Type} [Num α] (self : (Gen.proj.Proj α)) (new_bbox : (Gen.proj.Area α)) : (Gen.proj.Proj α) := Id.run do
  let mut self := self
  if self.known = true then
    self := ({ self with area := some new_bbox } : (Gen.proj.Proj α))
  return self

@[nospecialize] def Gen.proj.Proj.as_proj_string {α : Type} [Num α] (self : (Gen.proj.Proj α)) (layout : Gen.iso19111.pipeline.ProjStringLayout) : (Except Gen.proj.ProjError String) :=
  match (self.body, self.pipeline) with | (Gen.proj.Body.Native _, some pipeline) => .ok (Gen.iso19111.pipeline.Pipeline.render (α := α) pipeline layout) | _ => .error Gen.proj.ProjError.Definition

@[nospecialize] def Gen.proj.Proj.axis_order {α : Type} [Num α] (self : (Gen.proj.Proj α)) (direction : Gen.proj.Direction) : (Except Gen.proj.ProjError Gen.proj.bounds.Order) :=
  match self.body with | Gen.proj.Body.Iso _ => .ok Gen.proj.bounds.Order.LonLat | Gen.proj.Body.Native _ => (let text := Rs.join (Rs.words self.definition) " "; let order := match direction with | Gen.proj.Direction.Forward => (if (Rs.endsWith text (Rs.pStr (Gen.proj.bounds.FORWARD_LON_LAT (α := α) : String))) = true then (some Gen.proj.bounds.Order.LonLat) else (if (Rs.endsWith text (Rs.pStr (Gen.proj.bounds.FORWARD_LAT_LON (α := α) : String))) = true then (some Gen.proj.bounds.Order.LatLon) else none)) | Gen.proj.Direction.Inverse => (if (Rs.startsWith text (Rs.pStr (Gen.proj.bounds.INVERSE_LON_LAT (α := α) : String))) = true then (some Gen.proj.bounds.Order.LonLat) else (if (Rs.startsWith text (Rs.pStr (Gen.proj.bounds.INVERSE_LAT_LON (α := α) : String))) = true then (some Gen.proj.bounds.Order.LatLon) else none)); Rs.okOr order (Gen.proj.ProjError.Conversion "Unable to retrieve target CRS")) | Gen.proj.Body.Single => .error (Gen.proj.ProjError.Conversion "NULL transformation not allowed.")

@[nospecialize] def Gen.proj.Proj.degree_output {α : Type} [Num α] (self : (Gen.proj.Proj α)) (direction : Gen.proj.Direction) : Bool :=
  match self.body with | Gen.proj.Body.Native op => Gen.engine.Operation.degree_output (α := α) op (decide (direction = Gen.proj.Direction.Inverse)) | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.degree_output (α := α) pipeline direction | Gen.proj.Body.Single => false

@[nospecialize] def Gen.proj.Proj.is_single_crs {α : Type} [Num α] (self : (Gen.proj.Proj α)) : Bool :=
  match self.body with | Gen.proj.Body.Single => true | Gen.proj.Body.Native _ => (Rs.words self.definition).any (fun (word : String) => decide (((Rs.stripPrefix word (Rs.pChar '+')).getD word) = "type=crs")) | Gen.proj.Body.Iso _ => false

@[nospecialize] def Gen.proj.crs_to_crs_options {α : Type} [Num α] (options : (Option (Array String))) : (Except Gen.proj.ProjCreateError (Gen.proj.ForceOver × (Gen.iso19111.select.FacadeRequest α))) := do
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

@[nospecialize] def Gen.proj.Proj.degree_input {α : Type} [Num α] (self : (Gen.proj.Proj α)) (direction : Gen.proj.Direction) : Bool :=
  Gen.proj.Proj.degree_output (α := α) self (Gen.proj.Direction.opposite (α := α) direction)

@[nospecialize] def Gen.proj.Proj.force_over {α : Type} [Num α] (self : (Gen.proj.Proj α)) : Gen.proj.ForceOver :=
  self.over

@[nospecialize] def Gen.proj.Proj.is_equivalent_to {α : Type} [Num α] (self : (Gen.proj.Proj α)) (other : (Gen.proj.Proj α)) : Bool :=
  match (self.body, other.body) with | (Gen.proj.Body.Iso a, Gen.proj.Body.Iso b) => Gen.proj_iso.IsoPipeline.is_equivalent_to (α := α) a b | (Gen.proj.Body.Native _, Gen.proj.Body.Native _) | (Gen.proj.Body.Single, Gen.proj.Body.Single) => decide (self.definition = other.definition) | _ => false

@[nospecialize] def Gen.proj.Proj.is_transform {α : Type} [Num α] (self : (Gen.proj.Proj α)) : Bool :=
  !(match self.body with | Gen.proj.Body.Single => true | _ => false)

@[nospecialize] def Gen.proj.Proj.last_used_iso {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) :=
  match self.body with | Gen.proj.Body.Iso pipeline => Option.map (fun (item : (Gen.iso19111.alternatives.Item α)) => item.iso) (Gen.proj_iso.IsoPipeline.current_item (α := α) pipeline) | _ => none

@[nospecialize] def Gen.proj.Proj.last_used_operation {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option (Gen.proj.Proj α)) := do
  match self.body with
  | Gen.proj.Body.Iso pipeline =>
    let t'2 := Gen.proj_iso.IsoPipeline.current_item (α := α) pipeline
    match t'2 with
    | some item =>
      let t'4 ← item.definition
      let definition := t'4
      let t'5 ← item.operation
      let t'6 ← t'5
      let op := t'6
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

@[nospecialize] def Gen.proj.Proj.name {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option String) :=
  match self.body with | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.operation_name (α := α) pipeline | Gen.proj.Body.Native _ => self.candidate_name | Gen.proj.Body.Single => none

@[nospecialize] def Gen.proj.Proj.native_operation {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option (Gen.engine.Operation α)) :=
  match self.body with | Gen.proj.Body.Native operation => some operation | _ => none

@[nospecialize] def Gen.proj.Proj.normalized_description {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option String) :=
  match self.body with | Gen.proj.Body.Iso pipeline => some (Gen.proj_iso.IsoPipeline.normalized_description (α := α) pipeline) | _ => none

@[nospecialize] def Gen.proj.Proj.normalized_time {α : Type} [Num α] (self : (Gen.proj.Proj α)) (direction : Gen.proj.Direction) : (Option α) :=
  match self.body with | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.normalized_time (α := α) pipeline direction | _ => none

@[nospecialize] def Gen.proj.Proj.pair_axis_swaps {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option (Bool × Bool)) :=
  match self.body with | Gen.proj.Body.Iso pipeline => some (Gen.proj_iso.IsoPipeline.axis_swaps (α := α) pipeline) | _ => none

@[nospecialize] def Gen.proj.Proj.single_operation {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) :=
  match self.body with | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.single_operation (α := α) pipeline | _ => none

@[nospecialize] def Gen.proj.Proj.source_crs {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match self.body with | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.source_crs (α := α) pipeline | _ => none

@[nospecialize] def Gen.proj.Proj.target_crs {α : Type} [Num α] (self : (Gen.proj.Proj α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match self.body with | Gen.proj.Body.Iso pipeline => Gen.proj_iso.IsoPipeline.target_crs (α := α) pipeline | _ => none

@[nospecialize] def Gen.proj.ProjBuilder.default' {α : Type} [Num α] : (Gen.proj.ProjBuilder α) :=
  Gen.proj.ProjBuilder.new (α := α)

@[nospecialize] def Gen.proj.ProjBuilder.lib_info {α : Type} [Num α] (self : (Gen.proj.ProjBuilder α)) : (Except Gen.proj.ProjError Gen.proj.Info) :=
  .ok ((Gen.proj.port_info (α := α)) (Gen.network.GridContext.searchpath (α := α) self.net))

end ProjModel

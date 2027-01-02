-- Written by formal/extract from src/api/transformer.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.api.backend
import ProjModel.Gen.api.context.s03
import ProjModel.Gen.api.crs.s00
import ProjModel.Gen.api.crs.s04
import ProjModel.Gen.api.error
import ProjModel.Gen.api.point
import ProjModel.Gen.context.s04
import ProjModel.Gen.crs.s15
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.alternatives.s03
import ProjModel.Gen.iso19111.alternatives.s16
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.select.s00
import ProjModel.Gen.iso19111.select.s01
import ProjModel.Gen.iso19111.select.s04
import ProjModel.Gen.iso19111.select.s17
import ProjModel.Gen.network.s02
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj_iso.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.api.transformer.AxisOrder where
  | Authority
  | Gis
deriving Inhabited, Repr, DecidableEq
def Gen.api.transformer.AxisOrder.toIdx : Gen.api.transformer.AxisOrder → Int
  | .Authority => 0
  | .Gis => 1

inductive Gen.api.transformer.Ballpark where
  | Allowed
  | Forbidden
deriving Inhabited, Repr, DecidableEq
def Gen.api.transformer.Ballpark.toIdx : Gen.api.transformer.Ballpark → Int
  | .Allowed => 0
  | .Forbidden => 1

inductive Gen.api.transformer.OnlyBest where
  | Default
  | Yes
  | No
deriving Inhabited, Repr, DecidableEq
def Gen.api.transformer.OnlyBest.toIdx : Gen.api.transformer.OnlyBest → Int
  | .Default => 0
  | .Yes => 1
  | .No => 2

structure Gen.api.transformer.OperationInfo (α : Type) where
  name : (Option String)
  accuracy : (Option α)
  proj_string : (Option String)
  ballpark : Bool
deriving Inhabited

@[nospecialize] def Gen.api.transformer.OperationInfo.accuracy' {α : Type} [Num α] (self : (Gen.api.transformer.OperationInfo α)) : (Option α) :=
  self.accuracy

@[nospecialize] def Gen.api.transformer.OperationInfo.beq {α : Type} [Num α] (a b : (Gen.api.transformer.OperationInfo α)) : Bool :=
  (decide (a.name = b.name)) && (match a.accuracy, b.accuracy with | some x, some y => (decide (Num.eq x y)) | none, none => true | _, _ => false) && (decide (a.proj_string = b.proj_string)) && (decide (a.ballpark = b.ballpark))

@[nospecialize] def Gen.api.transformer.OperationInfo.is_ballpark {α : Type} [Num α] (self : (Gen.api.transformer.OperationInfo α)) : Bool :=
  self.ballpark

@[nospecialize] def Gen.api.transformer.OperationInfo.name' {α : Type} [Num α] (self : (Gen.api.transformer.OperationInfo α)) : (Option String) :=
  self.name

@[nospecialize] def Gen.api.transformer.OperationInfo.proj_string' {α : Type} [Num α] (self : (Gen.api.transformer.OperationInfo α)) : (Option String) :=
  self.proj_string

structure Gen.api.transformer.SingleInfo (α : Type) where
  definition : String
  name : String
  accuracy : (Option α)
  ballpark : Bool
deriving Inhabited

inductive Gen.api.transformer.Route (α : Type) where
  | Single (f0 : (Gen.engine.Operation α)) (f1 : (Gen.api.transformer.SingleInfo α))
  | Several (f0 : (Gen.iso19111.alternatives.Alternatives α))
  | Unavailable (f0 : String)
deriving Inhabited

@[nospecialize] def Gen.api.transformer.SLICE_CHUNK {α : Type} [Num α] : Int :=
  (4096 : Int)

inductive Gen.api.transformer.Swap where
  | Kept
  | Swapped
deriving Inhabited, Repr, DecidableEq
def Gen.api.transformer.Swap.toIdx : Gen.api.transformer.Swap → Int
  | .Kept => 0
  | .Swapped => 1

@[nospecialize] def Gen.api.transformer.Swap.of {α : Type} [Num α] (crs : (Gen.api.crs.Crs α)) : Gen.api.transformer.Swap :=
  if ((Gen.proj_iso.swaps_for_visualization (α := α)) crs.object) = true then Gen.api.transformer.Swap.Swapped else Gen.api.transformer.Swap.Kept

structure Gen.api.transformer.Transformer (α : Type) where
  route : (Gen.api.transformer.Route α)
  source : (Gen.api.crs.Crs α)
  target : (Gen.api.crs.Crs α)
  context : (Gen.api.context.Context α)
  order : Gen.api.transformer.AxisOrder
  backend : Gen.api.backend.Backend
  source_swapped : Gen.api.transformer.Swap
  target_swapped : Gen.api.transformer.Swap
  area : (Option (Gen.api.crs.BBox α))
  ballpark : Gen.api.transformer.Ballpark
deriving Inhabited

structure Gen.api.transformer.TransformerBuilder (α : Type) where
  source : (Gen.api.crs.Crs α)
  target : (Gen.api.crs.Crs α)
  area : (Option (Gen.api.crs.BBox α))
  only_best : Gen.api.transformer.OnlyBest
  ballpark : Gen.api.transformer.Ballpark
  order : Gen.api.transformer.AxisOrder
  backend : Gen.api.backend.Backend
deriving Inhabited

@[nospecialize] def Gen.api.transformer.Transformer.builder {α : Type} [Num α] (source : (Gen.api.crs.Crs α)) (target : (Gen.api.crs.Crs α)) : (Gen.api.transformer.TransformerBuilder α) :=
  ({ source := source, target := target, area := none, only_best := Gen.api.transformer.OnlyBest.Default, ballpark := Gen.api.transformer.Ballpark.Allowed, order := Gen.api.transformer.AxisOrder.Authority, backend := Gen.api.backend.Backend.Auto } : (Gen.api.transformer.TransformerBuilder α))

@[nospecialize] def Gen.api.transformer.Transformer.map {α : Type} [Num α] (self : (Gen.api.transformer.Transformer α)) (coord : (Gen.engine.Coord α)) (way : Gen.proj.Direction) : (Except Gen.api.error.Error (Gen.engine.Coord α)) := do
  match (self.route, way) with
  | (Gen.api.transformer.Route.Single operation _, Gen.proj.Direction.Forward) =>
    let t'1 ← Except.mapError (Gen.api.error.Error.from_TransformError (α := α)) (Gen.engine.Operation.forward (α := α) operation coord)
    return t'1
  | (Gen.api.transformer.Route.Single operation _, Gen.proj.Direction.Inverse) =>
    let t'2 ← Except.mapError (Gen.api.error.Error.from_TransformError (α := α)) (Gen.engine.Operation.inverse (α := α) operation coord)
    return t'2
  | (Gen.api.transformer.Route.Several alternatives, Gen.proj.Direction.Forward) =>
    let t'3 ← Except.mapError (Gen.api.error.Error.from_AlternativeError (α := α)) (Gen.iso19111.alternatives.Alternatives.forward (α := α) alternatives coord)
    return t'3
  | (Gen.api.transformer.Route.Several alternatives, Gen.proj.Direction.Inverse) =>
    let t'4 ← Except.mapError (Gen.api.error.Error.from_AlternativeError (α := α)) (Gen.iso19111.alternatives.Alternatives.inverse (α := α) alternatives coord)
    return t'4
  | (Gen.api.transformer.Route.Unavailable message, _) =>
    throw (Gen.api.error.Error.MissingGrid message)

@[nospecialize] def Gen.api.transformer.Transformer.swaps {α : Type} [Num α] (self : (Gen.api.transformer.Transformer α)) (way : Gen.proj.Direction) : (Gen.api.transformer.Swap × Gen.api.transformer.Swap) := Id.run do
  if self.order = Gen.api.transformer.AxisOrder.Authority then
    return (Gen.api.transformer.Swap.Kept, Gen.api.transformer.Swap.Kept)
  match way with
  | Gen.proj.Direction.Forward =>
    return (self.source_swapped, self.target_swapped)
  | Gen.proj.Direction.Inverse =>
    return (self.target_swapped, self.source_swapped)

@[nospecialize] def Gen.api.transformer.from_coord {α : Type} [Num α] (coord : (Gen.engine.Coord α)) (time_in : α) (swap : Gen.api.transformer.Swap) : (Gen.api.point.Point α) :=
  (let (x, y) := if swap = Gen.api.transformer.Swap.Swapped then (coord.y, coord.x) else (coord.x, coord.y); ({ x := x, y := y, z := coord.z, t := if (Num.isInfinite time_in) = true then time_in else coord.t } : (Gen.api.point.Point α)))

@[nospecialize] def Gen.api.transformer.to_coord {α : Type} [Num α] (point : (Gen.api.point.Point α)) (swap : Gen.api.transformer.Swap) : (Except Gen.api.error.Error (Gen.engine.Coord α)) := do
  if ¬ (((((Num.isFinite point.x) = true) ∧ ((Num.isFinite point.y) = true)) ∧ ((Num.isFinite point.z) = true)) ∧ (¬ ((Num.isNan point.t) = true))) then
    throw Gen.api.error.Error.InvalidCoordinate
  let (x, y) := if swap = Gen.api.transformer.Swap.Swapped then (point.y, point.x) else (point.x, point.y)
  return ({ x := x, y := y, z := point.z, t := if (Num.isInfinite point.t) = true then (0.0 : α) else point.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.api.transformer.Transformer.run {α : Type} [Num α] (self : (Gen.api.transformer.Transformer α)) (point : (Gen.api.point.Point α)) (way : Gen.proj.Direction) : (Except Gen.api.error.Error (Gen.api.point.Point α)) := do
  let (from', to) := Gen.api.transformer.Transformer.swaps (α := α) self way
  let t'1 ← (Gen.api.transformer.to_coord (α := α)) point from'
  let coord := t'1
  let t'2 ← ((Gen.network.with_context (α := α)) self.context.net (fun (_ : Unit) => Gen.api.transformer.Transformer.map (α := α) self coord way) : (Except Gen.api.error.Error (Gen.engine.Coord α)))
  let out := t'2
  return (Gen.api.transformer.from_coord (α := α)) out point.t to

@[nospecialize] def Gen.api.transformer.Transformer.forward {α : Type} [Num α] (self : (Gen.api.transformer.Transformer α)) (point : (Gen.api.point.Point α)) : (Except Gen.api.error.Error (Gen.api.point.Point α)) :=
  Gen.api.transformer.Transformer.run (α := α) self point Gen.proj.Direction.Forward

@[nospecialize] def Gen.api.transformer.Transformer.map_slice {α : Type} [Num α] (self : (Gen.api.transformer.Transformer α)) (coords : (Array (Gen.engine.Coord α))) (way : Gen.proj.Direction) : (Except Gen.api.error.Error (Array (Gen.engine.Coord α))) := do
  let mut coords := coords
  match (self.route, self.backend) with
  | (Gen.api.transformer.Route.Single operation _, Gen.api.backend.Backend.Auto) =>
    let mut failed := Array.replicate (Int.toNat (Int.ofNat coords.size)) none
    match way with
    | Gen.proj.Direction.Forward =>
      let (t'3, t'4) := Gen.engine.Operation.forward_batch (α := α) operation coords failed
      coords := t'3
      failed := t'4
    | Gen.proj.Direction.Inverse =>
      let (t'7, t'8) := Gen.engine.Operation.inverse_batch (α := α) operation coords failed
      coords := t'7
      failed := t'8
    match Rs.getO (failed.filterMap fun x => x) 0 with
    | some error =>
      throw (Gen.api.error.Error.from_TransformError (α := α) error)
    | none =>
      return coords
  | _ =>
    for t'12 in Rs.rangeI 0 (Int.ofNat coords.size) do
      let t'15 := t'12
      let t'16 ← Gen.api.transformer.Transformer.map (α := α) self (Rs.idx coords t'15) way
      coords := Rs.setIdx coords t'15 t'16
    return coords

@[nospecialize] def Gen.api.transformer.Transformer.run_slice {α : Type} [Num α] (self : (Gen.api.transformer.Transformer α)) (points : (Array (Gen.api.point.Point α))) (way : Gen.proj.Direction) : (Except Gen.api.error.Error (Array (Gen.api.point.Point α))) := do
  let mut points := points
  let (from', to) := Gen.api.transformer.Transformer.swaps (α := α) self way
  for point in points do
    let t'1 ← (Gen.api.transformer.to_coord (α := α)) point from'
  let mut block : (Array (Gen.engine.Coord α)) := #[]
  for t'3 in Rs.rangeI 0 ((Int.ofNat points.size + (Gen.api.transformer.SLICE_CHUNK (α := α) : Int) - 1) / (Gen.api.transformer.SLICE_CHUNK (α := α) : Int)) do
    let t'5 := t'3 * (Gen.api.transformer.SLICE_CHUNK (α := α) : Int)
    let t'7 := Rs.imin ((t'3 + 1) * (Gen.api.transformer.SLICE_CHUNK (α := α) : Int)) (Int.ofNat points.size)
    block := #[]
    for point in Rs.slice points t'5 t'7 do
      let t'9 ← (Gen.api.transformer.to_coord (α := α)) point from'
      block := block.push t'9
    let t'11 ← Gen.api.transformer.Transformer.map_slice (α := α) self block way
    block := t'11
    for t'13 in Rs.rangeI 0 (Rs.imin (Int.ofNat (Rs.slice points t'5 t'7).size) (Int.ofNat block.size)) do
      let t'15 := t'13
      let coord := Rs.idx block t'13
      points := Rs.blit points t'5 (Rs.setIdx (Rs.slice points t'5 t'7) t'15 ((Gen.api.transformer.from_coord (α := α)) coord (Rs.idx (Rs.slice points t'5 t'7) t'15).t to))
  return points

@[nospecialize] def Gen.api.transformer.Transformer.forward_slice {α : Type} [Num α] (self : (Gen.api.transformer.Transformer α)) (points : (Array (Gen.api.point.Point α))) : (Except Gen.api.error.Error (Array (Gen.api.point.Point α))) := do
  let mut points := points
  let t'3 := Gen.api.transformer.Transformer.run_slice (α := α) self points Gen.proj.Direction.Forward
  match t'3 with
  | .ok t'2 =>
    points := t'2
  | .error _ => pure ()
  Except.map (fun _ => ()) t'3
  return points

@[nospecialize] def Gen.api.transformer.Transformer.inverse {α : Type} [Num α] (self : (Gen.api.transformer.Transformer α)) (point : (Gen.api.point.Point α)) : (Except Gen.api.error.Error (Gen.api.point.Point α)) :=
  Gen.api.transformer.Transformer.run (α := α) self point Gen.proj.Direction.Inverse

@[nospecialize] def Gen.api.transformer.Transformer.inverse_slice {α : Type} [Num α] (self : (Gen.api.transformer.Transformer α)) (points : (Array (Gen.api.point.Point α))) : (Except Gen.api.error.Error (Array (Gen.api.point.Point α))) := do
  let mut points := points
  let t'3 := Gen.api.transformer.Transformer.run_slice (α := α) self points Gen.proj.Direction.Inverse
  match t'3 with
  | .ok t'2 =>
    points := t'2
  | .error _ => pure ()
  Except.map (fun _ => ()) t'3
  return points

@[nospecialize] def Gen.api.transformer.Transformer.last_used_operation {α : Type} [Num α] (self : (Gen.api.transformer.Transformer α)) : (Option (Gen.api.transformer.OperationInfo α)) := do
  match self.route with
  | Gen.api.transformer.Route.Several alternatives =>
    let t'2 ← Gen.iso19111.alternatives.Alternatives.current_item (α := α) alternatives
    let item := t'2
    some ({ name := some item.name, accuracy := if (decide (item.accuracy ≥ (0.0 : α))) then some item.accuracy else none, proj_string := item.definition, ballpark := item.approximate } : (Gen.api.transformer.OperationInfo α))
  | Gen.api.transformer.Route.Single _ info =>
    some ({ name := some info.name, accuracy := info.accuracy, proj_string := some info.definition, ballpark := info.ballpark } : (Gen.api.transformer.OperationInfo α))
  | Gen.api.transformer.Route.Unavailable _ =>
    none

@[nospecialize] def Gen.api.transformer.domain_of {α : Type} [Num α] (area : (Gen.api.crs.BBox α)) : (Except Gen.api.error.Error (Gen.iso19111.model.ObjectDomain α)) :=
  Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.api.error.Error.InvalidInput ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Except.map (Gen.iso19111.model.ObjectDomain.from_bounding_box (α := α)) ((Gen.iso19111.model.BoundingBox.create (α := α)) area.west area.south area.east area.north))

@[nospecialize] def Gen.api.transformer.Transformer.operations {α : Type} [Num α] (self : (Gen.api.transformer.Transformer α)) : (Except Gen.api.error.Error (Array (Gen.api.transformer.OperationInfo α))) := do
  let t'1 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.api.error.Error.NoOperation ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.context.Context.database (α := α) self.context.legacy)
  let db := t'1
  let mut request := (Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) db ""
  let (t'2, t'3) := Gen.iso19111.factory.CoordinateOperationContext.set_spatial_criterion (α := α) request Gen.iso19111.factory.SpatialCriterion.PartialIntersection
  request := t'3
  let t'4 ← Rs.transposeO (Option.map (Gen.api.transformer.domain_of (α := α)) self.area)
  let (t'5, t'6) := Gen.iso19111.factory.CoordinateOperationContext.set_area_of_interest (α := α) request t'4
  request := t'6
  let (t'7, t'8) := Gen.iso19111.factory.CoordinateOperationContext.set_ballpark_use (α := α) request (match self.ballpark with | Gen.api.transformer.Ballpark.Allowed => Gen.iso19111.factory.BallparkUse.Allow | Gen.api.transformer.Ballpark.Forbidden => Gen.iso19111.factory.BallparkUse.Forbid)
  request := t'8
  let t'9 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.api.error.Error.NoOperation ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) ((Gen.network.with_context (α := α)) self.context.net (fun (_ : Unit) => Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) self.source.object self.target.object request) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))))
  let operations := t'9
  return operations.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => ({ name := some (Gen.iso19111.model.CoordinateOperation.name (α := α) operation), accuracy := Gen.iso19111.model.CoordinateOperation.accuracy (α := α) operation, proj_string := (Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database (α := α) operation db Gen.iso19111.pipeline.ProjLines.Single).toOption, ballpark := Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation } : (Gen.api.transformer.OperationInfo α)))

@[nospecialize] def Gen.api.transformer.TransformerBuilder.allow_ballpark {α : Type} [Num α] (self : (Gen.api.transformer.TransformerBuilder α)) (ballpark : Gen.api.transformer.Ballpark) : (Gen.api.transformer.TransformerBuilder α) := Id.run do
  let mut self := self
  self := ({ self with ballpark := ballpark } : (Gen.api.transformer.TransformerBuilder α))
  return self

@[nospecialize] def Gen.api.transformer.TransformerBuilder.area_of_interest {α : Type} [Num α] (self : (Gen.api.transformer.TransformerBuilder α)) (area : (Gen.api.crs.BBox α)) : (Gen.api.transformer.TransformerBuilder α) := Id.run do
  let mut self := self
  self := ({ self with area := some area } : (Gen.api.transformer.TransformerBuilder α))
  return self

@[nospecialize] def Gen.api.transformer.TransformerBuilder.backend' {α : Type} [Num α] (self : (Gen.api.transformer.TransformerBuilder α)) (backend : Gen.api.backend.Backend) : (Gen.api.transformer.TransformerBuilder α) := Id.run do
  let mut self := self
  self := ({ self with backend := backend } : (Gen.api.transformer.TransformerBuilder α))
  return self

@[nospecialize] def Gen.api.transformer.TransformerBuilder.select {α : Type} [Num α] (self : (Gen.api.transformer.TransformerBuilder α)) (policy : Gen.iso19111.alternatives.BestPolicy) : (Except Gen.api.error.Error (Gen.api.transformer.Route α)) := do
  let context := self.source.context
  let t'1 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.api.error.Error.Crs ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.context.Context.database (α := α) context.legacy)
  let db := t'1
  let t'2 ← Rs.transposeO (Option.map (Gen.api.transformer.domain_of (α := α)) self.area)
  let request := ({ policy := policy, filter := ({ accuracy := none, ballpark := match self.ballpark with | Gen.api.transformer.Ballpark.Allowed => Gen.iso19111.select.Ballpark.Allowed | Gen.api.transformer.Ballpark.Forbidden => Gen.iso19111.select.Ballpark.Forbidden, area_of_interest := none } : (Gen.iso19111.select.CandidateFilter α)), authority := "", area := t'2, epochs := (none, none) } : (Gen.iso19111.select.SelectionRequest α))
  let t'3 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.api.error.Error.NoOperation ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) ((Gen.network.with_context (α := α)) context.net (fun (_ : Unit) => (Gen.iso19111.select.select_alternatives_for_crs (α := α)) db self.source.object self.target.object (Gen.api.crs.Crs.name (α := α) self.source, Gen.api.crs.Crs.name (α := α) self.target) request) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.Selection α)))
  let selection := t'3
  match selection with
  | Gen.iso19111.select.Selection.Several alternatives =>
    return Gen.api.transformer.Route.Several alternatives
  | Gen.iso19111.select.Selection.Single (Gen.iso19111.select.BestOperation.Pipeline definition _ name accuracy ballpark) =>
    let t'6 ← Except.mapError (fun (error : Gen.engine.CreateError) => Gen.api.error.Error.NoOperation ((Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")) ((Gen.network.with_context (α := α)) context.net (fun (_ : Unit) => (Gen.engine.Operation.create (α := α)) definition) : (Except Gen.engine.CreateError (Gen.engine.Operation α)))
    let operation := t'6
    return Gen.api.transformer.Route.Single operation ({ definition := definition, name := name, accuracy := accuracy, ballpark := ballpark } : (Gen.api.transformer.SingleInfo α))
  | Gen.iso19111.select.Selection.Single (Gen.iso19111.select.BestOperation.MissingGrid message) =>
    if policy = Gen.iso19111.alternatives.BestPolicy.Error then
      throw (Gen.api.error.Error.MissingGrid message)
    else
      return Gen.api.transformer.Route.Unavailable message
  | Gen.iso19111.select.Selection.Single (Gen.iso19111.select.BestOperation.Refused message) =>
    throw (Gen.api.error.Error.MissingGrid message)

@[nospecialize] def Gen.api.transformer.TransformerBuilder.build {α : Type} [Num α] (self : (Gen.api.transformer.TransformerBuilder α)) : (Except Gen.api.error.Error (Gen.api.transformer.Transformer α)) := do
  let policy : Gen.iso19111.alternatives.BestPolicy := match self.only_best with | Gen.api.transformer.OnlyBest.Default => (match self.source.context.net.only_best_default with | none => Gen.iso19111.alternatives.BestPolicy.Warn | some true => Gen.iso19111.alternatives.BestPolicy.Error | some false => Gen.iso19111.alternatives.BestPolicy.Discard) | Gen.api.transformer.OnlyBest.Yes => Gen.iso19111.alternatives.BestPolicy.Error | Gen.api.transformer.OnlyBest.No => Gen.iso19111.alternatives.BestPolicy.Discard
  let t'1 ← Gen.api.transformer.TransformerBuilder.select (α := α) self policy
  let route := t'1
  return ({ route := route, source := self.source, target := self.target, context := self.source.context, order := self.order, backend := self.backend, source_swapped := (Gen.api.transformer.Swap.of (α := α)) self.source, target_swapped := (Gen.api.transformer.Swap.of (α := α)) self.target, area := self.area, ballpark := self.ballpark } : (Gen.api.transformer.Transformer α))

@[nospecialize] def Gen.api.transformer.TransformerBuilder.normalize_axis_order {α : Type} [Num α] (self : (Gen.api.transformer.TransformerBuilder α)) : (Gen.api.transformer.TransformerBuilder α) := Id.run do
  let mut self := self
  self := ({ self with order := Gen.api.transformer.AxisOrder.Gis } : (Gen.api.transformer.TransformerBuilder α))
  return self

@[nospecialize] def Gen.api.transformer.TransformerBuilder.only_best' {α : Type} [Num α] (self : (Gen.api.transformer.TransformerBuilder α)) (only_best : Gen.api.transformer.OnlyBest) : (Gen.api.transformer.TransformerBuilder α) := Id.run do
  let mut self := self
  self := ({ self with only_best := only_best } : (Gen.api.transformer.TransformerBuilder α))
  return self

end ProjModel

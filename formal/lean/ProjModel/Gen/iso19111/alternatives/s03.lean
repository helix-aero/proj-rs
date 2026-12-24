-- Written by formal/extract from src/iso19111/alternatives.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.alternatives.s01
import ProjModel.Gen.iso19111.alternatives_index.s00
import ProjModel.Gen.iso19111.alternatives_index.s01
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.network.s02
import ProjModel.Gen.proj.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.alternatives.Item (α : Type) where
  name : String
  iso : (Gen.iso19111.model.CoordinateOperation α)
  definition : (Option String)
  operation : (Option (Option (Gen.engine.Operation α)))
  instantiable : Bool
  grid_free : Bool
  grid_message : String
  bounds : (Gen.iso19111.alternatives.Bounds α)
  pseudo_area : α
  accuracy : α
  offshore : Bool
  unknown_area : Bool
  priority : Bool
  lon_lat_degree : Bool
  lat_lon_degree : Bool
  target_bounds : (Gen.iso19111.alternatives.Bounds α)
  target_lon_lat_degree : Bool
  target_lat_lon_degree : Bool
  approximate : Bool
deriving Inhabited

inductive Gen.iso19111.alternatives.SourceAxes (α : Type) where
  | Plain
  | Geocentric (f0 : (Gen.engine.Operation α))
deriving Inhabited

structure Gen.iso19111.alternatives.Alternatives (α : Type) where
  items : (Array (Gen.iso19111.alternatives.Item α))
  grids : (Option (Gen.network.GridContext α))
  policy : Gen.iso19111.alternatives.BestPolicy
  source_axes : (Gen.iso19111.alternatives.SourceAxes α)
  target_axes : (Gen.iso19111.alternatives.SourceAxes α)
  first_axis : Gen.iso19111.alternatives.FirstAxis
  warn : Bool
  current : Int
  last_failure : (Option String)
  creation : (Array Gen.iso19111.alternatives.LogLine)
  forward_index : (Option (Option (Gen.iso19111.alternatives_index.BoxIndex α)))
  inverse_index : (Option (Option (Gen.iso19111.alternatives_index.BoxIndex α)))
deriving Inhabited

opaque Gen.iso19111.alternatives.Alternatives.transform {α : Type} [Num α] (a0 : (Gen.iso19111.alternatives.Alternatives α)) (a1 : (Gen.engine.Coord α)) (a2 : Gen.proj.Direction) (a3 : (Array Gen.iso19111.alternatives.LogLine)) : (Except Gen.iso19111.alternatives.AlternativeError ((Gen.engine.Coord α) × (Array Gen.iso19111.alternatives.LogLine)))

def Gen.iso19111.alternatives.Alternatives.forward_logged {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) (coord : (Gen.engine.Coord α)) (log : (Array Gen.iso19111.alternatives.LogLine)) : (Except Gen.iso19111.alternatives.AlternativeError ((Gen.engine.Coord α) × (Array Gen.iso19111.alternatives.LogLine))) := do
  let mut log := log
  let t'3 := Gen.iso19111.alternatives.Alternatives.transform (α := α) self coord Gen.proj.Direction.Forward log
  match t'3 with
  | .ok (t'1, t'2) =>
    log := t'2
  | .error _ => pure ()
  let t'4 ← Except.map (fun x => x.1) t'3
  return (t'4, log)

def Gen.iso19111.alternatives.Alternatives.forward {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) (coord : (Gen.engine.Coord α)) : (Except Gen.iso19111.alternatives.AlternativeError (Gen.engine.Coord α)) := do
  let t'3 := Gen.iso19111.alternatives.Alternatives.forward_logged (α := α) self coord #[]
  match t'3 with
  | .ok (t'1, t'2) =>
    pure ()
  | .error _ => pure ()
  Except.map (fun x => x.1) t'3

def Gen.iso19111.alternatives.Alternatives.inverse {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) (coord : (Gen.engine.Coord α)) : (Except Gen.iso19111.alternatives.AlternativeError (Gen.engine.Coord α)) := do
  let t'3 := Gen.iso19111.alternatives.Alternatives.transform (α := α) self coord Gen.proj.Direction.Inverse #[]
  match t'3 with
  | .ok (t'1, t'2) =>
    pure ()
  | .error _ => pure ()
  Except.map (fun x => x.1) t'3

def Gen.iso19111.alternatives.Alternatives.current_index {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) : (Option Int) :=
  (let index := self.current; if (decide (index ≠ (Gen.iso19111.alternatives.NO_CURRENT (α := α) : Int))) then some index else none)

def Gen.iso19111.alternatives.Alternatives.current_item {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) : (Option (Gen.iso19111.alternatives.Item α)) :=
  (Gen.iso19111.alternatives.Alternatives.current_index (α := α) self).bind (fun (best : Int) => Rs.getO self.items best)

def Gen.iso19111.alternatives.Alternatives.new {α : Type} [Num α] (items : (Array (Gen.iso19111.alternatives.Item α))) (grids : (Option (Gen.network.GridContext α))) (policy : Gen.iso19111.alternatives.BestPolicy) (source_axes : (Gen.iso19111.alternatives.SourceAxes α)) (target_axes : (Gen.iso19111.alternatives.SourceAxes α)) (first_axis : Gen.iso19111.alternatives.FirstAxis) : (Gen.iso19111.alternatives.Alternatives α) :=
  ({ items := items, grids := Option.map (fun x => x) grids, policy := policy, source_axes := source_axes, target_axes := target_axes, first_axis := first_axis, warn := decide (policy = Gen.iso19111.alternatives.BestPolicy.Warn), current := (Gen.iso19111.alternatives.NO_CURRENT (α := α) : Int), last_failure := none, creation := #[], forward_index := none, inverse_index := none } : (Gen.iso19111.alternatives.Alternatives α))

opaque Gen.iso19111.alternatives.Alternatives.warned_at_creation {α : Type} [Num α] (a0 : (Gen.iso19111.alternatives.Alternatives α)) (a1 : Gen.iso19111.alternatives.LogLine) : (Gen.iso19111.alternatives.Alternatives α)

def Gen.iso19111.alternatives.Alternatives.axes {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) (way : Gen.proj.Direction) : (Gen.iso19111.alternatives.SourceAxes α) :=
  match way with | Gen.proj.Direction.Forward => self.source_axes | Gen.proj.Direction.Inverse => self.target_axes

def Gen.iso19111.alternatives.Alternatives.box_point {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) (coord : (Gen.engine.Coord α)) (way : Gen.proj.Direction) : (Option (α × α)) :=
  match Gen.iso19111.alternatives.Alternatives.axes (α := α) self way with | Gen.iso19111.alternatives.SourceAxes.Plain => some (coord.x, coord.y) | Gen.iso19111.alternatives.SourceAxes.Geocentric to_geographic => Option.map (fun (lonlat : (Gen.engine.Coord α)) => (lonlat.x, lonlat.y)) (Gen.engine.Operation.forward (α := α) to_geographic coord).toOption

def Gen.iso19111.alternatives.Alternatives.lock_last_failure {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) : (Option String) :=
  (.ok self.last_failure : Except Unit _).toOption.getD default

def Gen.iso19111.alternatives.Alternatives.last_failure_value {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) : (Option String) :=
  Gen.iso19111.alternatives.Alternatives.lock_last_failure (α := α) self

def Gen.iso19111.alternatives.Alternatives.clone {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) : (Gen.iso19111.alternatives.Alternatives α) :=
  ({ items := self.items, grids := self.grids, policy := self.policy, source_axes := self.source_axes, target_axes := self.target_axes, first_axis := self.first_axis, warn := self.warn, current := self.current, last_failure := Gen.iso19111.alternatives.Alternatives.last_failure_value (α := α) self, creation := self.creation, forward_index := self.forward_index, inverse_index := self.inverse_index } : (Gen.iso19111.alternatives.Alternatives α))

def Gen.iso19111.alternatives.Alternatives.covers {α : Type} [Num α] (bounds : (Gen.iso19111.alternatives.Bounds α)) (order : Gen.iso19111.alternatives.DegreeOrder) (point : (Option (α × α))) (axes : (Gen.iso19111.alternatives.SourceAxes α)) : Bool := Id.run do
  if (match axes with | Gen.iso19111.alternatives.SourceAxes.Geocentric _ => true | _ => false) = true then
    let world := (((decide (Num.eq bounds.min_x (-180.0 : α))) && (decide (Num.eq bounds.min_y (-90.0 : α)))) && (decide (Num.eq bounds.max_x (180.0 : α)))) && (decide (Num.eq bounds.max_y (90.0 : α)))
    return world || ((Option.map (fun ((x, y) : (α × α)) => (Gen.iso19111.alternatives.inside (α := α)) bounds x y) point).getD false)
  let some (x, y) := point
    | return false
  if ((Gen.iso19111.alternatives.inside (α := α)) bounds x y) = true then
    return true
  if ((((order.lon_lat = true) ∧ (y ≥ bounds.min_y)) ∧ (y ≤ bounds.max_y)) ∧ (((Gen.iso19111.alternatives.normalize_longitude (α := α)) x) ≥ bounds.min_x)) ∧ (((Gen.iso19111.alternatives.normalize_longitude (α := α)) x) ≤ bounds.max_x) then
    return true
  return (((order.lat_lon && (decide (x ≥ bounds.min_x))) && (decide (x ≤ bounds.max_x))) && (decide (((Gen.iso19111.alternatives.normalize_longitude (α := α)) y) ≥ bounds.min_y))) && (decide (((Gen.iso19111.alternatives.normalize_longitude (α := α)) y) ≤ bounds.max_y))

def Gen.iso19111.alternatives.Alternatives.creation_log {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) : (Array Gen.iso19111.alternatives.LogLine) :=
  self.creation

def Gen.iso19111.alternatives.Alternatives.is_empty {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) : Bool :=
  self.items.isEmpty

def Gen.iso19111.alternatives.Alternatives.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) (other : (Gen.iso19111.alternatives.Alternatives α)) : Bool :=
  (decide ((Int.ofNat self.items.size) = (Int.ofNat other.items.size))) && ((self.items.zip other.items).all (fun ((a, b) : ((Gen.iso19111.alternatives.Item α) × (Gen.iso19111.alternatives.Item α))) => ((((decide (a.name = b.name)) && (decide ((Gen.iso19111.alternatives.Bounds.beq (α := α) a.bounds b.bounds) = true))) && (decide ((Gen.iso19111.alternatives.Bounds.beq (α := α) a.target_bounds b.target_bounds) = true))) && (decide (Num.eq a.accuracy b.accuracy))) && (decide (a.definition = b.definition))))

def Gen.iso19111.alternatives.Alternatives.lat_or_northing_first {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) : Bool :=
  decide (self.first_axis = Gen.iso19111.alternatives.FirstAxis.LatitudeOrNorthing)

def Gen.iso19111.alternatives.Alternatives.len {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) : Int :=
  Int.ofNat self.items.size

def Gen.iso19111.alternatives.Alternatives.nearby {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) (point : (Option (α × α))) (way : Gen.proj.Direction) : (Option (Array Int)) := do
  let MIN_CANDIDATES : Int := (6 : Int)
  let t'1 ← point
  let (x, y) := t'1
  if (match Gen.iso19111.alternatives.Alternatives.axes (α := α) self way with | Gen.iso19111.alternatives.SourceAxes.Geocentric _ => true | _ => false) = true then
    return (← none)
  let cell := match way with | Gen.proj.Direction.Forward => self.forward_index | Gen.proj.Direction.Inverse => self.inverse_index
  let t'2 ← cell.getD ((fun (_ : Unit) => if (decide ((Int.ofNat self.items.size) ≥ MIN_CANDIDATES)) then some (let boxes := self.items.map (fun (item : (Gen.iso19111.alternatives.Item α)) => match way with | Gen.proj.Direction.Forward => (item.bounds, ({ lon_lat := item.lon_lat_degree, lat_lon := item.lat_lon_degree } : Gen.iso19111.alternatives.DegreeOrder)) | Gen.proj.Direction.Inverse => (item.target_bounds, ({ lon_lat := item.target_lon_lat_degree, lat_lon := item.target_lat_lon_degree } : Gen.iso19111.alternatives.DegreeOrder))); (Gen.iso19111.alternatives_index.BoxIndex.build (α := α)) boxes) else none) ())
  let index := t'2
  Gen.iso19111.alternatives_index.BoxIndex.candidates (α := α) index x y

def Gen.iso19111.alternatives.Alternatives.pick {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) (candidates : (Array Int)) (point : (Option (α × α))) (excluded : (Array (Option Int))) (instantiability : Gen.iso19111.alternatives.Instantiability) (way : Gen.proj.Direction) : (Option Int) := Id.run do
  let axes := Gen.iso19111.alternatives.Alternatives.axes (α := α) self way
  let mut best : (Option Int) := none
  let mut best_accuracy := (1.7976931348623157e308 : α)
  for index in candidates do
    let item := Rs.idx self.items index
    if (excluded.contains (some index)) = true then
      continue
    let covered := match way with | Gen.proj.Direction.Forward => (Gen.iso19111.alternatives.Alternatives.covers (α := α)) item.bounds ({ lon_lat := item.lon_lat_degree, lat_lon := item.lat_lon_degree } : Gen.iso19111.alternatives.DegreeOrder) point axes | Gen.proj.Direction.Inverse => (Gen.iso19111.alternatives.Alternatives.covers (α := α)) item.target_bounds ({ lon_lat := item.target_lon_lat_degree, lat_lon := item.target_lat_lon_degree } : Gen.iso19111.alternatives.DegreeOrder) point axes
    if ¬ (covered = true) then
      continue
    let accepted := match best with | none => true | some chosen => (let chosen'1 := Rs.idx self.items chosen; let more_accurate := (decide (item.accuracy ≥ (0.0 : α))) && (decide (item.accuracy < best_accuracy)); let same_accuracy_smaller_area := (((decide (Num.eq item.accuracy best_accuracy)) && (decide (item.pseudo_area < chosen'1.pseudo_area))) && (!(item.unknown_area && (!chosen'1.unknown_area)))) && (!chosen'1.priority); (more_accurate || same_accuracy_smaller_area) && (!item.offshore))
    if (¬ (accepted = true)) ∨ ((instantiability = Gen.iso19111.alternatives.Instantiability.InstantiableOnly) ∧ (¬ (item.instantiable = true))) then
      continue
    best := some index
    best_accuracy := item.accuracy
  return best

def Gen.iso19111.alternatives.Alternatives.policy' {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) : Gen.iso19111.alternatives.BestPolicy :=
  self.policy

def Gen.iso19111.alternatives.Alternatives.restore_state {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) (state : Gen.iso19111.alternatives.PointState) : Unit := Id.run do
  return ()

def Gen.iso19111.alternatives.Alternatives.save_state {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) : Gen.iso19111.alternatives.PointState :=
  ({ current := Gen.iso19111.alternatives.Alternatives.current_index (α := α) self, warn := self.warn, last_failure := Gen.iso19111.alternatives.Alternatives.last_failure_value (α := α) self } : Gen.iso19111.alternatives.PointState)

def Gen.iso19111.alternatives.Alternatives.suggest {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) (point : (Option (α × α))) (excluded : (Array (Option Int))) (instantiability : Gen.iso19111.alternatives.Instantiability) (way : Gen.proj.Direction) : (Option Int) :=
  match Gen.iso19111.alternatives.Alternatives.nearby (α := α) self point way with | some list => Gen.iso19111.alternatives.Alternatives.pick (α := α) self list point excluded instantiability way | none => Gen.iso19111.alternatives.Alternatives.pick (α := α) self (Rs.rangeI (0 : Int) (Int.ofNat self.items.size)) point excluded instantiability way

def Gen.iso19111.alternatives.Alternatives.transform_logged {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) (coord : (Gen.engine.Coord α)) (way : Gen.proj.Direction) (log : (Array Gen.iso19111.alternatives.LogLine)) : (Except Gen.iso19111.alternatives.AlternativeError ((Gen.engine.Coord α) × (Array Gen.iso19111.alternatives.LogLine))) := do
  let mut log := log
  let t'3 := Gen.iso19111.alternatives.Alternatives.transform (α := α) self coord way log
  match t'3 with
  | .ok (t'1, t'2) =>
    log := t'2
  | .error _ => pure ()
  let t'4 ← Except.map (fun x => x.1) t'3
  return (t'4, log)

def Gen.iso19111.alternatives.apply {α : Type} [Num α] (operation : (Gen.engine.Operation α)) (coord : (Gen.engine.Coord α)) (way : Gen.proj.Direction) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  match way with | Gen.proj.Direction.Forward => Gen.engine.Operation.forward (α := α) operation coord | Gen.proj.Direction.Inverse => Gen.engine.Operation.inverse (α := α) operation coord

end ProjModel

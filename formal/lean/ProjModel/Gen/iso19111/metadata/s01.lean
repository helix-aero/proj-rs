-- Written by formal/extract from src/iso19111/metadata.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.metadata.DataEpoch (α : Type) where
  coordinate_epoch : (Gen.iso19111.model.Measure α)
deriving Inhabited

@[nospecialize] def Gen.iso19111.metadata.DataEpoch.beq {α : Type} [Num α] (a b : (Gen.iso19111.metadata.DataEpoch α)) : Bool :=
  (Gen.iso19111.model.Measure.beq (α := α) a.coordinate_epoch b.coordinate_epoch)

@[nospecialize] def Gen.iso19111.metadata.DataEpoch.coordinate_epoch' {α : Type} [Num α] (self : (Gen.iso19111.metadata.DataEpoch α)) : (Gen.iso19111.model.Measure α) :=
  self.coordinate_epoch

@[nospecialize] def Gen.iso19111.metadata.DataEpoch.new {α : Type} [Num α] (coordinate_epoch : (Gen.iso19111.model.Measure α)) : (Gen.iso19111.metadata.DataEpoch α) :=
  ({ coordinate_epoch := coordinate_epoch } : (Gen.iso19111.metadata.DataEpoch α))

structure Gen.iso19111.metadata.Extent (α : Type) where
  description : (Option String)
  geographic : (Array (Gen.iso19111.model.BoundingBox α))
  vertical : (Array (Gen.iso19111.model.VerticalExtent α))
  temporal : (Array Gen.iso19111.model.TemporalExtent)
deriving Inhabited

@[nospecialize] def Gen.iso19111.metadata.Extent.beq {α : Type} [Num α] (a b : (Gen.iso19111.metadata.Extent α)) : Bool :=
  (decide (a.description = b.description)) && (a.geographic.size == b.geographic.size && (a.geographic.zip b.geographic).all fun x => (Gen.iso19111.model.BoundingBox.beq (α := α) x.1 x.2)) && (a.vertical.size == b.vertical.size && (a.vertical.zip b.vertical).all fun x => (Gen.iso19111.model.VerticalExtent.eq (α := α) x.1 x.2)) && (decide (a.temporal = b.temporal))

@[nospecialize] def Gen.iso19111.metadata.Extent.contains {α : Type} [Num α] (self : (Gen.iso19111.metadata.Extent α)) (other : (Gen.iso19111.metadata.Extent α)) : Bool :=
  (let t'1 := (self.geographic, other.geographic); (let (part__2, part__3) := t'1; if ((part__2.size = 1)) ∧ ((part__3.size = 1)) then (let left := Rs.idx part__2 0; let right := Rs.idx part__3 0; Gen.iso19111.model.BoundingBox.contains (α := α) left right) else (match t'1 with | _ => true)))

@[nospecialize] def Gen.iso19111.metadata.Extent.create {α : Type} [Num α] (description : (Option String)) (geographic : (Array (Gen.iso19111.model.BoundingBox α))) (vertical : (Array (Gen.iso19111.model.VerticalExtent α))) (temporal : (Array Gen.iso19111.model.TemporalExtent)) : (Gen.iso19111.metadata.Extent α) :=
  ({ description := description, geographic := geographic, vertical := vertical, temporal := temporal } : (Gen.iso19111.metadata.Extent α))

@[nospecialize] def Gen.iso19111.metadata.Extent.description' {α : Type} [Num α] (self : (Gen.iso19111.metadata.Extent α)) : (Option String) :=
  self.description

@[nospecialize] def Gen.iso19111.metadata.Extent.from_bbox {α : Type} [Num α] (west : α) (south : α) (east : α) (north : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.metadata.Extent α)) := do
  let t'1 ← (Gen.iso19111.model.BoundingBox.create (α := α)) west south east north
  return (Gen.iso19111.metadata.Extent.create (α := α)) none #[t'1] #[] #[]

@[nospecialize] def Gen.iso19111.metadata.Extent.geographic_elements {α : Type} [Num α] (self : (Gen.iso19111.metadata.Extent α)) : (Array (Gen.iso19111.model.BoundingBox α)) :=
  self.geographic

@[nospecialize] def Gen.iso19111.metadata.Extent.intersection {α : Type} [Num α] (self : (Gen.iso19111.metadata.Extent α)) (other : (Gen.iso19111.metadata.Extent α)) : (Option (Gen.iso19111.metadata.Extent α)) := do
  let t'1 := (self.geographic, other.geographic)
  if ¬ (((t'1.1.size = 1)) ∧ ((t'1.2.size = 1))) then
    return (← none)
  let left := Rs.idx t'1.1 0
  let right := Rs.idx t'1.2 0
  if (Gen.iso19111.metadata.Extent.contains (α := α) self other) = true then
    return (← some other)
  if (Gen.iso19111.metadata.Extent.contains (α := α) other self) = true then
    return (← some self)
  let t'2 ← Gen.iso19111.model.BoundingBox.intersection (α := α) left right
  let common := t'2
  some ((Gen.iso19111.metadata.Extent.create (α := α)) none #[common] #[] #[])

@[nospecialize] def Gen.iso19111.metadata.Extent.intersects {α : Type} [Num α] (self : (Gen.iso19111.metadata.Extent α)) (other : (Gen.iso19111.metadata.Extent α)) : Bool :=
  (let t'1 := (self.geographic, other.geographic); (let (part__2, part__3) := t'1; if ((part__2.size = 1)) ∧ ((part__3.size = 1)) then (let left := Rs.idx part__2 0; let right := Rs.idx part__3 0; Gen.iso19111.model.BoundingBox.intersects (α := α) left right) else (match t'1 with | _ => true)))

@[nospecialize] def Gen.iso19111.metadata.Extent.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.metadata.Extent α)) (other : (Gen.iso19111.metadata.Extent α)) : Bool :=
  (((decide (self.description = other.description)) && (decide ((self.geographic.size == other.geographic.size && (self.geographic.zip other.geographic).all fun x => (Gen.iso19111.model.BoundingBox.beq (α := α) x.1 x.2)) = true))) && (decide ((self.vertical.size == other.vertical.size && (self.vertical.zip other.vertical).all fun x => (Gen.iso19111.model.VerticalExtent.eq (α := α) x.1 x.2)) = true))) && (decide (self.temporal = other.temporal))

end ProjModel

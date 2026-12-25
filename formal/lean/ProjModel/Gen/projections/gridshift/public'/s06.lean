-- Written by formal/extract from src/projections/gridshift/public.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.gridshift.public'.s00
import ProjModel.Gen.projections.gridshift.public'.s01
import ProjModel.Gen.projections.gridshift.s00
import ProjModel.Gen.projections.gridshift.s05

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.gridshift.public'.Opened (α : Type) where
  request : String
  name : String
  format : String
  grids : (Gen.projections.gridshift.GridSet α)
deriving Inhabited

structure Gen.projections.gridshift.public'.GenericShiftGridSet (α : Type) where
  opened : (Gen.projections.gridshift.public'.Opened α)
deriving Inhabited

structure Gen.projections.gridshift.public'.Grid (α : Type) where
  set : (Gen.projections.gridshift.public'.Opened α)
  node : (Option Int)
deriving Inhabited

@[nospecialize] def Gen.projections.gridshift.public'.Opened.grid_at {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Opened α)) (lon : α) (lat : α) (eps : Gen.projections.gridshift.Eps) : (Option (Gen.projections.gridshift.public'.Grid α)) := do
  let t'1 ← Gen.projections.gridshift.GridSet.locate (α := α) self.grids lon lat eps
  match t'1 with
  | Gen.projections.gridshift.Hit.Null =>
    some ({ set := self, node := none } : (Gen.projections.gridshift.public'.Grid α))
  | Gen.projections.gridshift.Hit.Grid id' =>
    some ({ set := self, node := some id' } : (Gen.projections.gridshift.public'.Grid α))

@[nospecialize] def Gen.projections.gridshift.public'.GenericShiftGridSet.grid_at {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.GenericShiftGridSet α)) (lon : α) (lat : α) : (Option (Gen.projections.gridshift.public'.Grid α)) :=
  Gen.projections.gridshift.public'.Opened.grid_at (α := α) self.opened lon lat Gen.projections.gridshift.Eps.Horizontal

@[nospecialize] def Gen.projections.gridshift.public'.GenericShiftGridSet.grid_id_at {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.GenericShiftGridSet α)) (lon : α) (lat : α) : (Option (Option Int)) :=
  Option.map (fun (grid : (Gen.projections.gridshift.public'.Grid α)) => grid.node) (Gen.projections.gridshift.public'.GenericShiftGridSet.grid_at (α := α) self lon lat)

@[nospecialize] def Gen.projections.gridshift.public'.GenericShiftGridSet.grid_by_id {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.GenericShiftGridSet α)) (id' : (Option Int)) : (Gen.projections.gridshift.public'.Grid α) :=
  ({ set := self.opened, node := id' } : (Gen.projections.gridshift.public'.Grid α))

@[nospecialize] def Gen.projections.gridshift.public'.Grid.node' {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) : (Option (Gen.projections.gridshift.Node α)) :=
  self.node.bind (fun (id' : Int) => Rs.getO self.set.grids.nodes id')

@[nospecialize] def Gen.projections.gridshift.public'.Grid.description {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) (sample : Int) : String :=
  (Option.map (fun (node : (Gen.projections.gridshift.Node α)) => Gen.projections.gridshift.Node.own_meta (α := α) node ((if (-(2 ^ 31)) ≤ sample ∧ sample ≤ (2 ^ 31 - 1) then Except.ok sample else Except.error ()).toOption.getD (-1 : Int)) "DESCRIPTION") (Gen.projections.gridshift.public'.Grid.node' (α := α) self)).getD ((fun (_ : Unit) => "") ())

@[nospecialize] def Gen.projections.gridshift.public'.Grid.samples_per_pixel {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) : Int :=
  (Option.map (fun (node : (Gen.projections.gridshift.Node α)) => node.spp) (Gen.projections.gridshift.public'.Grid.node' (α := α) self)).getD (0 : Int)

@[nospecialize] def Gen.projections.gridshift.public'.Grid.unit {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) (sample : Int) : String :=
  (Option.map (fun (node : (Gen.projections.gridshift.Node α)) => Gen.projections.gridshift.Node.own_meta (α := α) node ((if (-(2 ^ 31)) ≤ sample ∧ sample ≤ (2 ^ 31 - 1) then Except.ok sample else Except.error ()).toOption.getD (-1 : Int)) "UNITTYPE") (Gen.projections.gridshift.public'.Grid.node' (α := α) self)).getD ((fun (_ : Unit) => "") ())

@[nospecialize] def Gen.projections.gridshift.public'.Grid.height {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) : Int :=
  (Option.map (fun (node : (Gen.projections.gridshift.Node α)) => (if 0 ≤ node.height ∧ node.height ≤ (2 ^ 64 - 1) then Except.ok node.height else Except.error ()).toOption.getD (0 : Int)) (Gen.projections.gridshift.public'.Grid.node' (α := α) self)).getD (3 : Int)

@[nospecialize] def Gen.projections.gridshift.public'.Grid.extent {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) : (Gen.projections.gridshift.public'.ExtentAndRes α) :=
  (Option.map (fun (node : (Gen.projections.gridshift.Node α)) => Gen.projections.gridshift.public'.ExtentAndRes.from_Extent (α := α) node.extent) (Gen.projections.gridshift.public'.Grid.node' (α := α) self)).getD (Gen.projections.gridshift.public'.NULL_EXTENT (α := α) : (Gen.projections.gridshift.public'.ExtentAndRes α))

@[nospecialize] def Gen.projections.gridshift.public'.Grid.width {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) : Int :=
  (Option.map (fun (node : (Gen.projections.gridshift.Node α)) => (if 0 ≤ node.width ∧ node.width ≤ (2 ^ 64 - 1) then Except.ok node.width else Except.error ()).toOption.getD (0 : Int)) (Gen.projections.gridshift.public'.Grid.node' (α := α) self)).getD (3 : Int)

@[nospecialize] def Gen.projections.gridshift.public'.GenericShiftGridSet.grid_count {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.GenericShiftGridSet α)) : Int :=
  Int.ofNat self.opened.grids.nodes.size

@[nospecialize] def Gen.projections.gridshift.public'.Grid.is_null_grid {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) : Bool :=
  self.node.isNone

@[nospecialize] def Gen.projections.gridshift.public'.Opened.grids' {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Opened α)) : (Array (Gen.projections.gridshift.public'.Grid α)) := Id.run do
  if self.grids.null = true then
    return #[({ set := self, node := none } : (Gen.projections.gridshift.public'.Grid α))]
  return self.grids.roots.map (fun (id' : Int) => ({ set := self, node := some id' } : (Gen.projections.gridshift.public'.Grid α)))

@[nospecialize] def Gen.projections.gridshift.public'.GenericShiftGridSet.grids {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.GenericShiftGridSet α)) : (Array (Gen.projections.gridshift.public'.Grid α)) :=
  Gen.projections.gridshift.public'.Opened.grids' (α := α) self.opened

structure Gen.projections.gridshift.public'.HorizontalShiftGridSet (α : Type) where
  opened : (Gen.projections.gridshift.public'.Opened α)
deriving Inhabited

@[nospecialize] def Gen.projections.gridshift.public'.HorizontalShiftGridSet.format {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.HorizontalShiftGridSet α)) : String :=
  self.opened.format

@[nospecialize] def Gen.projections.gridshift.public'.HorizontalShiftGridSet.grids {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.HorizontalShiftGridSet α)) : (Array (Gen.projections.gridshift.public'.Grid α)) :=
  Gen.projections.gridshift.public'.Opened.grids' (α := α) self.opened

structure Gen.projections.gridshift.public'.VerticalShiftGridSet (α : Type) where
  opened : (Gen.projections.gridshift.public'.Opened α)
deriving Inhabited

@[nospecialize] def Gen.projections.gridshift.public'.VerticalShiftGridSet.format {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.VerticalShiftGridSet α)) : String :=
  self.opened.format

@[nospecialize] def Gen.projections.gridshift.public'.VerticalShiftGridSet.grids {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.VerticalShiftGridSet α)) : (Array (Gen.projections.gridshift.public'.Grid α)) :=
  Gen.projections.gridshift.public'.Opened.grids' (α := α) self.opened

@[nospecialize] def Gen.projections.gridshift.public'.GenericShiftGridSet.format {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.GenericShiftGridSet α)) : String :=
  self.opened.format

@[nospecialize] def Gen.projections.gridshift.public'.GenericShiftGridSet.name {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.GenericShiftGridSet α)) : String :=
  self.opened.name

@[noinline, nospecialize] def Gen.projections.gridshift.public'.Grid.fmt.hit {α : Type} [Num α] (a0 : (Gen.projections.gridshift.public'.Grid α)) (a1 : String) : (Except Unit String) :=
  dbgTrace "opaque projections::gridshift::public::Grid::fmt" fun _ => default
@[implemented_by Gen.projections.gridshift.public'.Grid.fmt.hit] opaque Gen.projections.gridshift.public'.Grid.fmt {α : Type} [Num α] (a0 : (Gen.projections.gridshift.public'.Grid α)) (a1 : String) : (Except Unit String)

@[nospecialize] def Gen.projections.gridshift.public'.Grid.has_changed {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) : Bool :=
  false

@[nospecialize] def Gen.projections.gridshift.public'.Grid.is_nodata {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) (value : α) (multiplier : α) : Bool := Id.run do
  let some node := Gen.projections.gridshift.public'.Grid.node' (α := α) self
    | return false
  if self.set.format = "gtx" then
    let scaled := value * multiplier
    return ((decide (scaled > (1000.0 : α))) || (decide (scaled < (-1000.0 : α)))) || (decide ((decide (Num.eq value (-88.88880157470703125 : α))) = true))
  return Gen.projections.gridshift.Node.nodata_value (α := α) node value

@[nospecialize] def Gen.projections.gridshift.public'.Grid.metadata_item_for_sample {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) (key : String) (sample : Int) : (Option String) := do
  let t'1 ← Gen.projections.gridshift.public'.Grid.node' (α := α) self
  let node := t'1
  Option.map (fun (x__ : String) => x__) (Rs.mapGet node.meta' (sample, key))

@[nospecialize] def Gen.projections.gridshift.public'.Grid.metadata_item {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) (key : String) : (Option String) :=
  Gen.projections.gridshift.public'.Grid.metadata_item_for_sample (α := α) self key (-1 : Int)

@[nospecialize] def Gen.projections.gridshift.public'.Grid.sub_grids {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) : (Array (Gen.projections.gridshift.public'.Grid α)) := Id.run do
  let some node := Gen.projections.gridshift.public'.Grid.node' (α := α) self
    | return #[]
  return node.children.map (fun (id' : Int) => ({ set := self.set, node := some id' } : (Gen.projections.gridshift.public'.Grid α)))

@[nospecialize] def Gen.projections.gridshift.public'.HorizontalShiftGridSet.grid_at {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.HorizontalShiftGridSet α)) (lon : α) (lat : α) : (Option (Gen.projections.gridshift.public'.Grid α)) :=
  Gen.projections.gridshift.public'.Opened.grid_at (α := α) self.opened lon lat Gen.projections.gridshift.Eps.Horizontal

@[nospecialize] def Gen.projections.gridshift.public'.HorizontalShiftGridSet.name {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.HorizontalShiftGridSet α)) : String :=
  self.opened.name

@[noinline, nospecialize] def Gen.projections.gridshift.public'.Opened.fmt.hit {α : Type} [Num α] (a0 : (Gen.projections.gridshift.public'.Opened α)) (a1 : String) : (Except Unit String) :=
  dbgTrace "opaque projections::gridshift::public::Opened::fmt" fun _ => default
@[implemented_by Gen.projections.gridshift.public'.Opened.fmt.hit] opaque Gen.projections.gridshift.public'.Opened.fmt {α : Type} [Num α] (a0 : (Gen.projections.gridshift.public'.Opened α)) (a1 : String) : (Except Unit String)

@[nospecialize] def Gen.projections.gridshift.public'.VerticalShiftGridSet.grid_at {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.VerticalShiftGridSet α)) (lon : α) (lat : α) : (Option (Gen.projections.gridshift.public'.Grid α)) :=
  Gen.projections.gridshift.public'.Opened.grid_at (α := α) self.opened lon lat Gen.projections.gridshift.Eps.Strict

@[nospecialize] def Gen.projections.gridshift.public'.VerticalShiftGridSet.name {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.VerticalShiftGridSet α)) : String :=
  self.opened.name

end ProjModel

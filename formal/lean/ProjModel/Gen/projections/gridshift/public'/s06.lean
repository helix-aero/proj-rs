-- Written by formal/extract from src/projections/gridshift/public.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.gridshift.public'.s00
import ProjModel.Gen.projections.gridshift.public'.s01
import ProjModel.Gen.projections.gridshift.s00
import ProjModel.Gen.projections.gridshift.s05
import ProjModel.Gen.projections.gridshift.tiles.s01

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

def Gen.projections.gridshift.public'.Opened.grid_at {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Opened α)) (lon : α) (lat : α) (eps : Gen.projections.gridshift.Eps) : (Option (Gen.projections.gridshift.public'.Grid α)) := do
  let t'1 ← Gen.projections.gridshift.GridSet.locate (α := α) self.grids lon lat eps
  match t'1 with
  | Gen.projections.gridshift.Hit.Null =>
    some ({ set := self, node := none } : (Gen.projections.gridshift.public'.Grid α))
  | Gen.projections.gridshift.Hit.Grid id' =>
    some ({ set := self, node := some id' } : (Gen.projections.gridshift.public'.Grid α))

def Gen.projections.gridshift.public'.GenericShiftGridSet.grid_at {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.GenericShiftGridSet α)) (lon : α) (lat : α) : (Option (Gen.projections.gridshift.public'.Grid α)) :=
  Gen.projections.gridshift.public'.Opened.grid_at (α := α) self.opened lon lat Gen.projections.gridshift.Eps.Horizontal

def Gen.projections.gridshift.public'.GenericShiftGridSet.grid_id_at {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.GenericShiftGridSet α)) (lon : α) (lat : α) : (Option (Option Int)) :=
  Option.map (fun (grid : (Gen.projections.gridshift.public'.Grid α)) => grid.node) (Gen.projections.gridshift.public'.GenericShiftGridSet.grid_at (α := α) self lon lat)

def Gen.projections.gridshift.public'.GenericShiftGridSet.grid_by_id {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.GenericShiftGridSet α)) (id' : (Option Int)) : (Gen.projections.gridshift.public'.Grid α) :=
  ({ set := self.opened, node := id' } : (Gen.projections.gridshift.public'.Grid α))

def Gen.projections.gridshift.public'.Grid.node' {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) : (Option (Gen.projections.gridshift.Node α)) :=
  self.node.bind (fun (id' : Int) => Rs.getO self.set.grids.nodes id')

def Gen.projections.gridshift.public'.Grid.value_at {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) (x : Int) (y : Int) (sample : Int) : (Option α) := do
  let some node := Gen.projections.gridshift.public'.Grid.node' (α := α) self
    | return (← some (0.0 : α))
  let t'2 ← (if (-(2 ^ 31)) ≤ x ∧ x ≤ (2 ^ 31 - 1) then Except.ok x else Except.error ()).toOption
  let x'3 := t'2
  let t'4 ← (if (-(2 ^ 31)) ≤ y ∧ y ≤ (2 ^ 31 - 1) then Except.ok y else Except.error ()).toOption
  let y'5 := t'4
  ((Gen.projections.gridshift.tiles.read_samples (α := α)) (fun (_ : Unit) => Gen.projections.gridshift.Node.value (α := α) node sample x'3 y'5) : (Option α))

opaque Gen.projections.gridshift.public'.Grid.description {α : Type} [Num α] (a0 : (Gen.projections.gridshift.public'.Grid α)) (a1 : Int) : String

def Gen.projections.gridshift.public'.Grid.samples_per_pixel {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) : Int :=
  (Option.map (fun (node : (Gen.projections.gridshift.Node α)) => node.spp) (Gen.projections.gridshift.public'.Grid.node' (α := α) self)).getD (0 : Int)

opaque Gen.projections.gridshift.public'.Grid.unit {α : Type} [Num α] (a0 : (Gen.projections.gridshift.public'.Grid α)) (a1 : Int) : String

def Gen.projections.gridshift.public'.Grid.height {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) : Int :=
  (Option.map (fun (node : (Gen.projections.gridshift.Node α)) => (if 0 ≤ node.height ∧ node.height ≤ (2 ^ 64 - 1) then Except.ok node.height else Except.error ()).toOption.getD (0 : Int)) (Gen.projections.gridshift.public'.Grid.node' (α := α) self)).getD (3 : Int)

def Gen.projections.gridshift.public'.Grid.extent {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) : (Gen.projections.gridshift.public'.ExtentAndRes α) :=
  (Option.map (fun (node : (Gen.projections.gridshift.Node α)) => Gen.projections.gridshift.public'.ExtentAndRes.from_Extent (α := α) node.extent) (Gen.projections.gridshift.public'.Grid.node' (α := α) self)).getD (Gen.projections.gridshift.public'.NULL_EXTENT (α := α) : (Gen.projections.gridshift.public'.ExtentAndRes α))

def Gen.projections.gridshift.public'.Grid.width {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) : Int :=
  (Option.map (fun (node : (Gen.projections.gridshift.Node α)) => (if 0 ≤ node.width ∧ node.width ≤ (2 ^ 64 - 1) then Except.ok node.width else Except.error ()).toOption.getD (0 : Int)) (Gen.projections.gridshift.public'.Grid.node' (α := α) self)).getD (3 : Int)

def Gen.projections.gridshift.public'.GenericShiftGridSet.grid_count {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.GenericShiftGridSet α)) : Int :=
  Int.ofNat self.opened.grids.nodes.size

def Gen.projections.gridshift.public'.Grid.is_null_grid {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) : Bool :=
  self.node.isNone

def Gen.projections.gridshift.public'.Opened.grids' {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Opened α)) : (Array (Gen.projections.gridshift.public'.Grid α)) := Id.run do
  if self.grids.null = true then
    return #[({ set := self, node := none } : (Gen.projections.gridshift.public'.Grid α))]
  return self.grids.roots.map (fun (id' : Int) => ({ set := self, node := some id' } : (Gen.projections.gridshift.public'.Grid α)))

def Gen.projections.gridshift.public'.GenericShiftGridSet.grids {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.GenericShiftGridSet α)) : (Array (Gen.projections.gridshift.public'.Grid α)) :=
  Gen.projections.gridshift.public'.Opened.grids' (α := α) self.opened

structure Gen.projections.gridshift.public'.HorizontalShiftGridSet (α : Type) where
  opened : (Gen.projections.gridshift.public'.Opened α)
deriving Inhabited

def Gen.projections.gridshift.public'.HorizontalShiftGridSet.format {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.HorizontalShiftGridSet α)) : String :=
  self.opened.format

def Gen.projections.gridshift.public'.HorizontalShiftGridSet.grids {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.HorizontalShiftGridSet α)) : (Array (Gen.projections.gridshift.public'.Grid α)) :=
  Gen.projections.gridshift.public'.Opened.grids' (α := α) self.opened

structure Gen.projections.gridshift.public'.VerticalShiftGridSet (α : Type) where
  opened : (Gen.projections.gridshift.public'.Opened α)
deriving Inhabited

def Gen.projections.gridshift.public'.VerticalShiftGridSet.format {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.VerticalShiftGridSet α)) : String :=
  self.opened.format

def Gen.projections.gridshift.public'.VerticalShiftGridSet.grids {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.VerticalShiftGridSet α)) : (Array (Gen.projections.gridshift.public'.Grid α)) :=
  Gen.projections.gridshift.public'.Opened.grids' (α := α) self.opened

def Gen.projections.gridshift.public'.GenericShiftGridSet.format {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.GenericShiftGridSet α)) : String :=
  self.opened.format

def Gen.projections.gridshift.public'.GenericShiftGridSet.name {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.GenericShiftGridSet α)) : String :=
  self.opened.name

opaque Gen.projections.gridshift.public'.Grid.fmt {α : Type} [Num α] (a0 : (Gen.projections.gridshift.public'.Grid α)) (a1 : String) : (Except Unit String)

def Gen.projections.gridshift.public'.Grid.has_changed {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) : Bool :=
  false

def Gen.projections.gridshift.public'.Grid.horizontal_value_at {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) (x : Int) (y : Int) (convention : Gen.projections.gridshift.public'.NtConvention) : (Option (α × α)) := do
  let some node := Gen.projections.gridshift.public'.Grid.node' (α := α) self
    | return (← some ((0.0 : α), (0.0 : α)))
  let t'2 ← (if (-(2 ^ 31)) ≤ x ∧ x ≤ (2 ^ 31 - 1) then Except.ok x else Except.error ()).toOption
  let x'3 := t'2
  let t'4 ← (if (-(2 ^ 31)) ≤ y ∧ y ≤ (2 ^ 31 - 1) then Except.ok y else Except.error ()).toOption
  let y'5 := t'4
  let t'6 ← ((Gen.projections.gridshift.tiles.read_samples (α := α)) (fun (_ : Unit) => (Gen.projections.gridshift.h_corner (α := α)) node x'3 y'5) : (Option (α × α)))
  let (lon, lat) := t'6
  let lon'7 := (Gen.projections.gridshift.f32_from_f64 (α := α)) lon
  let negate := (decide (convention = Gen.projections.gridshift.public'.NtConvention.Compensated)) && (match self.set.format with | "ntv1" | "ntv2" | "ctable2" => true | _ => false)
  some (if negate = true then (-lon'7) else lon'7, (Gen.projections.gridshift.f32_from_f64 (α := α)) lat)

def Gen.projections.gridshift.public'.Grid.horizontal_shift {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) (x : Int) (y : Int) : (Option (α × α)) :=
  Gen.projections.gridshift.public'.Grid.horizontal_value_at (α := α) self x y Gen.projections.gridshift.public'.NtConvention.Plain

def Gen.projections.gridshift.public'.Grid.is_nodata {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) (value : α) (multiplier : α) : Bool := Id.run do
  let some node := Gen.projections.gridshift.public'.Grid.node' (α := α) self
    | return false
  if self.set.format = "gtx" then
    let scaled := value * multiplier
    return ((decide (scaled > (1000.0 : α))) || (decide (scaled < (-1000.0 : α)))) || (decide ((decide (Num.eq value (-88.88880157470703125 : α))) = true))
  return Gen.projections.gridshift.Node.nodata_value (α := α) node value

def Gen.projections.gridshift.public'.Grid.metadata_item_for_sample {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) (key : String) (sample : Int) : (Option String) := do
  let t'1 ← Gen.projections.gridshift.public'.Grid.node' (α := α) self
  let node := t'1
  Option.map (fun (x__ : String) => x__) (Rs.mapGet node.meta' (sample, key))

def Gen.projections.gridshift.public'.Grid.metadata_item {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) (key : String) : (Option String) :=
  Gen.projections.gridshift.public'.Grid.metadata_item_for_sample (α := α) self key (-1 : Int)

def Gen.projections.gridshift.public'.Grid.sub_grids {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) : (Array (Gen.projections.gridshift.public'.Grid α)) := Id.run do
  let some node := Gen.projections.gridshift.public'.Grid.node' (α := α) self
    | return #[]
  return node.children.map (fun (id' : Int) => ({ set := self.set, node := some id' } : (Gen.projections.gridshift.public'.Grid α)))

def Gen.projections.gridshift.public'.Grid.values_at {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) (x_start : Int) (y_start : Int) (x_count : Int) (y_count : Int) (samples : (Array Int)) (out : (Array α)) : ((Option Gen.projections.gridshift.public'.Nodata) × (Array α)) := Id.run do
  let mut out := out
  let some t'1 := Rs.checkedI 0 (2 ^ 64 - 1) (x_count * y_count)
    | return (none, out)
  let some t'2 := Rs.checkedI 0 (2 ^ 64 - 1) (x_count * y_count)
    | return (none, out)
  let some t'3 := Rs.checkedI 0 (2 ^ 64 - 1) (t'2 * (Int.ofNat samples.size))
    | return (none, out)
  let needed := t'3
  if (Int.ofNat out.size) < needed then
    return (none, out)
  let some node := Gen.projections.gridshift.public'.Grid.node' (α := α) self
    | out := Rs.blit out 0 (Array.replicate (Rs.slice out (0 : Int) needed).size (0.0 : α))
      return (some Gen.projections.gridshift.public'.Nodata.Absent, out)
  let mut nodata := Gen.projections.gridshift.public'.Nodata.Absent
  let mut index := (0 : Int)
  for dy in Rs.rangeI (0 : Int) y_count do
    for dx in Rs.rangeI (0 : Int) x_count do
      for sample in samples do
        let some t'5 := Gen.projections.gridshift.public'.Grid.value_at (α := α) self (x_start + dx) (y_start + dy) sample
          | return (none, out)
        let value := t'5
        if (Gen.projections.gridshift.Node.nodata_value (α := α) node value) = true then
          nodata := Gen.projections.gridshift.public'.Nodata.Found
        out := Rs.setIdx out index value
        index := index + (1 : Int)
  return (some nodata, out)

def Gen.projections.gridshift.public'.HorizontalShiftGridSet.grid_at {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.HorizontalShiftGridSet α)) (lon : α) (lat : α) : (Option (Gen.projections.gridshift.public'.Grid α)) :=
  Gen.projections.gridshift.public'.Opened.grid_at (α := α) self.opened lon lat Gen.projections.gridshift.Eps.Horizontal

def Gen.projections.gridshift.public'.HorizontalShiftGridSet.name {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.HorizontalShiftGridSet α)) : String :=
  self.opened.name

opaque Gen.projections.gridshift.public'.Opened.fmt {α : Type} [Num α] (a0 : (Gen.projections.gridshift.public'.Opened α)) (a1 : String) : (Except Unit String)

def Gen.projections.gridshift.public'.VerticalShiftGridSet.grid_at {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.VerticalShiftGridSet α)) (lon : α) (lat : α) : (Option (Gen.projections.gridshift.public'.Grid α)) :=
  Gen.projections.gridshift.public'.Opened.grid_at (α := α) self.opened lon lat Gen.projections.gridshift.Eps.Strict

def Gen.projections.gridshift.public'.VerticalShiftGridSet.name {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.VerticalShiftGridSet α)) : String :=
  self.opened.name

end ProjModel

-- Written by formal/extract from src/projections/gridshift/public.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.gridshift.public'.s00
import ProjModel.Gen.projections.gridshift.public'.s06
import ProjModel.Gen.projections.gridshift.s00
import ProjModel.Gen.projections.gridshift.s05
import ProjModel.Gen.projections.gridshift.s06
import ProjModel.Gen.projections.gridshift.tiles.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.public'.Grid.value_at {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) (x : Int) (y : Int) (sample : Int) : (Option α) := do
  let some node := Gen.projections.gridshift.public'.Grid.node' (α := α) self
    | return (← some (0.0 : α))
  let t'2 ← (if (-(2 ^ 31)) ≤ x ∧ x ≤ (2 ^ 31 - 1) then Except.ok x else Except.error ()).toOption
  let x'3 := t'2
  let t'4 ← (if (-(2 ^ 31)) ≤ y ∧ y ≤ (2 ^ 31 - 1) then Except.ok y else Except.error ()).toOption
  let y'5 := t'4
  ((Gen.projections.gridshift.tiles.read_samples (α := α)) (fun (_ : Unit) => Gen.projections.gridshift.Node.value (α := α) node sample x'3 y'5) : (Option α))

@[nospecialize] def Gen.projections.gridshift.public'.Grid.horizontal_value_at {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) (x : Int) (y : Int) (convention : Gen.projections.gridshift.public'.NtConvention) : (Option (α × α)) := do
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

@[nospecialize] def Gen.projections.gridshift.public'.Grid.horizontal_shift {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) (x : Int) (y : Int) : (Option (α × α)) :=
  Gen.projections.gridshift.public'.Grid.horizontal_value_at (α := α) self x y Gen.projections.gridshift.public'.NtConvention.Plain

@[nospecialize] def Gen.projections.gridshift.public'.Grid.values_at {α : Type} [Num α] (self : (Gen.projections.gridshift.public'.Grid α)) (x_start : Int) (y_start : Int) (x_count : Int) (y_count : Int) (samples : (Array Int)) (out : (Array α)) : ((Option Gen.projections.gridshift.public'.Nodata) × (Array α)) := Id.run do
  let mut out := out
  let some t'1 := Rs.checkedI 0 (2 ^ 64 - 1) (x_count * y_count)
    | return (none, out)
  let some t'2 := Rs.checkedI 0 (2 ^ 64 - 1) (t'1 * (Int.ofNat samples.size))
    | return (none, out)
  let needed := t'2
  if (Int.ofNat out.size) < needed then
    return (none, out)
  let some node := Gen.projections.gridshift.public'.Grid.node' (α := α) self
    | out := Rs.blit out 0 (Array.replicate (Rs.slice out (0 : Int) needed).size (0.0 : α))
      return (some Gen.projections.gridshift.public'.Nodata.Absent, out)
  let mut nodata := Gen.projections.gridshift.public'.Nodata.Absent
  if needed = (0 : Int) then
    return (some nodata, out)
  let mut index := (0 : Int)
  for dy in Rs.rangeI (0 : Int) y_count do
    for dx in Rs.rangeI (0 : Int) x_count do
      for sample in samples do
        let some t'4 := Gen.projections.gridshift.public'.Grid.value_at (α := α) self (x_start + dx) (y_start + dy) sample
          | return (none, out)
        let value := t'4
        if (Gen.projections.gridshift.Node.nodata_value (α := α) node value) = true then
          nodata := Gen.projections.gridshift.public'.Nodata.Found
        out := Rs.setIdx out index value
        index := index + (1 : Int)
  return (some nodata, out)

end ProjModel

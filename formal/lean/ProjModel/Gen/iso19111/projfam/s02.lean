-- Written by formal/extract from src/iso19111/projfam.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.parammap.s01
import ProjModel.Gen.iso19111.projfam.s00
import ProjModel.Gen.iso19111.projfam.s01
import ProjModel.Gen.iso19111.projstring.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.projfam.east_north {α : Type} [Num α] (pole : (Option Gen.iso19111.projfam.Pole)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : ((Gen.iso19111.model.Axis α) × (Gen.iso19111.model.Axis α)) := Id.run do
  let polar := match pole with | some Gen.iso19111.projfam.Pole.North => (Gen.iso19111.model.CartesianCS.create_north_pole_easting_south_northing_south (α := α)) unit | some Gen.iso19111.projfam.Pole.South => (Gen.iso19111.model.CartesianCS.create_south_pole_easting_north_northing_north (α := α)) unit | none => (Gen.iso19111.model.CartesianCS.create_easting_northing (α := α)) unit
  let mut axes := polar.axes
  let t'1 := Rs.getO axes 0
  axes := Rs.slice axes 1 (Int.ofNat axes.size)
  let east : (Gen.iso19111.model.Axis α) := t'1.getD default
  let t'2 := Rs.getO axes 0
  axes := Rs.slice axes 1 (Int.ofNat axes.size)
  let north : (Gen.iso19111.model.Axis α) := t'2.getD default
  return (east, north)

@[nospecialize] def Gen.iso19111.projfam.axis_cartesian_cs {α : Type} [Num α] (proj : String) (tokens : (Array (String × String))) (unit : (Gen.iso19111.model.UnitOfMeasure α)) (pole : (Option Gen.iso19111.projfam.Pole)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.CartesianCS α))) := do
  let axis := (Gen.iso19111.projstring.token (α := α)) tokens "axis"
  let czech := (match proj with | "krovak" | "mod_krovak" => true | _ => false) && (tokens.any (fun ((key, _) : (String × String)) => decide (key = "czech")))
  let mut t'1 : (Array Char) := default
  if (czech = true) ∧ (axis.isEmpty = true) then
    t'1 := #['w', 's']
  else
    if ((Rs.slen axis) = (3 : Int)) ∧ (axis ≠ "enu") then
      t'1 := Rs.slice (Rs.chars axis) 0 (2 : Int)
    else
      return none
  let letters := t'1
  let (east, north) := (Gen.iso19111.projfam.east_north (α := α)) pole unit
  let named := fun (letter : Char) => match letter with | 'e' => .ok east | 'n' => .ok north | 'w' => .ok ((Gen.iso19111.model.Axis.new (α := α)) "Westing" "" "west" unit) | 's' => .ok ((Gen.iso19111.model.Axis.new (α := α)) "Southing" "" "south" unit) | other => .error (Gen.iso19111.model.FactoryError.Invalid ("Unhandled axis letter " ++ (String.singleton other)))
  let t'2 ← Rs.sequence (letters.map named)
  let axes := t'2
  Except.map some ((Gen.iso19111.model.CartesianCS.create (α := α)) axes)

@[nospecialize] def Gen.iso19111.projfam.projected_cs {α : Type} [Num α] (proj : String) (tokens : (Array (String × String))) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CartesianCS α)) := do
  let pole := (Gen.iso19111.projfam.polar_axes (α := α)) proj tokens
  let t'1 ← (Gen.iso19111.projfam.axis_cartesian_cs (α := α)) proj tokens unit pole
  match t'1 with
  | some cs =>
    return cs
  | _ =>
    pure ()
  return match pole with | some Gen.iso19111.projfam.Pole.North => (Gen.iso19111.model.CartesianCS.create_north_pole_easting_south_northing_south (α := α)) unit | some Gen.iso19111.projfam.Pole.South => (Gen.iso19111.model.CartesianCS.create_south_pole_easting_north_northing_north (α := α)) unit | none => (Gen.iso19111.model.CartesianCS.create_easting_northing (α := α)) unit

@[nospecialize] def Gen.iso19111.projfam.default_value {α : Type} [Num α] (proj : String) (param : Gen.iso19111.parammap.ParamMap) : (Option α) :=
  if ((decide (proj = "peirce_q")) && (decide (param.proj_name = (some "lat_0")))) then some (90.0 : α) else none

end ProjModel

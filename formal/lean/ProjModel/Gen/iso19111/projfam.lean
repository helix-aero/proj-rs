-- Written by formal/extract from src/iso19111/projfam.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.projfam.Pole where
  | North
  | South
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.projfam.Pole.toIdx : Gen.iso19111.projfam.Pole → Int
  | .North => 0
  | .South => 1

def Gen.iso19111.projfam.east_north {α : Type} [Num α] (pole : (Option Gen.iso19111.projfam.Pole)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : ((Gen.iso19111.model.Axis α) × (Gen.iso19111.model.Axis α)) := Id.run do
  let polar := match pole with | .some Gen.iso19111.projfam.Pole.North => (Gen.iso19111.model.CartesianCS.create_north_pole_easting_south_northing_south (α := α)) unit | .some Gen.iso19111.projfam.Pole.South => (Gen.iso19111.model.CartesianCS.create_south_pole_easting_north_northing_north (α := α)) unit | .none => (Gen.iso19111.model.CartesianCS.create_easting_northing (α := α)) unit
  let mut axes := polar.axes
  let t'1 := Rs.getO axes 0
  axes := Rs.slice axes 1 (Int.ofNat axes.size)
  let east : (Gen.iso19111.model.Axis α) := t'1.getD default
  let t'2 := Rs.getO axes 0
  axes := Rs.slice axes 1 (Int.ofNat axes.size)
  let north : (Gen.iso19111.model.Axis α) := t'2.getD default
  return (east, north)

def Gen.iso19111.projfam.axis_cartesian_cs {α : Type} [Num α] (proj : String) (tokens : (Array (String × String))) (unit : (Gen.iso19111.model.UnitOfMeasure α)) (pole : (Option Gen.iso19111.projfam.Pole)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.CartesianCS α))) := do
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

def Gen.iso19111.projfam.check_peirce_q_export {α : Type} [Num α] (latitude : α) (scale : α) : (Except Gen.iso19111.model.FactoryError Unit) := do
  if (Num.abs ((Num.abs latitude) - (Rs.fracPi2 : α))) > (1.0e-10 : α) then
    throw (Gen.iso19111.model.FactoryError.Format "peirce_q needs a latitude of projection centre of +-90")
  if (Num.abs (scale - (1.0 : α))) > (1.0e-10 : α) then
    throw (Gen.iso19111.model.FactoryError.Format "peirce_q needs a scale factor of 1")
  return ()

def Gen.iso19111.projfam.default_value {α : Type} [Num α] (proj : String) (param : Gen.iso19111.parammap.ParamMap) : (Option α) :=
  if ((decide (proj = "peirce_q")) && (decide (param.proj_name = (some "lat_0")))) then some (90.0 : α) else none

def Gen.iso19111.projfam.polar_axes {α : Type} [Num α] (proj : String) (tokens : (Array (String × String))) : (Option Gen.iso19111.projfam.Pole) := do
  if ¬ ((match proj with | "stere" | "laea" => true | _ => false) = true) then
    return (← none)
  let t'1 ← (Rs.parseF ((Gen.iso19111.projstring.token (α := α)) tokens "lat_0") : Except Unit α).toOption
  let lat_0 := t'1
  if (Num.abs ((Num.abs lat_0) - (90.0 : α))) ≥ (1.0e-10 : α) then
    return (← none)
  some (if lat_0 > (0.0 : α) then Gen.iso19111.projfam.Pole.North else Gen.iso19111.projfam.Pole.South)

def Gen.iso19111.projfam.projected_cs {α : Type} [Num α] (proj : String) (tokens : (Array (String × String))) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CartesianCS α)) := do
  let pole := (Gen.iso19111.projfam.polar_axes (α := α)) proj tokens
  let t'1 ← (Gen.iso19111.projfam.axis_cartesian_cs (α := α)) proj tokens unit pole
  match t'1 with
  | .some cs =>
    return cs
  | _ =>
    pure ()
  return match pole with | .some Gen.iso19111.projfam.Pole.North => (Gen.iso19111.model.CartesianCS.create_north_pole_easting_south_northing_south (α := α)) unit | .some Gen.iso19111.projfam.Pole.South => (Gen.iso19111.model.CartesianCS.create_south_pole_easting_north_northing_north (α := α)) unit | .none => (Gen.iso19111.model.CartesianCS.create_easting_northing (α := α)) unit

def Gen.iso19111.projfam.spherical_method_code {α : Type} [Num α] (proj : String) (inverse_flattening : α) : (Option Int) :=
  (let sphere := decide (Num.eq inverse_flattening (0.0 : α)); match (proj, sphere) with | ("laea", true) => some (1027 : Int) | ("eqc", true) => some (1029 : Int) | _ => none)

end ProjModel

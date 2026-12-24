-- Written by formal/extract from src/projections/conversions.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.angle
import ProjModel.Gen.engine
import ProjModel.Gen.engine.plan

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.conversions

inductive Horizontal where
  | Whatever
  | Radians
  | Degrees
deriving Inhabited, Repr, DecidableEq
def Horizontal.toIdx : Horizontal → Int
  | .Whatever => 0
  | .Radians => 1
  | .Degrees => 2

structure NamedUnit (α : Type) where
  id' : String
  factor : α
  linear : Bool
  horizontal : Gen.projections.conversions.Horizontal
deriving Inhabited

def DEG_TO_RAD {α : Type} [Num α] : α :=
  (0.017453292519943296 : α)

def GRAD_TO_RAD {α : Type} [Num α] : α :=
  (0.015707963267948967 : α)

def named_units {α : Type} [Num α] : (Array (Gen.projections.conversions.NamedUnit α)) :=
  (let UNITS : (Array (Gen.projections.conversions.NamedUnit α)) := #[({ id' := "km", factor := (1000.0 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "m", factor := (1.0 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "dm", factor := (0.1 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "cm", factor := (0.01 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "mm", factor := (0.001 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "kmi", factor := (1852.0 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)),
    ({ id' := "in", factor := (0.0254 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "ft", factor := (0.3048 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "yd", factor := (0.9144 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "mi", factor := (1609.344 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "fath", factor := (1.8288 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "ch", factor := (20.1168 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)),
    ({ id' := "link", factor := (0.201168 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "us-in", factor := (100.0 : α) / (3937.0 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "us-ft", factor := (1200.0 : α) / (3937.0 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "us-yd", factor := (3600.0 : α) / (3937.0 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "us-ch", factor := (79200.0 : α) / (3937.0 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "us-mi", factor := (6336000.0 : α) / (3937.0 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)),
    ({ id' := "ind-yd", factor := (0.91439523 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "ind-ft", factor := (0.30479841 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "ind-ch", factor := (20.11669506 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "rad", factor := (1.0 : α), linear := false, horizontal := Gen.projections.conversions.Horizontal.Radians } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "deg", factor := (Gen.projections.conversions.DEG_TO_RAD (α := α) : α), linear := false, horizontal := Gen.projections.conversions.Horizontal.Degrees } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "grad", factor := (Gen.projections.conversions.GRAD_TO_RAD (α := α) : α), linear := false, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α))]; UNITS)

def angular_proj_unit {α : Type} [Num α] (to_si : α) : (Option String) :=
  (Gen.projections.conversions.named_units (α := α)).findSome? (fun (unit : (Gen.projections.conversions.NamedUnit α)) => if ((!unit.linear) && (decide ((Num.abs (unit.factor - to_si)) < ((1.0e-10 : α) * (Num.abs to_si))))) then some unit.id' else none)

def linear_proj_unit {α : Type} [Num α] (to_si : α) : (Option String) :=
  (Gen.projections.conversions.named_units (α := α)).findSome? (fun (unit : (Gen.projections.conversions.NamedUnit α)) => if (unit.linear && (decide ((Num.abs (unit.factor - to_si)) < ((1.0e-10 : α) * (Num.abs to_si))))) then some unit.id' else none)

def extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "unitconvert" => some #["xy_in", "xy_out", "z_in", "z_out", "t_in", "t_out"] | "noop" => some #[] | "push" | "pop" | "set" => some #["v_1", "v_2", "v_3", "v_4"] | _ => none

inductive Direction where
  | Forward
  | Inverse
deriving Inhabited, Repr, DecidableEq
def Direction.toIdx : Direction → Int
  | .Forward => 0
  | .Inverse => 1

def Horizontal.kind {α : Type} [Num α] (self : Gen.projections.conversions.Horizontal) : Gen.engine.IoKind :=
  match self with | Gen.projections.conversions.Horizontal.Whatever => Gen.engine.IoKind.Any | Gen.projections.conversions.Horizontal.Radians => Gen.engine.IoKind.Angular | Gen.projections.conversions.Horizontal.Degrees => Gen.engine.IoKind.Degrees

structure Noop where
deriving Inhabited, Repr, DecidableEq

def Noop.distance_ellipsoid {α : Type} [Num α] (self : Gen.projections.conversions.Noop) : (α × α) :=
  ((1.0 : α), (0.0 : α))

def Noop.forward {α : Type} [Num α] (self : Gen.projections.conversions.Noop) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok coord

def Noop.input_kind {α : Type} [Num α] (self : Gen.projections.conversions.Noop) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

def Noop.inverse {α : Type} [Num α] (self : Gen.projections.conversions.Noop) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok coord

def Noop.output_kind {α : Type} [Num α] (self : Gen.projections.conversions.Noop) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

def Noop.toStep {α : Type} [Num α] (self : Gen.projections.conversions.Noop) : (Gen.engine.Step α) where
  forward := Gen.projections.conversions.Noop.forward (α := α) self
  inverse := Gen.projections.conversions.Noop.inverse (α := α) self
  input_kind := Gen.projections.conversions.Noop.input_kind (α := α) self
  output_kind := Gen.projections.conversions.Noop.output_kind (α := α) self

inductive Role where
  | Push
  | Pop
deriving Inhabited, Repr, DecidableEq
def Role.toIdx : Role → Int
  | .Push => 0
  | .Pop => 1

structure PushPop where
  axes : (Array Bool)
  role : Gen.projections.conversions.Role
deriving Inhabited, Repr, DecidableEq

inductive StackAct where
  | Push
  | Pop
deriving Inhabited, Repr, DecidableEq
def StackAct.toIdx : StackAct → Int
  | .Push => 0
  | .Pop => 1

def PushPop.act {α : Type} [Num α] (role : Gen.projections.conversions.Role) (direction : Gen.projections.conversions.Direction) : Gen.projections.conversions.StackAct :=
  match (role, direction) with | (Gen.projections.conversions.Role.Push, Gen.projections.conversions.Direction.Forward) | (Gen.projections.conversions.Role.Pop, Gen.projections.conversions.Direction.Inverse) => Gen.projections.conversions.StackAct.Push | (Gen.projections.conversions.Role.Push, Gen.projections.conversions.Direction.Inverse) | (Gen.projections.conversions.Role.Pop, Gen.projections.conversions.Direction.Forward) => Gen.projections.conversions.StackAct.Pop

def PushPop.create {α : Type} [Num α] (params : Gen.engine.Params) (role : Gen.projections.conversions.Role) : (Except Gen.engine.CreateError Gen.projections.conversions.PushPop) :=
  .ok ({ axes := #[Gen.engine.Params.flag (α := α) params "v_1", Gen.engine.Params.flag (α := α) params "v_2", Gen.engine.Params.flag (α := α) params "v_3", Gen.engine.Params.flag (α := α) params "v_4"], role := role } : Gen.projections.conversions.PushPop)

def PushPop.distance_ellipsoid {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) : (α × α) :=
  ((1.0 : α), (0.0 : α))

def PushPop.forward {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok coord

def apply_stack {α : Type} [Num α] (axes : (Array Bool)) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) (act : Gen.projections.conversions.StackAct) : ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α)) := Id.run do
  let mut stack := stack
  let mut values := #[coord.x, coord.y, coord.z, coord.t]
  for (index, selected) in axes.mapIdx fun k x => ((k : Int), x) do
    if ¬ (selected = true) then
      continue
    match act with
    | Gen.projections.conversions.StackAct.Push =>
      let t'2 := Gen.engine.PipelineStack.push_axis (α := α) stack index (Rs.idx values index)
      stack := t'2
    | Gen.projections.conversions.StackAct.Pop =>
      let (t'3, t'4) := Gen.engine.PipelineStack.pop_axis (α := α) stack index
      stack := t'4
      match t'3 with
      | .some value =>
        values := Rs.setIdx values index value
      | _ =>
        pure ()
  return (({ x := Rs.idx values (0 : Int), y := Rs.idx values (1 : Int), z := Rs.idx values (2 : Int), t := Rs.idx values (3 : Int) } : (Gen.engine.Coord α)), stack)

def PushPop.forward_in_pipeline {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) : (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))) := do
  let mut stack := stack
  let (t'1, t'2) := Gen.projections.conversions.apply_stack (α := α) self.axes coord stack ((Gen.projections.conversions.PushPop.act (α := α)) self.role Gen.projections.conversions.Direction.Forward)
  stack := t'2
  return (t'1, stack)

def PushPop.input_kind {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

def PushPop.inverse {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok coord

def PushPop.inverse_in_pipeline {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) : (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))) := do
  let mut stack := stack
  let (t'1, t'2) := Gen.projections.conversions.apply_stack (α := α) self.axes coord stack ((Gen.projections.conversions.PushPop.act (α := α)) self.role Gen.projections.conversions.Direction.Inverse)
  stack := t'2
  return (t'1, stack)

def PushPop.needs_pipeline_stack {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) : Bool :=
  self.axes.any (fun (selected : Bool) => selected)

def PushPop.output_kind {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

def PushPop.stack_op {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) (inverse : Bool) : (Option Gen.engine.plan.StackOp) :=
  (let direction := if inverse = true then Gen.projections.conversions.Direction.Inverse else Gen.projections.conversions.Direction.Forward; let push := match (Gen.projections.conversions.PushPop.act (α := α)) self.role direction with | Gen.projections.conversions.StackAct.Push => true | _ => false; some ((Gen.engine.plan.StackOp.new (α := α)) self.axes push))

def PushPop.toStep {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) : (Gen.engine.Step α) where
  forward := Gen.projections.conversions.PushPop.forward (α := α) self
  inverse := Gen.projections.conversions.PushPop.inverse (α := α) self
  input_kind := Gen.projections.conversions.PushPop.input_kind (α := α) self
  output_kind := Gen.projections.conversions.PushPop.output_kind (α := α) self

structure Resolved (α : Type) where
  factor : α
  linear : (Option Bool)
  horizontal : Gen.projections.conversions.Horizontal
deriving Inhabited

structure Set (α : Type) where
  values : (Array (Option α))
deriving Inhabited

def Set.apply {α : Type} [Num α] (self : (Gen.projections.conversions.Set α)) (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) :=
  ({ x := (Rs.idx self.values (0 : Int)).getD coord.x, y := (Rs.idx self.values (1 : Int)).getD coord.y, z := (Rs.idx self.values (2 : Int)).getD coord.z, t := (Rs.idx self.values (3 : Int)).getD coord.t } : (Gen.engine.Coord α))

def optional_number {α : Type} [Num α] (params : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError (Option α)) := do
  if ¬ ((Gen.engine.Params.flag (α := α) params key) = true) then
    return none
  let t'1 ← Gen.engine.Params.number (α := α) params key
  return some (t'1.getD (0.0 : α))

def Set.create {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError (Gen.projections.conversions.Set α)) := do
  let t'1 ← (Gen.projections.conversions.optional_number (α := α)) params "v_1"
  let t'2 ← (Gen.projections.conversions.optional_number (α := α)) params "v_2"
  let t'3 ← (Gen.projections.conversions.optional_number (α := α)) params "v_3"
  let t'4 ← (Gen.projections.conversions.optional_number (α := α)) params "v_4"
  return ({ values := #[t'1, t'2, t'3, t'4] } : (Gen.projections.conversions.Set α))

def Set.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.conversions.Set α)) : (α × α) :=
  ((1.0 : α), (0.0 : α))

def Set.forward {α : Type} [Num α] (self : (Gen.projections.conversions.Set α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok (Gen.projections.conversions.Set.apply (α := α) self coord)

def Set.input_kind {α : Type} [Num α] (self : (Gen.projections.conversions.Set α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

def Set.inverse {α : Type} [Num α] (self : (Gen.projections.conversions.Set α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok (Gen.projections.conversions.Set.apply (α := α) self coord)

def Set.output_kind {α : Type} [Num α] (self : (Gen.projections.conversions.Set α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

def Set.toStep {α : Type} [Num α] (self : (Gen.projections.conversions.Set α)) : (Gen.engine.Step α) where
  forward := Gen.projections.conversions.Set.forward (α := α) self
  inverse := Gen.projections.conversions.Set.inverse (α := α) self
  input_kind := Gen.projections.conversions.Set.input_kind (α := α) self
  output_kind := Gen.projections.conversions.Set.output_kind (α := α) self

inductive TimeUnit where
  | Mjd
  | DecimalYear
  | GpsWeek
  | Yyyymmdd
deriving Inhabited, Repr, DecidableEq
def TimeUnit.toIdx : TimeUnit → Int
  | .Mjd => 0
  | .DecimalYear => 1
  | .GpsWeek => 2
  | .Yyyymmdd => 3

def is_leap_year {α : Type} [Num α] (year : Int) : Bool :=
  ((decide ((Int.tmod year (4 : Int)) = (0 : Int))) && (decide ((Int.tmod year (100 : Int)) ≠ (0 : Int)))) || (decide ((Int.tmod year (400 : Int)) = (0 : Int)))

def days_in_year {α : Type} [Num α] (year : Int) : Int :=
  if ((Gen.projections.conversions.is_leap_year (α := α)) year) = true then (366 : Int) else (365 : Int)

def mjd_to_decimalyear {α : Type} [Num α] (mjd : α) : α := Id.run do
  if (¬ ((Num.isFinite mjd) = true)) ∨ (¬ ((decide ((-1.0e8 : α) ≤ mjd) && decide (mjd ≤ (1.0e8 : α))) = true)) then
    return (0.0 : α)
  let mut year := (1859 : Int)
  let mut mjd_iter := (Num.ofInt ((14 : Int) + (31 : Int)) : α)
  for _ in [0:Rs.loopFuel] do
    if ¬ (mjd ≥ mjd_iter) then break
    if year ≥ (300000 : Int) then
      return (0.0 : α)
    mjd_iter := mjd_iter + (Num.ofInt ((Gen.projections.conversions.days_in_year (α := α)) year) : α)
    year := year + (1 : Int)
  year := year - (1 : Int)
  mjd_iter := mjd_iter - (Num.ofInt ((Gen.projections.conversions.days_in_year (α := α)) year) : α)
  return (Num.ofInt year : α) + ((mjd - mjd_iter) / (Num.ofInt ((Gen.projections.conversions.days_in_year (α := α)) year) : α))

def clamped_month {α : Type} [Num α] (month : Int) : Int :=
  if (month < (0 : Int)) ∨ (month > (12 : Int)) then (12 : Int) else (if month = (0 : Int) then (1 : Int) else month)

def days_in_month {α : Type} [Num α] (year : Int) (month : Int) : Int :=
  if (((Gen.projections.conversions.clamped_month (α := α)) month) = (2 : Int)) ∧ (((Gen.projections.conversions.is_leap_year (α := α)) year) = true) then (29 : Int) else if ((Gen.projections.conversions.clamped_month (α := α)) month) = (2 : Int) then (28 : Int) else if (((Gen.projections.conversions.clamped_month (α := α)) month) = (4 : Int)) ∨ (((Gen.projections.conversions.clamped_month (α := α)) month) = (6 : Int)) ∨ (((Gen.projections.conversions.clamped_month (α := α)) month) = (9 : Int)) ∨ (((Gen.projections.conversions.clamped_month (α := α)) month) = (11 : Int)) then (30 : Int) else (31 : Int)

def lround_i32 {α : Type} [Num α] (value : α) : Int := Id.run do
  let rounded := Num.round value
  if ((¬ ((Num.isFinite rounded) = true)) ∨ (rounded < (Num.ofInt ((-(2 ^ 31)) : Int) : α))) ∨ (rounded > (Num.ofInt ((2 ^ 31 - 1) : Int) : α)) then
    return (0 : Int)
  if True then
    return Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) rounded
  else
    return default

def mjd_to_yyyymmdd {α : Type} [Num α] (mjd : α) : α := Id.run do
  if ¬ ((Num.isFinite mjd) = true) then
    return (0.0 : α)
  let date := (Gen.projections.conversions.lround_i32 (α := α)) mjd
  if date < (0 : Int) then
    return (0.0 : α)
  let mut date_iter := (14 : Int) + (31 : Int)
  let mut year := (1859 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (date ≥ date_iter) then break
    if year ≥ (300000 : Int) then
      return (0.0 : α)
    date_iter := date_iter + ((Gen.projections.conversions.days_in_year (α := α)) year)
    year := year + (1 : Int)
  year := year - (1 : Int)
  date_iter := date_iter - ((Gen.projections.conversions.days_in_year (α := α)) year)
  let mut month := (1 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ ((date_iter + ((Gen.projections.conversions.days_in_month (α := α)) year month)) ≤ date) then break
    date_iter := date_iter + ((Gen.projections.conversions.days_in_month (α := α)) year month)
    month := month + (1 : Int)
  let day := (date - date_iter) + (1 : Int)
  return (((Num.ofInt year : α) * (10000.0 : α)) + ((Num.ofInt month : α) * (100.0 : α))) + (Num.ofInt day : α)

def TimeUnit.leave_mjd {α : Type} [Num α] (self : Gen.projections.conversions.TimeUnit) (value : α) : α :=
  match self with | Gen.projections.conversions.TimeUnit.Mjd => value | Gen.projections.conversions.TimeUnit.DecimalYear => (Gen.projections.conversions.mjd_to_decimalyear (α := α)) value | Gen.projections.conversions.TimeUnit.GpsWeek => (value - (44244.0 : α)) / (7.0 : α) | Gen.projections.conversions.TimeUnit.Yyyymmdd => (Gen.projections.conversions.mjd_to_yyyymmdd (α := α)) value

def TimeUnit.parse {α : Type} [Num α] (text : String) : (Option Gen.projections.conversions.TimeUnit) :=
  match text with | "mjd" => some Gen.projections.conversions.TimeUnit.Mjd | "decimalyear" => some Gen.projections.conversions.TimeUnit.DecimalYear | "gps_week" => some Gen.projections.conversions.TimeUnit.GpsWeek | "yyyymmdd" => some Gen.projections.conversions.TimeUnit.Yyyymmdd | _ => none

def floor_i32 {α : Type} [Num α] (value : α) : Int := Id.run do
  let floored := Num.floor value
  if ((¬ ((Num.isFinite floored) = true)) ∨ (floored < (Num.ofInt ((-(2 ^ 31)) : Int) : α))) ∨ (floored > (Num.ofInt ((2 ^ 31 - 1) : Int) : α)) then
    return (0 : Int)
  if True then
    return Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) floored
  else
    return default

def decimalyear_to_mjd {α : Type} [Num α] (decimalyear : α) : α := Id.run do
  if ¬ ((decimalyear ≥ (-10000.0 : α)) ∧ (decimalyear ≤ (10000.0 : α))) then
    return (0.0 : α)
  let mut year := (Gen.projections.conversions.floor_i32 (α := α)) decimalyear
  let fractional := decimalyear - (Num.ofInt year : α)
  let mut mjd := (((Num.ofInt (year - (1859 : Int)) : α) * (365.0 : α)) + (14.0 : α)) + (31.0 : α)
  mjd := mjd + (fractional * (Num.ofInt ((Gen.projections.conversions.days_in_year (α := α)) year) : α))
  year := year - (1 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (year > (1858 : Int)) then break
    if ((Gen.projections.conversions.is_leap_year (α := α)) year) = true then
      mjd := mjd + (1.0 : α)
    year := year - (1 : Int)
  return mjd

def daynumber_in_year {α : Type} [Num α] (year : Int) (month : Int) (day : Int) : Int := Id.run do
  let month := (Gen.projections.conversions.clamped_month (α := α)) month
  let dim := (Gen.projections.conversions.days_in_month (α := α)) year month
  let day := if (day < (0 : Int)) ∨ (day > dim) then dim else day
  let mut daynumber := (0 : Int)
  let mut cursor := (1 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (cursor < month) then break
    daynumber := daynumber + ((Gen.projections.conversions.days_in_month (α := α)) year cursor)
    cursor := cursor + (1 : Int)
  return daynumber + day

def yyyymmdd_to_mjd {α : Type} [Num α] (yyyymmdd : α) : α := Id.run do
  if ¬ ((Num.isFinite yyyymmdd) = true) then
    return (0.0 : α)
  let year := (Gen.projections.conversions.floor_i32 (α := α)) (yyyymmdd / (10000.0 : α))
  let month := (Gen.projections.conversions.floor_i32 (α := α)) ((yyyymmdd - ((Num.ofInt year : α) * (10000.0 : α))) / (100.0 : α))
  let day := (Gen.projections.conversions.floor_i32 (α := α)) ((yyyymmdd - ((Num.ofInt year : α) * (10000.0 : α))) - ((Num.ofInt month : α) * (100.0 : α)))
  if ¬ ((decide ((-10000 : Int) ≤ year) && decide (year ≤ (1000000 : Int))) = true) then
    return (0.0 : α)
  let mut mjd := (Num.ofInt ((Gen.projections.conversions.daynumber_in_year (α := α)) year month day) : α)
  let mut walking := year - (1 : Int)
  let mut guard := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (walking > (1858 : Int)) then break
    mjd := mjd + (Num.ofInt ((Gen.projections.conversions.days_in_year (α := α)) walking) : α)
    walking := walking - (1 : Int)
    guard := guard + (1 : Int)
    if guard > (200000 : Int) then
      return (0.0 : α)
  return (mjd + (13.0 : α)) + (31.0 : α)

def TimeUnit.to_mjd {α : Type} [Num α] (self : Gen.projections.conversions.TimeUnit) (value : α) : α :=
  match self with | Gen.projections.conversions.TimeUnit.Mjd => value | Gen.projections.conversions.TimeUnit.DecimalYear => (Gen.projections.conversions.decimalyear_to_mjd (α := α)) value | Gen.projections.conversions.TimeUnit.GpsWeek => (44244.0 : α) + (value * (7.0 : α)) | Gen.projections.conversions.TimeUnit.Yyyymmdd => (Gen.projections.conversions.yyyymmdd_to_mjd (α := α)) value

structure UnitConvert (α : Type) where
  xy_factor : α
  z_factor : α
  t_in : (Option Gen.projections.conversions.TimeUnit)
  t_out : (Option Gen.projections.conversions.TimeUnit)
  left : Gen.projections.conversions.Horizontal
  right : Gen.projections.conversions.Horizontal
  lam0 : α
  from_greenwich : α
  z0 : α
  vfr_meter : α
  over : Bool
  a : α
  es : α
deriving Inhabited

def UnitConvert.affine {α : Type} [Num α] (self : (Gen.projections.conversions.UnitConvert α)) (inverse : Bool) : (Option (Gen.engine.plan.Affine α)) := Id.run do
  if (self.t_in.isSome = true) ∨ (self.t_out.isSome = true) then
    return none
  if inverse = true then
    if self.left = Gen.projections.conversions.Horizontal.Radians then
      return none
    return some ((Gen.engine.plan.Affine.scale (α := α)) ((1.0 : α) / self.xy_factor) ((1.0 : α) / self.z_factor))
  if (self.right = Gen.projections.conversions.Horizontal.Radians) ∧ ((¬ Num.eq self.vfr_meter (1.0 : α)) ∨ (¬ Num.eq self.z0 (0.0 : α))) then
    return none
  return some ((Gen.engine.plan.Affine.scale (α := α)) self.xy_factor self.z_factor)

def convert_time {α : Type} [Num α] (time : α) (t_in : (Option Gen.projections.conversions.TimeUnit)) (t_out : (Option Gen.projections.conversions.TimeUnit)) : α := Id.run do
  let mut time := time
  match t_in with
  | .some unit =>
    time := Gen.projections.conversions.TimeUnit.to_mjd (α := α) unit time
  | _ =>
    pure ()
  match t_out with
  | .some unit =>
    time := Gen.projections.conversions.TimeUnit.leave_mjd (α := α) unit time
  | _ =>
    pure ()
  return time

def convert_time_inverse {α : Type} [Num α] (time : α) (t_in : (Option Gen.projections.conversions.TimeUnit)) (t_out : (Option Gen.projections.conversions.TimeUnit)) : α := Id.run do
  let mut time := time
  match t_out with
  | .some unit =>
    time := Gen.projections.conversions.TimeUnit.to_mjd (α := α) unit time
  | _ =>
    pure ()
  match t_in with
  | .some unit =>
    time := Gen.projections.conversions.TimeUnit.leave_mjd (α := α) unit time
  | _ =>
    pure ()
  return time

def UnitConvert.convert {α : Type} [Num α] (self : (Gen.projections.conversions.UnitConvert α)) (coord : (Gen.engine.Coord α)) (inverse : Gen.projections.conversions.Direction) : (Gen.engine.Coord α) := Id.run do
  let mut coord := coord
  let (xy_factor, z_factor) := match inverse with | Gen.projections.conversions.Direction.Forward => (self.xy_factor, self.z_factor) | Gen.projections.conversions.Direction.Inverse => ((1.0 : α) / self.xy_factor, (1.0 : α) / self.z_factor)
  coord := ({ coord with x := coord.x * xy_factor } : (Gen.engine.Coord α))
  coord := ({ coord with y := coord.y * xy_factor } : (Gen.engine.Coord α))
  coord := ({ coord with z := coord.z * z_factor } : (Gen.engine.Coord α))
  coord := ({ coord with t := match inverse with | Gen.projections.conversions.Direction.Forward => (Gen.projections.conversions.convert_time (α := α)) coord.t self.t_in self.t_out | Gen.projections.conversions.Direction.Inverse => (Gen.projections.conversions.convert_time_inverse (α := α)) coord.t self.t_in self.t_out } : (Gen.engine.Coord α))
  return coord

def UnitConvert.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.conversions.UnitConvert α)) : (α × α) :=
  (self.a, self.es)

def UnitConvert.forward {α : Type} [Num α] (self : (Gen.projections.conversions.UnitConvert α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := Gen.projections.conversions.UnitConvert.convert (α := α) self coord Gen.projections.conversions.Direction.Forward
  if self.right = Gen.projections.conversions.Horizontal.Radians then
    coord := ({ coord with z := self.vfr_meter * (coord.z + self.z0) } : (Gen.engine.Coord α))
  return coord

def UnitConvert.input_kind {α : Type} [Num α] (self : (Gen.projections.conversions.UnitConvert α)) : Gen.engine.IoKind :=
  Gen.projections.conversions.Horizontal.kind (α := α) self.left

def UnitConvert.inverse {α : Type} [Num α] (self : (Gen.projections.conversions.UnitConvert α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := Gen.projections.conversions.UnitConvert.convert (α := α) self coord Gen.projections.conversions.Direction.Inverse
  if self.left = Gen.projections.conversions.Horizontal.Radians then
    coord := ({ coord with x := coord.x + (self.from_greenwich + self.lam0) } : (Gen.engine.Coord α))
    if ¬ (self.over = true) then
      coord := ({ coord with x := (Gen.angle.adjlon (α := α)) coord.x } : (Gen.engine.Coord α))
  return coord

def UnitConvert.output_kind {α : Type} [Num α] (self : (Gen.projections.conversions.UnitConvert α)) : Gen.engine.IoKind :=
  Gen.projections.conversions.Horizontal.kind (α := α) self.right

def UnitConvert.toStep {α : Type} [Num α] (self : (Gen.projections.conversions.UnitConvert α)) : (Gen.engine.Step α) where
  forward := Gen.projections.conversions.UnitConvert.forward (α := α) self
  inverse := Gen.projections.conversions.UnitConvert.inverse (α := α) self
  input_kind := Gen.projections.conversions.UnitConvert.input_kind (α := α) self
  output_kind := Gen.projections.conversions.UnitConvert.output_kind (α := α) self

def resolve_unit {α : Type} [Num α] (text : String) (key : String) : (Except Gen.engine.CreateError (Gen.projections.conversions.Resolved α)) := do
  match (Gen.projections.conversions.named_units (α := α)).find? (fun (unit : (Gen.projections.conversions.NamedUnit α)) => decide (unit.id' = text)) with
  | .some unit =>
    return ({ factor := unit.factor, linear := some unit.linear, horizontal := unit.horizontal } : (Gen.projections.conversions.Resolved α))
  | _ =>
    pure ()
  let unknown := fun (_ : Unit) => (Gen.engine.CreateError.illegal (α := α)) ("unknown " ++ key ++ " unit")
  let .some factor := (Gen.engine.proj_number (α := α)) text
    | throw (unknown ())
  if (Num.eq factor (0.0 : α)) ∨ (Num.eq ((1.0 : α) / factor) (0.0 : α)) then
    throw (unknown ())
  return ({ factor := factor, linear := none, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.Resolved α))

def same_family {α : Type} [Num α] (left : (Option Bool)) (right : (Option Bool)) (key : String) : (Except Gen.engine.CreateError Unit) := do
  match (left, right) with
  | (.some left, .some right) =>
    if left ≠ right then
      let prefix' := Rs.trimEndMatches key (Rs.pStr "_in")
      throw ((Gen.engine.CreateError.illegal (α := α)) ("inconsistent unit type between " ++ prefix' ++ "_in and " ++ prefix' ++ "_out"))
  | _ =>
    pure ()
  return ()

def take_scale {α : Type} [Num α] (params : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError (Option (Gen.projections.conversions.Resolved α))) := do
  if ¬ ((Gen.engine.Params.flag (α := α) params key) = true) then
    return none
  let text := (Gen.engine.Params.text (α := α) params key).getD ""
  let t'1 ← (Gen.projections.conversions.resolve_unit (α := α)) text key
  return some t'1

end Gen.projections.conversions

end ProjModel

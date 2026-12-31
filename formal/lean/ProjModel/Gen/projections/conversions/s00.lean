-- Written by formal/extract from src/projections/conversions.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.projections.conversions.Noop where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.conversions.Noop.distance_ellipsoid {α : Type} [Num α] (self : Gen.projections.conversions.Noop) : (α × α) :=
  ((1.0 : α), (0.0 : α))

inductive Gen.projections.conversions.Role where
  | Push
  | Pop
deriving Inhabited, Repr, DecidableEq
def Gen.projections.conversions.Role.toIdx : Gen.projections.conversions.Role → Int
  | .Push => 0
  | .Pop => 1

structure Gen.projections.conversions.PushPop where
  axes : (Array Bool)
  role : Gen.projections.conversions.Role
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.projections.conversions.PushPop.distance_ellipsoid {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) : (α × α) :=
  ((1.0 : α), (0.0 : α))

inductive Gen.projections.conversions.Direction where
  | Forward
  | Inverse
deriving Inhabited, Repr, DecidableEq
def Gen.projections.conversions.Direction.toIdx : Gen.projections.conversions.Direction → Int
  | .Forward => 0
  | .Inverse => 1

inductive Gen.projections.conversions.StackAct where
  | Push
  | Pop
deriving Inhabited, Repr, DecidableEq
def Gen.projections.conversions.StackAct.toIdx : Gen.projections.conversions.StackAct → Int
  | .Push => 0
  | .Pop => 1

@[nospecialize] def Gen.projections.conversions.PushPop.act {α : Type} [Num α] (role : Gen.projections.conversions.Role) (direction : Gen.projections.conversions.Direction) : Gen.projections.conversions.StackAct :=
  match (role, direction) with | (Gen.projections.conversions.Role.Push, Gen.projections.conversions.Direction.Forward) | (Gen.projections.conversions.Role.Pop, Gen.projections.conversions.Direction.Inverse) => Gen.projections.conversions.StackAct.Push | (Gen.projections.conversions.Role.Push, Gen.projections.conversions.Direction.Inverse) | (Gen.projections.conversions.Role.Pop, Gen.projections.conversions.Direction.Forward) => Gen.projections.conversions.StackAct.Pop

@[nospecialize] def Gen.projections.conversions.PushPop.needs_pipeline_stack {α : Type} [Num α] (self : Gen.projections.conversions.PushPop) : Bool :=
  self.axes.any (fun (selected : Bool) => selected)

structure Gen.projections.conversions.Set (α : Type) where
  values : (Array (Option α))
deriving Inhabited

@[nospecialize] def Gen.projections.conversions.Set.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.conversions.Set α)) : (α × α) :=
  ((1.0 : α), (0.0 : α))

inductive Gen.projections.conversions.Horizontal where
  | Whatever
  | Radians
  | Degrees
deriving Inhabited, Repr, DecidableEq
def Gen.projections.conversions.Horizontal.toIdx : Gen.projections.conversions.Horizontal → Int
  | .Whatever => 0
  | .Radians => 1
  | .Degrees => 2

inductive Gen.projections.conversions.TimeUnit where
  | Mjd
  | DecimalYear
  | GpsWeek
  | Yyyymmdd
deriving Inhabited, Repr, DecidableEq
def Gen.projections.conversions.TimeUnit.toIdx : Gen.projections.conversions.TimeUnit → Int
  | .Mjd => 0
  | .DecimalYear => 1
  | .GpsWeek => 2
  | .Yyyymmdd => 3

structure Gen.projections.conversions.UnitConvert (α : Type) where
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
  geoc : Bool
  lon_wrap : (Option α)
  a : α
  es : α
deriving Inhabited

@[nospecialize] def Gen.projections.conversions.TimeUnit.parse {α : Type} [Num α] (text : String) : (Option Gen.projections.conversions.TimeUnit) :=
  match text with | "mjd" => some Gen.projections.conversions.TimeUnit.Mjd | "decimalyear" => some Gen.projections.conversions.TimeUnit.DecimalYear | "gps_week" => some Gen.projections.conversions.TimeUnit.GpsWeek | "yyyymmdd" => some Gen.projections.conversions.TimeUnit.Yyyymmdd | _ => none

structure Gen.projections.conversions.Resolved (α : Type) where
  factor : α
  linear : (Option Bool)
  horizontal : Gen.projections.conversions.Horizontal
deriving Inhabited

structure Gen.projections.conversions.NamedUnit (α : Type) where
  id' : String
  factor : α
  linear : Bool
  horizontal : Gen.projections.conversions.Horizontal
deriving Inhabited

@[nospecialize] def Gen.projections.conversions.DEG_TO_RAD {α : Type} [Num α] : α :=
  (0.017453292519943296 : α)

@[nospecialize] def Gen.projections.conversions.GRAD_TO_RAD {α : Type} [Num α] : α :=
  (0.015707963267948967 : α)

@[nospecialize] def Gen.projections.conversions.named_units {α : Type} [Num α] : (Array (Gen.projections.conversions.NamedUnit α)) :=
  (let UNITS : (Array (Gen.projections.conversions.NamedUnit α)) := #[({ id' := "km", factor := (1000.0 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "m", factor := (1.0 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "dm", factor := (0.1 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "cm", factor := (0.01 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "mm", factor := (0.001 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "kmi", factor := (1852.0 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)),
    ({ id' := "in", factor := (0.0254 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "ft", factor := (0.3048 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "yd", factor := (0.9144 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "mi", factor := (1609.344 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "fath", factor := (1.8288 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "ch", factor := (20.1168 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)),
    ({ id' := "link", factor := (0.201168 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "us-in", factor := (100.0 : α) / (3937.0 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "us-ft", factor := (1200.0 : α) / (3937.0 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "us-yd", factor := (3600.0 : α) / (3937.0 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "us-ch", factor := (79200.0 : α) / (3937.0 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "us-mi", factor := (6336000.0 : α) / (3937.0 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)),
    ({ id' := "ind-yd", factor := (0.91439523 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "ind-ft", factor := (0.30479841 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "ind-ch", factor := (20.11669506 : α), linear := true, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "rad", factor := (1.0 : α), linear := false, horizontal := Gen.projections.conversions.Horizontal.Radians } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "deg", factor := (Gen.projections.conversions.DEG_TO_RAD (α := α) : α), linear := false, horizontal := Gen.projections.conversions.Horizontal.Degrees } : (Gen.projections.conversions.NamedUnit α)), ({ id' := "grad", factor := (Gen.projections.conversions.GRAD_TO_RAD (α := α) : α), linear := false, horizontal := Gen.projections.conversions.Horizontal.Whatever } : (Gen.projections.conversions.NamedUnit α))]; UNITS)

@[nospecialize] def Gen.projections.conversions.UnitConvert.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.conversions.UnitConvert α)) : (α × α) :=
  (self.a, self.es)

@[nospecialize] def Gen.projections.conversions.TimeUnit.day_rounding {α : Type} [Num α] (self : Gen.projections.conversions.TimeUnit) : α :=
  match self with | Gen.projections.conversions.TimeUnit.DecimalYear => (0.5e-4 : α) * (366.0 : α) | Gen.projections.conversions.TimeUnit.Mjd | Gen.projections.conversions.TimeUnit.GpsWeek | Gen.projections.conversions.TimeUnit.Yyyymmdd => (1.0e-6 : α)

@[nospecialize] def Gen.projections.conversions.clamped_month {α : Type} [Num α] (month : Int) : Int :=
  if (month < (0 : Int)) ∨ (month > (12 : Int)) then (12 : Int) else (if month = (0 : Int) then (1 : Int) else month)

@[nospecialize] def Gen.projections.conversions.is_leap_year {α : Type} [Num α] (year : Int) : Bool :=
  ((decide ((Int.tmod year (4 : Int)) = (0 : Int))) && (decide ((Int.tmod year (100 : Int)) ≠ (0 : Int)))) || (decide ((Int.tmod year (400 : Int)) = (0 : Int)))

@[nospecialize] def Gen.projections.conversions.days_in_month {α : Type} [Num α] (year : Int) (month : Int) : Int :=
  (let t'1 := (Gen.projections.conversions.clamped_month (α := α)) month; match t'1 with | 2 => (if (((Gen.projections.conversions.is_leap_year (α := α)) year) = true) then (29 : Int) else (match t'1 with | 2 => (28 : Int) | 4 | 6 | 9 | 11 => (30 : Int) | _ => (31 : Int))) | _ => (match t'1 with | 2 => (28 : Int) | 4 | 6 | 9 | 11 => (30 : Int) | _ => (31 : Int)))

@[nospecialize] def Gen.projections.conversions.f64_from_day {α : Type} [Num α] (day : Int) : α :=
  (Num.ofInt ((if (-(2 ^ 31)) ≤ day ∧ day ≤ (2 ^ 31 - 1) then Except.ok day else Except.error ()).toOption.getD default) : α)

@[nospecialize] def Gen.projections.conversions.civil_to_mjd {α : Type} [Num α] (year : Int) (month : Int) (day : Int) : α :=
  (let month'1 := (Gen.projections.conversions.clamped_month (α := α)) month; let dim := (Gen.projections.conversions.days_in_month (α := α)) year month'1; let day'2 := if (day < (0 : Int)) ∨ (day > dim) then dim else day; let (year'3, month'4) := if month'1 ≤ (2 : Int) then (year - (1 : Int), month'1 + (9 : Int)) else (year, month'1 - (3 : Int)); let days := (((((((365 : Int) * year'3) + (Int.ediv year'3 (4 : Int))) - (Int.ediv year'3 (100 : Int))) + (Int.ediv year'3 (400 : Int))) + (Int.tdiv (((153 : Int) * month'4) + (2 : Int)) (5 : Int))) + day'2) - (1 : Int); (Gen.projections.conversions.f64_from_day (α := α)) (days - (678881 : Int)))

@[nospecialize] def Gen.projections.conversions.days_in_year {α : Type} [Num α] (year : Int) : Int :=
  if ((Gen.projections.conversions.is_leap_year (α := α)) year) = true then (366 : Int) else (365 : Int)

@[nospecialize] def Gen.projections.conversions.floor_i32 {α : Type} [Num α] (value : α) : Int := Id.run do
  let floored := Num.floor value
  if ((¬ ((Num.isFinite floored) = true)) ∨ (floored < (Num.ofInt ((-(2 ^ 31)) : Int) : α))) ∨ (floored > (Num.ofInt ((2 ^ 31 - 1) : Int) : α)) then
    return (0 : Int)
  if True then
    return Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) floored
  else
    return default

@[nospecialize] def Gen.projections.conversions.mjd_to_civil {α : Type} [Num α] (mjd : Int) : (Int × Int × Int) :=
  (let days := mjd + (678881 : Int); let era := Int.ediv days (146097 : Int); let day_of_era := Int.emod days (146097 : Int); let year_of_era := Int.tdiv (((day_of_era - (Int.tdiv day_of_era (1460 : Int))) + (Int.tdiv day_of_era (36524 : Int))) - (Int.tdiv day_of_era (146096 : Int))) (365 : Int); let day_of_year := day_of_era - ((((365 : Int) * year_of_era) + (Int.tdiv year_of_era (4 : Int))) - (Int.tdiv year_of_era (100 : Int))); let shifted := Int.tdiv (((5 : Int) * day_of_year) + (2 : Int)) (153 : Int); let day := (day_of_year - (Int.tdiv (((153 : Int) * shifted) + (2 : Int)) (5 : Int))) + (1 : Int); let (month, carry) := if shifted < (10 : Int) then (shifted + (3 : Int), (0 : Int)) else (shifted - (9 : Int), (1 : Int)); let small := fun (value : Int) => (if (-(2 ^ 31)) ≤ value ∧ value ≤ (2 ^ 31 - 1) then Except.ok value else Except.error ()).toOption.getD default; (small ((year_of_era + ((400 : Int) * era)) + carry), small month, small day))

@[nospecialize] def Gen.projections.conversions.mjd_to_decimalyear {α : Type} [Num α] (mjd : α) : α := Id.run do
  if (¬ ((Num.isFinite mjd) = true)) ∨ (¬ ((decide ((-1.0e8 : α) ≤ mjd) && decide (mjd ≤ (1.0e8 : α))) = true)) then
    return (0.0 : α)
  let (year, _, _) := (Gen.projections.conversions.mjd_to_civil (α := α)) ((Gen.projections.conversions.floor_i32 (α := α)) mjd)
  return (Num.ofInt year : α) + ((mjd - ((Gen.projections.conversions.civil_to_mjd (α := α)) year (1 : Int) (1 : Int))) / (Num.ofInt ((Gen.projections.conversions.days_in_year (α := α)) year) : α))

@[nospecialize] def Gen.projections.conversions.mjd_to_yyyymmdd {α : Type} [Num α] (mjd : α) : α := Id.run do
  if (¬ ((Num.isFinite mjd) = true)) ∨ (¬ ((decide ((-1.0e8 : α) ≤ mjd) && decide (mjd ≤ (1.0e8 : α))) = true)) then
    return (0.0 : α)
  let (year, month, day) := (Gen.projections.conversions.mjd_to_civil (α := α)) ((Gen.projections.conversions.floor_i32 (α := α)) mjd)
  return (((Num.ofInt year : α) * (10000.0 : α)) + ((Num.ofInt month : α) * (100.0 : α))) + (Num.ofInt day : α)

@[nospecialize] def Gen.projections.conversions.TimeUnit.leave_mjd {α : Type} [Num α] (self : Gen.projections.conversions.TimeUnit) (value : α) : α :=
  match self with | Gen.projections.conversions.TimeUnit.Mjd => value | Gen.projections.conversions.TimeUnit.DecimalYear => (Gen.projections.conversions.mjd_to_decimalyear (α := α)) value | Gen.projections.conversions.TimeUnit.GpsWeek => (value - (44244.0 : α)) / (7.0 : α) | Gen.projections.conversions.TimeUnit.Yyyymmdd => (Gen.projections.conversions.mjd_to_yyyymmdd (α := α)) value

@[nospecialize] def Gen.projections.conversions.decimalyear_to_mjd {α : Type} [Num α] (decimalyear : α) : α := Id.run do
  if ¬ ((decimalyear ≥ (-10000.0 : α)) ∧ (decimalyear ≤ (10000.0 : α))) then
    return (0.0 : α)
  let year := (Gen.projections.conversions.floor_i32 (α := α)) decimalyear
  let fractional := decimalyear - (Num.ofInt year : α)
  return ((Gen.projections.conversions.civil_to_mjd (α := α)) year (1 : Int) (1 : Int)) + (fractional * (Num.ofInt ((Gen.projections.conversions.days_in_year (α := α)) year) : α))

@[nospecialize] def Gen.projections.conversions.yyyymmdd_to_mjd {α : Type} [Num α] (yyyymmdd : α) : α := Id.run do
  if ¬ ((Num.isFinite yyyymmdd) = true) then
    return (0.0 : α)
  let year := (Gen.projections.conversions.floor_i32 (α := α)) (yyyymmdd / (10000.0 : α))
  let month := (Gen.projections.conversions.floor_i32 (α := α)) ((yyyymmdd - ((Num.ofInt year : α) * (10000.0 : α))) / (100.0 : α))
  let day := (Gen.projections.conversions.floor_i32 (α := α)) ((yyyymmdd - ((Num.ofInt year : α) * (10000.0 : α))) - ((Num.ofInt month : α) * (100.0 : α)))
  if ¬ ((decide ((-10000 : Int) ≤ year) && decide (year ≤ (1000000 : Int))) = true) then
    return (0.0 : α)
  return (Gen.projections.conversions.civil_to_mjd (α := α)) year month day

@[nospecialize] def Gen.projections.conversions.TimeUnit.to_mjd {α : Type} [Num α] (self : Gen.projections.conversions.TimeUnit) (value : α) : α :=
  match self with | Gen.projections.conversions.TimeUnit.Mjd => value | Gen.projections.conversions.TimeUnit.DecimalYear => (Gen.projections.conversions.decimalyear_to_mjd (α := α)) value | Gen.projections.conversions.TimeUnit.GpsWeek => (44244.0 : α) + (value * (7.0 : α)) | Gen.projections.conversions.TimeUnit.Yyyymmdd => (Gen.projections.conversions.yyyymmdd_to_mjd (α := α)) value

@[nospecialize] def Gen.projections.conversions.convert_time {α : Type} [Num α] (time : α) (t_in : (Option Gen.projections.conversions.TimeUnit)) (t_out : (Option Gen.projections.conversions.TimeUnit)) : α := Id.run do
  let mut time := time
  if ¬ ((Num.isFinite time) = true) then
    return time
  match t_in with
  | some unit =>
    time := Gen.projections.conversions.TimeUnit.to_mjd (α := α) unit time
  | _ =>
    pure ()
  match t_out with
  | some unit =>
    if unit = Gen.projections.conversions.TimeUnit.Yyyymmdd then
      time := time + ((Option.map (Gen.projections.conversions.TimeUnit.day_rounding (α := α)) t_in).getD (0.0 : α))
    time := Gen.projections.conversions.TimeUnit.leave_mjd (α := α) unit time
  | _ =>
    pure ()
  return time

@[nospecialize] def Gen.projections.conversions.convert_time_inverse {α : Type} [Num α] (time : α) (t_in : (Option Gen.projections.conversions.TimeUnit)) (t_out : (Option Gen.projections.conversions.TimeUnit)) : α := Id.run do
  let mut time := time
  if ¬ ((Num.isFinite time) = true) then
    return time
  match t_out with
  | some unit =>
    time := Gen.projections.conversions.TimeUnit.to_mjd (α := α) unit time
  | _ =>
    pure ()
  match t_in with
  | some unit =>
    if unit = Gen.projections.conversions.TimeUnit.Yyyymmdd then
      time := time + ((Option.map (Gen.projections.conversions.TimeUnit.day_rounding (α := α)) t_out).getD (0.0 : α))
    time := Gen.projections.conversions.TimeUnit.leave_mjd (α := α) unit time
  | _ =>
    pure ()
  return time

@[nospecialize] def Gen.projections.conversions.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "unitconvert" => some #["xy_in", "xy_out", "z_in", "z_out", "t_in", "t_out"] | "noop" => some #[] | "push" | "pop" | "set" => some #["v_1", "v_2", "v_3", "v_4"] | _ => none

@[nospecialize] def Gen.projections.conversions.angular_proj_unit {α : Type} [Num α] (to_si : α) : (Option String) :=
  (Gen.projections.conversions.named_units (α := α)).findSome? (fun (unit : (Gen.projections.conversions.NamedUnit α)) => if ((!unit.linear) && (decide ((Num.abs (unit.factor - to_si)) < ((1.0e-10 : α) * (Num.abs to_si))))) then some unit.id' else none)

@[nospecialize] def Gen.projections.conversions.linear_proj_unit {α : Type} [Num α] (to_si : α) : (Option String) :=
  (Gen.projections.conversions.named_units (α := α)).findSome? (fun (unit : (Gen.projections.conversions.NamedUnit α)) => if (unit.linear && (decide ((Num.abs (unit.factor - to_si)) < ((1.0e-10 : α) * (Num.abs to_si))))) then some unit.id' else none)

end ProjModel

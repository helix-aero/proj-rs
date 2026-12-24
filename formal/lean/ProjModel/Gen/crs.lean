-- Written by formal/extract from src/crs.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.crs

inductive AngleUnit where
  | Degree
  | Grad
deriving Inhabited, Repr, DecidableEq
def AngleUnit.toIdx : AngleUnit → Int
  | .Degree => 0
  | .Grad => 1

def AngleUnit.proj {α : Type} [Num α] (self : Gen.crs.AngleUnit) : String :=
  match self with | Gen.crs.AngleUnit.Degree => "deg" | Gen.crs.AngleUnit.Grad => "grad"

inductive AxisKind where
  | Lat
  | Lon
  | East
  | North
  | Up
  | X
  | Y
  | Z
deriving Inhabited, Repr, DecidableEq
def AxisKind.toIdx : AxisKind → Int
  | .Lat => 0
  | .Lon => 1
  | .East => 2
  | .North => 3
  | .Up => 4
  | .X => 5
  | .Y => 6
  | .Z => 7

structure Blocker (α : Type) where
  grid : Bool
  accuracy : α
deriving Inhabited

structure Earth (α : Type) where
  a : α
  rf : (Option α)
  b : (Option α)
  datum_auth : String
  datum_code : String
deriving Inhabited

inductive Height where
  | None
  | Ellipsoidal
  | Vertical (auth : String) (code : String)
deriving Inhabited, Repr, DecidableEq

inductive Horizontal where
  | Geographic
  | Projected (f0 : String)
  | Geocentric
deriving Inhabited, Repr, DecidableEq

structure Bound (α : Type) where
  horizontal : Gen.crs.Horizontal
  swap : Bool
  earth : (Gen.crs.Earth α)
  height : Gen.crs.Height
  pm_deg : α
  angle : Gen.crs.AngleUnit
deriving Inhabited

inductive CartSense where
  | Forward
  | Inverse
deriving Inhabited, Repr, DecidableEq
def CartSense.toIdx : CartSense → Int
  | .Forward => 0
  | .Inverse => 1

inductive DatumStep where
  | Helmert (f0 : String)
  | HorizontalGrid (f0 : String)
deriving Inhabited, Repr, DecidableEq

structure DatumChoice (α : Type) where
  accuracy : α
  rank : Int
  step : Gen.crs.DatumStep
deriving Inhabited

structure HelmertCandidate (α : Type) where
  accuracy : α
  rank : Int
  step : String
deriving Inhabited

structure HelmertRaw (α : Type) where
  auth : String
  method : Int
  accuracy : (Option α)
  tx : α
  ty : α
  tz : α
  translation : ((Option String) × (Option String))
  rx : α
  ry : α
  rz : α
  rotation : ((Option String) × (Option String))
  scale : α
  scale_unit : ((Option String) × (Option String))
  dx : α
  dy : α
  dz : α
  rate_translation : ((Option String) × (Option String))
  drx : α
  dry : α
  drz : α
  rate_rotation : ((Option String) × (Option String))
  ds : α
  rate_scale : ((Option String) × (Option String))
  epoch : α
  epoch_unit : ((Option String) × (Option String))
  px : α
  py : α
  pz : α
  source : (String × String)
deriving Inhabited

inductive LoadedKind where
  | Geographic
  | Geocentric
  | Projected
deriving Inhabited, Repr, DecidableEq
def LoadedKind.toIdx : LoadedKind → Int
  | .Geographic => 0
  | .Geocentric => 1
  | .Projected => 2

structure Loaded (α : Type) where
  kind : Gen.crs.LoadedKind
  definition : String
  datum_auth : String
  datum_code : String
  a : α
  rf : (Option α)
  b : (Option α)
deriving Inhabited

structure MethodSpec where
  proj : String
  flags : (Array String)
  sphere_radius : Bool
deriving Inhabited, Repr, DecidableEq

inductive ParamUse where
  | Key (f0 : String)
  | Skip
  | Reject
deriving Inhabited, Repr, DecidableEq

inductive Plane where
  | Geographic
  | Projected
  | Geocentric
deriving Inhabited, Repr, DecidableEq
def Plane.toIdx : Plane → Int
  | .Geographic => 0
  | .Projected => 1
  | .Geocentric => 2

structure RawParam (α : Type) where
  code : Int
  value : α
  unit_type : String
  conv : (Option α)
  unit_name : String
deriving Inhabited

structure TimeShift (α : Type) where
  forward : Bool
  x : α
  y : α
  z : α
  rx : α
  ry : α
  rz : α
  scale : α
  dx : α
  dy : α
  dz : α
  drx : α
  dry : α
  drz : α
  ds : α
  epoch : α
  rated : Bool
  convention : String
deriving Inhabited

structure UnitFactors (α : Type) where
  metre : α
  arcsec : α
  ppm : α
  metre_per_year : α
  arcsec_per_year : α
  ppm_per_year : α
  year : α
deriving Inhabited

def cart_step {α : Type} [Num α] (sense : Gen.crs.CartSense) (earth : (Gen.crs.Earth α)) : String :=
  (let inverse := match sense with | Gen.crs.CartSense.Forward => "" | Gen.crs.CartSense.Inverse => "+inv "; "{inverse}+proj=cart {}")

def push_from_angular {α : Type} [Num α] (steps : (Array String)) (bound : (Gen.crs.Bound α)) : (Array String) := Id.run do
  let mut steps := steps
  match bound.horizontal with
  | Gen.crs.Horizontal.Geographic =>
    if (Num.abs bound.pm_deg) > (1.0e-12 : α) then
      steps := steps.push "+proj=longlat +pm={}"
    steps := steps.push "+proj=unitconvert +xy_in=rad +xy_out={}"
    if bound.swap = true then
      steps := (steps.push "+proj=axisswap +order=2,1")
  | Gen.crs.Horizontal.Projected definition =>
    steps := steps.push definition
    if bound.swap = true then
      steps := (steps.push "+proj=axisswap +order=2,1")
  | Gen.crs.Horizontal.Geocentric =>
    pure ()
  return steps

def push_to_angular {α : Type} [Num α] (steps : (Array String)) (bound : (Gen.crs.Bound α)) : (Array String) := Id.run do
  let mut steps := steps
  match bound.horizontal with
  | Gen.crs.Horizontal.Geographic =>
    if bound.swap = true then
      steps := (steps.push "+proj=axisswap +order=2,1")
    steps := steps.push "+proj=unitconvert +xy_in={} +xy_out=rad"
    if (Num.abs bound.pm_deg) > (1.0e-12 : α) then
      steps := steps.push "+inv +proj=longlat +pm={}"
  | Gen.crs.Horizontal.Projected definition =>
    if bound.swap = true then
      steps := (steps.push "+proj=axisswap +order=2,1")
    steps := steps.push "+inv {definition}"
  | Gen.crs.Horizontal.Geocentric =>
    pure ()
  return steps

def assemble {α : Type} [Num α] (src : (Gen.crs.Bound α)) (dst : (Gen.crs.Bound α)) (datum : (Option Gen.crs.DatumStep)) (vertical : (Option String)) : (Array String) := Id.run do
  let mut steps : (Array String) := #[]
  let src_geocentric := match src.horizontal with | Gen.crs.Horizontal.Geocentric => true | _ => false
  let dst_geocentric := match dst.horizontal with | Gen.crs.Horizontal.Geocentric => true | _ => false
  if ¬ (src_geocentric = true) then
    steps := Gen.crs.push_to_angular (α := α) steps src
  let helmert := match datum with | .some (Gen.crs.DatumStep.Helmert step) => some step | _ => none
  if ((helmert.isSome = true) ∨ (dst_geocentric = true)) ∨ (src_geocentric = true) then
    if ¬ (src_geocentric = true) then
      steps := steps.push ((Gen.crs.cart_step (α := α)) Gen.crs.CartSense.Forward src.earth)
    match helmert with
    | .some helmert =>
      steps := steps.push helmert
    | _ =>
      pure ()
    if ¬ (dst_geocentric = true) then
      steps := steps.push ((Gen.crs.cart_step (α := α)) Gen.crs.CartSense.Inverse dst.earth)
      match vertical with
      | .some vertical =>
        steps := steps.push vertical
      | _ =>
        pure ()
      steps := Gen.crs.push_from_angular (α := α) steps dst
  else
    match datum with
    | .some (Gen.crs.DatumStep.HorizontalGrid step) =>
      steps := steps.push step
    | _ =>
      pure ()
    match vertical with
    | .some vertical =>
      steps := steps.push vertical
    | _ =>
      pure ()
    steps := Gen.crs.push_from_angular (α := α) steps dst
  if steps.isEmpty = true then
    steps := steps.push "+proj=noop"
  return steps

def auth_rank {α : Type} [Num α] (auth : String) : Int :=
  match auth with | "EPSG" => (0 : Int) | "PROJ" => (1 : Int) | "ESRI" => (2 : Int) | _ => (3 : Int)

def authority_kept {α : Type} [Num α] (auth : String) (allowed : (Array String)) : (Option Int) := do
  if (allowed.any (fun (item : String) => decide (item = "any"))) = true then
    return (← some ((Gen.crs.auth_rank (α := α)) auth))
  let t'1 ← (allowed.findIdx? (fun (item : String) => decide (item = auth))).map Int.ofNat
  let index := t'1
  (if 0 ≤ index ∧ index ≤ (2 ^ 8 - 1) then Except.ok index else Except.error ()).toOption

def bridge_convention {α : Type} [Num α] (method : Int) : (Option String) :=
  match method with | 1031 | 9603 | 1035 => some "" | 1032 | 9607 | 1038 | 1056 | 1057 | 1066 => some "coordinate_frame" | 1033 | 9606 | 1037 | 1053 | 1054 | 1065 => some "position_vector" | _ => none

def datum_listed {α : Type} [Num α] (datums : (Array (String × String))) (auth : String) (code : String) : Bool :=
  datums.any (fun ((item_auth, item_code) : (String × String)) => (decide (item_auth = auth)) && (decide (item_code = code)))

def ellipsoid_clause {α : Type} [Num α] (earth : (Gen.crs.Earth α)) : String := Id.run do
  match earth.rf.filter (fun (rf : α) => decide (rf > (0.0 : α))) with
  | .some rf =>
    return "+a={} +rf={}"
  | _ =>
    match earth.b with
    | .some b =>
      return "+a={} +b={}"
    | _ =>
      return "+a={} +b={}"

def i64_to_f64 {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

def method_spec {α : Type} [Num α] (method : Int) : (Option Gen.crs.MethodSpec) := Id.run do
  let spec := fun proj (flags : (Array String)) sphere_radius => ({ proj := proj, flags := flags, sphere_radius := sphere_radius } : Gen.crs.MethodSpec)
  let mut t'1 : Gen.crs.MethodSpec := default
  match method with
  | 9807 | 1111 =>
    t'1 := spec "tmerc" #[] false
  | 9824 =>
    t'1 := spec "tmerczoned" #[] false
  | 9822 =>
    t'1 := spec "aea" #[] false
  | 9801 | 1102 | 9802 | 9803 | 1051 =>
    t'1 := spec "lcc" #[] false
  | 1125 | 9832 =>
    t'1 := spec "aeqd" #[] false
  | 9831 =>
    t'1 := spec "aeqd" #["guam"] false
  | 9827 =>
    t'1 := spec "bonne" #[] false
  | 9835 =>
    t'1 := spec "cea" #[] false
  | 9834 =>
    t'1 := spec "cea" #["R_A"] false
  | 9806 =>
    t'1 := spec "cass" #[] false
  | 9833 =>
    t'1 := spec "cass" #["hyperbolic"] false
  | 1119 =>
    t'1 := spec "eqdc" #[] false
  | 1028 | 1029 =>
    t'1 := spec "eqc" #[] false
  | 9812 =>
    t'1 := spec "omerc" #["no_uoff"] false
  | 9815 =>
    t'1 := spec "omerc" #[] false
  | 1041 =>
    t'1 := spec "krovak" #[] false
  | 1043 =>
    t'1 := spec "mod_krovak" #[] false
  | 9820 =>
    t'1 := spec "laea" #[] false
  | 1027 =>
    t'1 := spec "laea" #["R_A"] false
  | 9804 | 9805 =>
    t'1 := spec "merc" #[] false
  | 1024 =>
    t'1 := spec "merc" #[] true
  | 1026 =>
    t'1 := spec "merc" #["R_C"] false
  | 9811 =>
    t'1 := spec "nzmg" #[] false
  | 9809 =>
    t'1 := spec "sterea" #[] false
  | 9840 | 1130 =>
    t'1 := spec "ortho" #[] false
  | 9818 =>
    t'1 := spec "poly" #[] false
  | 9810 | 9829 =>
    t'1 := spec "stere" #[] false
  | 9813 =>
    t'1 := spec "labrd" #[] false
  | 9838 =>
    t'1 := spec "nsper" #[] false
  | 1052 =>
    t'1 := spec "col_urban" #[] false
  | 9836 =>
    t'1 := spec "topocentric" #[] false
  | _ =>
    return none
  return some t'1

def param_use {α : Type} [Num α] (method : Int) (param : Int) : Gen.crs.ParamUse := Id.run do
  if ((decide ((method = (1041 : Int)) ∨ (method = (1043 : Int)))) = true) ∧ ((decide ((param = (1036 : Int)) ∨ (param = (8818 : Int)) ∨ (param = (8819 : Int)))) = true) then
    return Gen.crs.ParamUse.Skip
  if (method = (9838 : Int)) ∧ (param = (8836 : Int)) then
    return Gen.crs.ParamUse.Skip
  if (method = (9827 : Int)) ∧ (param = (8801 : Int)) then
    return Gen.crs.ParamUse.Key "lat_1"
  if ((decide ((method = (9834 : Int)) ∨ (method = (9835 : Int)) ∨ (method = (1028 : Int)) ∨ (method = (1029 : Int)) ∨ (method = (9805 : Int)))) = true) ∧ (param = (8823 : Int)) then
    return Gen.crs.ParamUse.Key "lat_ts"
  if ((decide ((method = (9812 : Int)) ∨ (method = (9815 : Int)))) = true) ∧ (param = (8812 : Int)) then
    return Gen.crs.ParamUse.Key "lonc"
  if (method = (9813 : Int)) ∧ (param = (8813 : Int)) then
    return Gen.crs.ParamUse.Key "azi"
  if (method = (1051 : Int)) ∧ (param = (1038 : Int)) then
    return Gen.crs.ParamUse.Key "k_0"
  if (method = (9824 : Int)) ∧ (param = (8830 : Int)) then
    return Gen.crs.ParamUse.Key "lon_0"
  if (method = (9824 : Int)) ∧ (param = (8831 : Int)) then
    return Gen.crs.ParamUse.Key "width"
  match param with
  | 8801 | 8821 | 8811 | 8834 =>
    return Gen.crs.ParamUse.Key "lat_0"
  | 8802 | 8822 | 8812 | 8833 | 8835 =>
    return Gen.crs.ParamUse.Key "lon_0"
  | 8805 | 8815 =>
    return Gen.crs.ParamUse.Key "k_0"
  | 8806 | 8826 | 8816 =>
    return Gen.crs.ParamUse.Key "x_0"
  | 8807 | 8827 | 8817 =>
    return Gen.crs.ParamUse.Key "y_0"
  | 8823 =>
    return Gen.crs.ParamUse.Key "lat_1"
  | 8824 =>
    return Gen.crs.ParamUse.Key "lat_2"
  | 8813 =>
    return Gen.crs.ParamUse.Key "alpha"
  | 8814 =>
    return Gen.crs.ParamUse.Key "gamma"
  | 8832 =>
    return Gen.crs.ParamUse.Key "lat_ts"
  | 8840 =>
    return Gen.crs.ParamUse.Key "h"
  | 1039 =>
    return Gen.crs.ParamUse.Key "h_0"
  | 8837 =>
    return Gen.crs.ParamUse.Key "X_0"
  | 8838 =>
    return Gen.crs.ParamUse.Key "Y_0"
  | 8839 =>
    return Gen.crs.ParamUse.Key "Z_0"
  | _ =>
    return Gen.crs.ParamUse.Reject

def push_num {α : Type} [Num α] (parts : (Array String)) (key : String) (value : α) : (Array String) := Id.run do
  let mut parts := parts
  if ¬ Num.eq value (0.0 : α) then
    parts := parts.push "+{key}={}"
  return parts

def real_to_i64 {α : Type} [Num α] (value : α) : Int :=
  Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) value

def same_datum {α : Type} [Num α] (left : (Gen.crs.Earth α)) (right : (Gen.crs.Earth α)) : Bool :=
  ((!(left.datum_code.isEmpty)) && (decide (left.datum_auth = right.datum_auth))) && (decide (left.datum_code = right.datum_code))

def sexagesimal_to_degrees {α : Type} [Num α] (value : α) : (Except String α) := do
  let sign := if (Num.isSignNegative value) = true then (-1.0 : α) else (1.0 : α)
  let value := Num.abs value
  let degrees := Num.floor value
  let minute_scaled := (value - degrees) * (100.0 : α)
  let minutes := Num.floor (minute_scaled + (1.0e-8 : α))
  let mut seconds := (minute_scaled - minutes) * (100.0 : α)
  if seconds < (0.0 : α) then
    seconds := (0.0 : α)
  if (minutes ≥ (60.0 : α)) ∨ (seconds ≥ ((60.0 : α) + (1.0e-4 : α))) then
    throw "sexagesimal value {value} is not a DMS angle"
  return sign * ((degrees + (minutes / (60.0 : α))) + (seconds / (3600.0 : α)))

def to_metres {α : Type} [Num α] (value : α) (conv : (Option α)) : (Except String α) := do
  let t'1 ← Rs.okOr conv "length unit has no conversion factor"
  let factor := t'1
  return value * factor

def to_scale {α : Type} [Num α] (value : α) (conv : (Option α)) : (Except String α) :=
  (let factor := conv.getD (1.0 : α); if (Num.abs (factor - (1.0 : α))) < (1.0e-12 : α) then (.ok value) else (.ok (value * factor)))

end Gen.crs

end ProjModel

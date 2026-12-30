-- Written by formal/extract from src/crs.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.crs.bare {α : Type} [Num α] (word : String) : String :=
  (Rs.stripPrefix word (Rs.pChar '+')).getD word

@[nospecialize] def Gen.crs.chomp_init_line {α : Type} [Num α] (line : String) : String :=
  (let line'1 := (Rs.getO (Rs.split line (Rs.pChar '#')) 0).getD default; Rs.trimMatches line'1 (Rs.pFn (fun (ch : Char) => (Rs.isWs ch) || (decide (ch = ';')))))

@[nospecialize] def Gen.crs.is_dictionary_spec {α : Type} [Num α] (spec : String) : Bool :=
  (let lower := Rs.lower spec; (((Rs.contains spec (Rs.pChar ':')) && (!(Rs.startsWith lower (Rs.pStr "epsg:")))) && (!(Rs.startsWith lower (Rs.pStr "ignf:")))) && (!(Rs.startsWith lower (Rs.pStr "nad27:"))))

@[nospecialize] def Gen.crs.dictionary_spec {α : Type} [Num α] (word : String) : (Option String) :=
  (Rs.stripPrefix ((Gen.crs.bare (α := α)) word) (Rs.pStr "init=")).filter (fun (spec : String) => (Gen.crs.is_dictionary_spec (α := α)) spec)

@[nospecialize] def Gen.crs.is_inverted {α : Type} [Num α] (words : (Array String)) : Bool :=
  decide ((Int.tmod (Int.ofNat (words.filter (fun (word : String) => decide (((Gen.crs.bare (α := α)) word) = "inv"))).size) (2 : Int)) = (1 : Int))

@[nospecialize] def Gen.crs.split_steps {α : Type} [Num α] (words : (Array String)) : (Array (Array String)) := Id.run do
  let mut groups : (Array (Array String)) := #[]
  let mut group : (Array String) := #[]
  for word in words do
    if ((Gen.crs.bare (α := α)) word) = "step" then
      groups := groups.push group
      group := #[]
    else
      group := group.push word
  groups := groups.push group
  return groups

@[nospecialize] def Gen.crs.inlined_steps {α : Type} [Num α] (section' : (Array String)) (own : (Array String)) (header : (Array String)) : (Array String) := Id.run do
  let words := section'.map (fun (x__ : String) => x__)
  let groups := (Gen.crs.split_steps (α := α)) words
  let backwards := decide (((Gen.crs.is_inverted (α := α)) own) ≠ ((Gen.crs.is_inverted (α := α)) (Rs.idx groups (0 : Int))))
  let shared := ((own ++ (Rs.idx groups (0 : Int))) ++ header).filter (fun (word : String) => !(match (Gen.crs.bare (α := α)) word with | "inv" | "proj=pipeline" => true | _ => false))
  let mut steps := Rs.slice groups (1 : Int) (Int.ofNat groups.size)
  if backwards = true then
    steps := steps.reverse
  let mut out : (Array String) := #[]
  for words'1 in steps do
    out := out.push "+step"
    if ((Gen.crs.is_inverted (α := α)) words'1) ≠ backwards then
      out := out.push "+inv"
    for word in words'1.filter (fun (word : String) => decide (((Gen.crs.bare (α := α)) word) ≠ "inv")) do
      out := out.push word
    out := out ++ (shared.map (fun (word : String) => word))
  return out

inductive Gen.crs.LoadedKind where
  | Geographic
  | Geocentric
  | Projected
deriving Inhabited, Repr, DecidableEq
def Gen.crs.LoadedKind.toIdx : Gen.crs.LoadedKind → Int
  | .Geographic => 0
  | .Geocentric => 1
  | .Projected => 2

structure Gen.crs.Loaded (α : Type) where
  kind : Gen.crs.LoadedKind
  definition : String
  datum_auth : String
  datum_code : String
  a : α
  rf : (Option α)
  b : (Option α)
deriving Inhabited

@[nospecialize] def Gen.crs.format_f64 {α : Type} [Num α] (value : α) : String := Id.run do
  let mut text := Num.fixed 15 value
  match Rs.find text (Rs.pChar '.') with
  | some dot =>
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Rs.endsWith text (Rs.pChar '0')) = true) ∧ ((Rs.slen text) > (dot + (2 : Int)))) then break
      let t'1 := (Rs.chars text).back?
      text := String.ofList text.toList.dropLast
  | _ =>
    pure ()
  return text

structure Gen.crs.Earth (α : Type) where
  a : α
  rf : (Option α)
  b : (Option α)
  datum_auth : String
  datum_code : String
deriving Inhabited

@[nospecialize] def Gen.crs.i64_to_f64 {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

@[nospecialize] def Gen.crs.ellipsoid_clause {α : Type} [Num α] (earth : (Gen.crs.Earth α)) : String :=
  match earth.rf.filter (fun (rf : α) => decide (rf > (0.0 : α))) with | some rf => "+a=" ++ ((Gen.crs.format_f64 (α := α)) earth.a) ++ " +rf=" ++ ((Gen.crs.format_f64 (α := α)) rf) | _ => (match earth.b with | some b => "+a=" ++ ((Gen.crs.format_f64 (α := α)) earth.a) ++ " +b=" ++ ((Gen.crs.format_f64 (α := α)) b) | _ => "+a=" ++ ((Gen.crs.format_f64 (α := α)) earth.a) ++ " +b=" ++ ((Gen.crs.format_f64 (α := α)) earth.a))

inductive Gen.crs.ParamUse where
  | Key (f0 : String)
  | Skip
  | Reject
deriving Inhabited, Repr, DecidableEq

structure Gen.crs.RawParam (α : Type) where
  code : Int
  value : α
  unit_type : String
  conv : (Option α)
  unit_name : String
deriving Inhabited

@[nospecialize] def Gen.crs.real_to_i64 {α : Type} [Num α] (value : α) : Int :=
  Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) value

structure Gen.crs.MethodSpec where
  proj : String
  flags : (Array String)
  sphere_radius : Bool
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.crs.method_spec {α : Type} [Num α] (method : Int) : (Option Gen.crs.MethodSpec) := Id.run do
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
    t'1 := spec "nsper" #["ellipsoidal"] false
  | 1052 =>
    t'1 := spec "col_urban" #[] false
  | 9836 =>
    t'1 := spec "topocentric" #[] false
  | _ =>
    return none
  return some t'1

@[nospecialize] def Gen.crs.sexagesimal_to_degrees {α : Type} [Num α] (value : α) : (Except String α) := do
  let sign := if (Num.isSignNegative value) = true then (-1.0 : α) else (1.0 : α)
  let value'1 := Num.abs value
  let degrees := Num.floor value'1
  let minute_scaled := (value'1 - degrees) * (100.0 : α)
  let minutes := Num.floor (minute_scaled + (1.0e-8 : α))
  let mut seconds := (minute_scaled - minutes) * (100.0 : α)
  if seconds < (0.0 : α) then
    seconds := (0.0 : α)
  if (minutes ≥ (60.0 : α)) ∨ (seconds ≥ ((60.0 : α) + (1.0e-4 : α))) then
    throw ("sexagesimal value " ++ (Num.disp value'1) ++ " is not a DMS angle")
  return sign * ((degrees + (minutes / (60.0 : α))) + (seconds / (3600.0 : α)))

@[nospecialize] def Gen.crs.to_degrees {α : Type} [Num α] (value : α) (conv : (Option α)) (name : String) : (Except String α) := do
  if (conv.isNone = true) ∨ ((Rs.contains (Rs.lower name) (Rs.pStr "sexagesimal")) = true) then
    return (← (Gen.crs.sexagesimal_to_degrees (α := α)) value)
  let conv'1 := conv.getD (1.0 : α)
  if (Num.abs (conv'1 - ((Num.pi : α) / (180.0 : α)))) < (1.0e-12 : α) then
    return value
  return Rs.toDegrees (value * conv'1)

@[nospecialize] def Gen.crs.to_metres {α : Type} [Num α] (value : α) (conv : (Option α)) : (Except String α) := do
  let t'1 ← Rs.okOr conv "length unit has no conversion factor"
  let factor := t'1
  return value * factor

@[nospecialize] def Gen.crs.to_scale {α : Type} [Num α] (value : α) (conv : (Option α)) : (Except String α) :=
  (let factor := conv.getD (1.0 : α); if (Num.abs (factor - (1.0 : α))) < (1.0e-12 : α) then (.ok value) else (.ok (value * factor)))

@[nospecialize] def Gen.crs.param_number {α : Type} [Num α] (param : (Gen.crs.RawParam α)) (u_key : String) : (Except String α) :=
  match param.unit_type with | "angle" => (Gen.crs.to_degrees (α := α)) param.value param.conv param.unit_name | "length" => (Gen.crs.to_metres (α := α)) param.value param.conv | "scale" => (Gen.crs.to_scale (α := α)) param.value param.conv | "" => .ok param.value | other => .error ("parameter unit type `" ++ other ++ "` is not built")

@[nospecialize] def Gen.crs.param_use {α : Type} [Num α] (method : Int) (param : Int) : Gen.crs.ParamUse := Id.run do
  if ((decide ((method = (1041 : Int)) ∨ (method = (1043 : Int)))) = true) ∧ ((decide ((param = (1036 : Int)) ∨ (param = (8818 : Int)) ∨ (param = (8819 : Int)))) = true) then
    return Gen.crs.ParamUse.Skip
  if (method = (9838 : Int)) ∧ (param = (8836 : Int)) then
    return Gen.crs.ParamUse.Key "h_0"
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

inductive Gen.crs.AngleUnit where
  | Degree
  | Grad
deriving Inhabited, Repr, DecidableEq
def Gen.crs.AngleUnit.toIdx : Gen.crs.AngleUnit → Int
  | .Degree => 0
  | .Grad => 1

@[nospecialize] def Gen.crs.AngleUnit.proj {α : Type} [Num α] (self : Gen.crs.AngleUnit) : String :=
  match self with | Gen.crs.AngleUnit.Degree => "deg" | Gen.crs.AngleUnit.Grad => "grad"

inductive Gen.crs.AxisKind where
  | Lat
  | Lon
  | East
  | North
  | Up
  | X
  | Y
  | Z
deriving Inhabited, Repr, DecidableEq
def Gen.crs.AxisKind.toIdx : Gen.crs.AxisKind → Int
  | .Lat => 0
  | .Lon => 1
  | .East => 2
  | .North => 3
  | .Up => 4
  | .X => 5
  | .Y => 6
  | .Z => 7

structure Gen.crs.Blocker (α : Type) where
  grid : Bool
  accuracy : α
deriving Inhabited

inductive Gen.crs.Height where
  | None
  | Ellipsoidal
  | Vertical (auth : String) (code : String)
deriving Inhabited, Repr, DecidableEq

inductive Gen.crs.Horizontal where
  | Geographic
  | Projected (f0 : String)
  | Geocentric
deriving Inhabited, Repr, DecidableEq

structure Gen.crs.Bound (α : Type) where
  horizontal : Gen.crs.Horizontal
  swap : Bool
  earth : (Gen.crs.Earth α)
  height : Gen.crs.Height
  pm_deg : α
  angle : Gen.crs.AngleUnit
deriving Inhabited

inductive Gen.crs.CartSense where
  | Forward
  | Inverse
deriving Inhabited, Repr, DecidableEq
def Gen.crs.CartSense.toIdx : Gen.crs.CartSense → Int
  | .Forward => 0
  | .Inverse => 1

inductive Gen.crs.DatumStep where
  | Helmert (f0 : String)
  | HorizontalGrid (f0 : String)
deriving Inhabited, Repr, DecidableEq

structure Gen.crs.DatumChoice (α : Type) where
  accuracy : α
  rank : Int
  step : Gen.crs.DatumStep
deriving Inhabited

structure Gen.crs.HelmertCandidate (α : Type) where
  accuracy : α
  rank : Int
  step : String
deriving Inhabited

structure Gen.crs.HelmertRaw (α : Type) where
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

inductive Gen.crs.Plane where
  | Geographic
  | Projected
  | Geocentric
deriving Inhabited, Repr, DecidableEq
def Gen.crs.Plane.toIdx : Gen.crs.Plane → Int
  | .Geographic => 0
  | .Projected => 1
  | .Geocentric => 2

structure Gen.crs.TimeShift (α : Type) where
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

@[nospecialize] def Gen.crs.push_num {α : Type} [Num α] (parts : (Array String)) (key : String) (value : α) : (Array String) := Id.run do
  let mut parts := parts
  if ¬ Num.eq value (0.0 : α) then
    parts := parts.push ("+" ++ key ++ "=" ++ ((Gen.crs.format_f64 (α := α)) value))
  return parts

@[nospecialize] def Gen.crs.TimeShift.step {α : Type} [Num α] (self : (Gen.crs.TimeShift α)) : String := Id.run do
  let mut parts : (Array String) := #[]
  if ¬ (self.forward = true) then
    parts := parts.push "+inv"
  parts := parts.push "+proj=helmert"
  let t'2 := Gen.crs.push_num (α := α) parts "x" self.x
  parts := t'2
  let t'4 := Gen.crs.push_num (α := α) parts "y" self.y
  parts := t'4
  let t'6 := Gen.crs.push_num (α := α) parts "z" self.z
  parts := t'6
  let t'8 := Gen.crs.push_num (α := α) parts "rx" self.rx
  parts := t'8
  let t'10 := Gen.crs.push_num (α := α) parts "ry" self.ry
  parts := t'10
  let t'12 := Gen.crs.push_num (α := α) parts "rz" self.rz
  parts := t'12
  let t'14 := Gen.crs.push_num (α := α) parts "s" self.scale
  parts := t'14
  if self.rated = true then
    let t'16 := Gen.crs.push_num (α := α) parts "dx" self.dx
    parts := t'16
    let t'18 := Gen.crs.push_num (α := α) parts "dy" self.dy
    parts := t'18
    let t'20 := Gen.crs.push_num (α := α) parts "dz" self.dz
    parts := t'20
    let t'22 := Gen.crs.push_num (α := α) parts "drx" self.drx
    parts := t'22
    let t'24 := Gen.crs.push_num (α := α) parts "dry" self.dry
    parts := t'24
    let t'26 := Gen.crs.push_num (α := α) parts "drz" self.drz
    parts := t'26
    let t'28 := Gen.crs.push_num (α := α) parts "ds" self.ds
    parts := t'28
    parts := parts.push ("+t_epoch=" ++ ((Gen.crs.format_f64 (α := α)) self.epoch))
  let spin := (((((decide (¬ Num.eq self.rx (0.0 : α))) || (decide (¬ Num.eq self.ry (0.0 : α)))) || (decide (¬ Num.eq self.rz (0.0 : α)))) || (decide (¬ Num.eq self.drx (0.0 : α)))) || (decide (¬ Num.eq self.dry (0.0 : α)))) || (decide (¬ Num.eq self.drz (0.0 : α)))
  if (spin = true) ∧ (¬ (self.convention.isEmpty = true)) then
    parts := parts.push ("+convention=" ++ self.convention)
  return Rs.join parts " "

structure Gen.crs.UnitFactors (α : Type) where
  metre : α
  arcsec : α
  ppm : α
  metre_per_year : α
  arcsec_per_year : α
  ppm_per_year : α
  year : α
deriving Inhabited

@[nospecialize] def Gen.crs.auth_rank {α : Type} [Num α] (auth : String) : Int :=
  match auth with | "EPSG" => (0 : Int) | "PROJ" => (1 : Int) | "ESRI" => (2 : Int) | _ => (3 : Int)

@[nospecialize] def Gen.crs.authority_kept {α : Type} [Num α] (auth : String) (allowed : (Array String)) : (Option Int) := do
  if (allowed.any (fun (item : String) => decide (item = "any"))) = true then
    return (← some ((Gen.crs.auth_rank (α := α)) auth))
  let t'1 ← (allowed.findIdx? (fun (item : String) => decide (item = auth))).map Int.ofNat
  let index := t'1
  (if 0 ≤ index ∧ index ≤ (2 ^ 8 - 1) then Except.ok index else Except.error ()).toOption

@[nospecialize] def Gen.crs.datum_predicate {α : Type} [Num α] (alias : String) (datums : (Array (String × String))) (binds : (Array String)) : (String × (Array String)) := Id.run do
  let mut binds := binds
  let mut parts : (Array String) := #[]
  for (auth, code) in datums do
    let auth_slot := (Int.ofNat binds.size) + (1 : Int)
    binds := binds.push auth
    let code_slot := (Int.ofNat binds.size) + (1 : Int)
    binds := binds.push code
    parts := parts.push ("(" ++ alias ++ ".datum_auth_name = ?" ++ (toString auth_slot) ++ " AND " ++ alias ++ ".datum_code = ?" ++ (toString code_slot) ++ ")")
  if parts.isEmpty = true then
    return ("0", binds)
  return (Rs.join parts " OR ", binds)

@[nospecialize] def Gen.crs.safe_ident {α : Type} [Num α] (name : String) : Bool :=
  (!name.isEmpty) && ((Rs.bytes name).all (fun (byte : Int) => (Rs.isAlnum byte) || (decide (byte = (95 : Int)))))

@[nospecialize] def Gen.crs.cart_step {α : Type} [Num α] (sense : Gen.crs.CartSense) (earth : (Gen.crs.Earth α)) : String :=
  (let inverse := match sense with | Gen.crs.CartSense.Forward => "" | Gen.crs.CartSense.Inverse => "+inv "; inverse ++ "+proj=cart " ++ ((Gen.crs.ellipsoid_clause (α := α)) earth))

@[nospecialize] def Gen.crs.push_from_angular {α : Type} [Num α] (steps : (Array String)) (bound : (Gen.crs.Bound α)) : (Array String) := Id.run do
  let mut steps := steps
  match bound.horizontal with
  | Gen.crs.Horizontal.Geographic =>
    if (Num.abs bound.pm_deg) > (1.0e-12 : α) then
      steps := steps.push ("+proj=longlat +pm=" ++ ((Gen.crs.format_f64 (α := α)) bound.pm_deg))
    steps := steps.push ("+proj=unitconvert +xy_in=rad +xy_out=" ++ (Gen.crs.AngleUnit.proj (α := α) bound.angle))
    if bound.swap = true then
      steps := steps.push "+proj=axisswap +order=2,1"
  | Gen.crs.Horizontal.Projected definition =>
    steps := steps.push definition
    if bound.swap = true then
      steps := steps.push "+proj=axisswap +order=2,1"
  | Gen.crs.Horizontal.Geocentric =>
    pure ()
  return steps

@[nospecialize] def Gen.crs.push_to_angular {α : Type} [Num α] (steps : (Array String)) (bound : (Gen.crs.Bound α)) : (Array String) := Id.run do
  let mut steps := steps
  match bound.horizontal with
  | Gen.crs.Horizontal.Geographic =>
    if bound.swap = true then
      steps := steps.push "+proj=axisswap +order=2,1"
    steps := steps.push ("+proj=unitconvert +xy_in=" ++ (Gen.crs.AngleUnit.proj (α := α) bound.angle) ++ " +xy_out=rad")
    if (Num.abs bound.pm_deg) > (1.0e-12 : α) then
      steps := steps.push ("+inv +proj=longlat +pm=" ++ ((Gen.crs.format_f64 (α := α)) bound.pm_deg))
  | Gen.crs.Horizontal.Projected definition =>
    if bound.swap = true then
      steps := steps.push "+proj=axisswap +order=2,1"
    steps := steps.push ("+inv " ++ definition)
  | Gen.crs.Horizontal.Geocentric =>
    pure ()
  return steps

@[nospecialize] def Gen.crs.assemble {α : Type} [Num α] (src : (Gen.crs.Bound α)) (dst : (Gen.crs.Bound α)) (datum : (Option Gen.crs.DatumStep)) (vertical : (Option String)) : (Array String) := Id.run do
  let mut steps : (Array String) := #[]
  let src_geocentric := match src.horizontal with | Gen.crs.Horizontal.Geocentric => true | _ => false
  let dst_geocentric := match dst.horizontal with | Gen.crs.Horizontal.Geocentric => true | _ => false
  if ¬ (src_geocentric = true) then
    let t'2 := Gen.crs.push_to_angular (α := α) steps src
    steps := t'2
  let helmert := match datum with | some (Gen.crs.DatumStep.Helmert step) => some step | _ => none
  if ((helmert.isSome = true) ∨ (dst_geocentric = true)) ∨ (src_geocentric = true) then
    if ¬ (src_geocentric = true) then
      steps := steps.push ((Gen.crs.cart_step (α := α)) Gen.crs.CartSense.Forward src.earth)
    match helmert with
    | some helmert'3 =>
      steps := steps.push helmert'3
    | _ =>
      pure ()
    if ¬ (dst_geocentric = true) then
      steps := steps.push ((Gen.crs.cart_step (α := α)) Gen.crs.CartSense.Inverse dst.earth)
      match vertical with
      | some vertical'6 =>
        steps := steps.push vertical'6
      | _ =>
        pure ()
      let t'10 := Gen.crs.push_from_angular (α := α) steps dst
      steps := t'10
  else
    match datum with
    | some (Gen.crs.DatumStep.HorizontalGrid step) =>
      steps := steps.push step
    | _ =>
      pure ()
    match vertical with
    | some vertical'13 =>
      steps := steps.push vertical'13
    | _ =>
      pure ()
    let t'17 := Gen.crs.push_from_angular (α := α) steps dst
    steps := t'17
  if steps.isEmpty = true then
    steps := steps.push "+proj=noop"
  return steps

@[nospecialize] def Gen.crs.authority_code {α : Type} [Num α] (text : String) : (Option Int) := do
  let t'1 ← Rs.splitOnce text (Rs.pChar ':')
  let (authority, code) := t'1
  if ¬ ((Rs.eqIgnoreCase authority "EPSG") = true) then
    return (← none)
  (Rs.parseInt 0 (2 ^ 32 - 1) code).toOption

@[nospecialize] def Gen.crs.classify_axis {α : Type} [Num α] (name : String) (orientation : String) : (Option Gen.crs.AxisKind) :=
  (let name'1 := Rs.lower name; let orientation'2 := Rs.lower orientation; if (Rs.contains name'1 (Rs.pStr "latitude")) = true then (some Gen.crs.AxisKind.Lat) else (if (Rs.contains name'1 (Rs.pStr "longitude")) = true then (some Gen.crs.AxisKind.Lon) else (if ((Rs.contains name'1 (Rs.pStr "northing")) = true) ∨ (orientation'2 = "north") then (some Gen.crs.AxisKind.North) else (if ((Rs.contains name'1 (Rs.pStr "easting")) = true) ∨ (orientation'2 = "east") then (some Gen.crs.AxisKind.East) else (if ((Rs.contains name'1 (Rs.pStr "height")) = true) ∨ (orientation'2 = "up") then (some Gen.crs.AxisKind.Up) else (if (orientation'2 = "geocentricx") ∨ ((Rs.contains name'1 (Rs.pStr "geocentric x")) = true) then (some Gen.crs.AxisKind.X) else (if (orientation'2 = "geocentricy") ∨ ((Rs.contains name'1 (Rs.pStr "geocentric y")) = true) then (some Gen.crs.AxisKind.Y) else (if (orientation'2 = "geocentricz") ∨ ((Rs.contains name'1 (Rs.pStr "geocentric z")) = true) then (some Gen.crs.AxisKind.Z) else none))))))))

@[nospecialize] def Gen.crs.grid_method {α : Type} [Num α] (name : String) : Bool :=
  (let folded := Rs.lower name; ((Rs.contains folded (Rs.pStr "grid")) || (Rs.contains folded (Rs.pStr "deformation"))) || (Rs.contains folded (Rs.pStr "tinshift")))

@[nospecialize] def Gen.crs.bridge_convention {α : Type} [Num α] (method : Int) : (Option String) :=
  match method with | 1031 | 9603 | 1035 => some "" | 1032 | 9607 | 1038 | 1056 | 1057 | 1066 => some "coordinate_frame" | 1033 | 9606 | 1037 | 1053 | 1054 | 1065 => some "position_vector" | _ => none

@[nospecialize] def Gen.crs.is_ellipsoid_key {α : Type} [Num α] (bare : String) : Bool :=
  (let key := (Rs.getO (Rs.split bare (Rs.pChar '=')) 0).getD default; match key with | "ellps" | "datum" | "a" | "b" | "rf" | "f" | "es" | "e" | "R" => true | _ => false)

@[nospecialize] def Gen.crs.is_topocentric_crs {α : Type} [Num α] (definition : String) : Bool :=
  (let tokens := (Rs.words definition).map (fun (token : String) => Rs.trimStartMatches token (Rs.pChar '+')); (tokens.contains "proj=topocentric") && (tokens.contains "type=crs"))

@[nospecialize] def Gen.crs.datum_listed {α : Type} [Num α] (datums : (Array (String × String))) (auth : String) (code : String) : Bool :=
  datums.any (fun ((item_auth, item_code) : (String × String)) => (decide (item_auth = auth)) && (decide (item_code = code)))

@[nospecialize] def Gen.crs.pipeline_string {α : Type} [Num α] (earth : (Gen.crs.Earth α)) (steps : (Array String)) : String := Id.run do
  let mut text := "+proj=pipeline " ++ ((Gen.crs.ellipsoid_clause (α := α)) earth)
  for step in steps do
    text := text ++ " +step "
    text := text ++ step
  return text

@[nospecialize] def Gen.crs.same_datum {α : Type} [Num α] (left : (Gen.crs.Earth α)) (right : (Gen.crs.Earth α)) : Bool :=
  ((!left.datum_code.isEmpty) && (decide (left.datum_auth = right.datum_auth))) && (decide (left.datum_code = right.datum_code))

@[nospecialize] def Gen.crs.name_first {α : Type} [Num α] (name : String) (other : String) : Bool :=
  (decide ((Rs.slen name) < (Rs.slen other))) || ((decide ((Rs.slen name) = (Rs.slen other))) && (decide (name > other)))

end ProjModel

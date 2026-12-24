-- Written by formal/extract from src/crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.crs.chomp_init_line {α : Type} [Num α] (line : String) : String :=
  (let line'1 := (Rs.getO (Rs.split line (Rs.pChar '#')) 0).getD default; Rs.trimMatches line'1 (Rs.pFn (fun (ch : Char) => (Rs.isWs ch) || (decide (ch = ';')))))

def Gen.crs.is_dictionary_spec {α : Type} [Num α] (spec : String) : Bool :=
  (let lower := Rs.lower spec; (((Rs.contains spec (Rs.pChar ':')) && (!(Rs.startsWith lower (Rs.pStr "epsg:")))) && (!(Rs.startsWith lower (Rs.pStr "ignf:")))) && (!(Rs.startsWith lower (Rs.pStr "nad27:"))))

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

opaque Gen.crs.load_crs {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : Int) : (Except Gen.outside.SqlError (Gen.crs.Loaded α))

inductive Gen.crs.AngleUnit where
  | Degree
  | Grad
deriving Inhabited, Repr, DecidableEq
def Gen.crs.AngleUnit.toIdx : Gen.crs.AngleUnit → Int
  | .Degree => 0
  | .Grad => 1

def Gen.crs.AngleUnit.proj {α : Type} [Num α] (self : Gen.crs.AngleUnit) : String :=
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

structure Gen.crs.Earth (α : Type) where
  a : α
  rf : (Option α)
  b : (Option α)
  datum_auth : String
  datum_code : String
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

structure Gen.crs.MethodSpec where
  proj : String
  flags : (Array String)
  sphere_radius : Bool
deriving Inhabited, Repr, DecidableEq

inductive Gen.crs.ParamUse where
  | Key (f0 : String)
  | Skip
  | Reject
deriving Inhabited, Repr, DecidableEq

inductive Gen.crs.Plane where
  | Geographic
  | Projected
  | Geocentric
deriving Inhabited, Repr, DecidableEq
def Gen.crs.Plane.toIdx : Gen.crs.Plane → Int
  | .Geographic => 0
  | .Projected => 1
  | .Geocentric => 2

structure Gen.crs.RawParam (α : Type) where
  code : Int
  value : α
  unit_type : String
  conv : (Option α)
  unit_name : String
deriving Inhabited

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

def Gen.crs.format_f64 {α : Type} [Num α] (value : α) : String := Id.run do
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

def Gen.crs.push_num {α : Type} [Num α] (parts : (Array String)) (key : String) (value : α) : (Array String) := Id.run do
  let mut parts := parts
  if ¬ Num.eq value (0.0 : α) then
    parts := parts.push ("+" ++ key ++ "=" ++ ((Gen.crs.format_f64 (α := α)) value))
  return parts

def Gen.crs.TimeShift.step {α : Type} [Num α] (self : (Gen.crs.TimeShift α)) : String := Id.run do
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

opaque Gen.crs.accuracy_rows {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : (Array (String × String))) (a2 : (Array (String × String))) (a3 : (Array String)) (a4 : String) (a5 : String) : (Except Gen.outside.SqlError (Array (Gen.crs.Blocker α)))

def Gen.crs.column_text_opt {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option String)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) row index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Integer value =>
    return some (toString value)
  | Gen.outside.ValueRef.Real value =>
    return some ((Gen.crs.format_f64 (α := α)) value)
  | Gen.outside.ValueRef.Text bytes =>
    return some (Rs.fromUtf8Lossy bytes)
  | Gen.outside.ValueRef.Blob _ =>
    return none

def Gen.crs.column_text {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError String) := do
  let t'1 ← (Gen.crs.column_text_opt (α := α)) row index
  Rs.okOr t'1 (Gen.outside.SqlError.InvalidColumnType index "null" Gen.outside.Type'.Null)

def Gen.crs.allowed_authorities {α : Type} [Num α] (connection : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError (Array String)) := do
  let t'1 ← Gen.outside.optional (α := α) (Gen.outside.Connection.query_row (α := α) connection "SELECT allowed_authorities FROM authority_to_authority_preference\n             WHERE source_auth_name = 'EPSG' AND target_auth_name = 'EPSG'" #[] (fun (row : (Gen.outside.Row α)) => (Gen.crs.column_text (α := α)) row (0 : Int)) : (Except Gen.outside.SqlError String))
  let text := t'1
  return (Option.map (fun (item : String) => ((Rs.split item (Rs.pChar ',')).map (fun (part : String) => Rs.trim part)).filter (fun (part : String) => !part.isEmpty)) text).getD #["any"]

opaque Gen.crs.angular_unit {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : Int) : (Except Gen.outside.SqlError Gen.crs.AngleUnit)

def Gen.crs.ellipsoid_clause {α : Type} [Num α] (earth : (Gen.crs.Earth α)) : String :=
  match earth.rf.filter (fun (rf : α) => decide (rf > (0.0 : α))) with | some rf => "+a=" ++ ((Gen.crs.format_f64 (α := α)) earth.a) ++ " +rf=" ++ ((Gen.crs.format_f64 (α := α)) rf) | _ => (match earth.b with | some b => "+a=" ++ ((Gen.crs.format_f64 (α := α)) earth.a) ++ " +b=" ++ ((Gen.crs.format_f64 (α := α)) b) | _ => "+a=" ++ ((Gen.crs.format_f64 (α := α)) earth.a) ++ " +b=" ++ ((Gen.crs.format_f64 (α := α)) earth.a))

def Gen.crs.cart_step {α : Type} [Num α] (sense : Gen.crs.CartSense) (earth : (Gen.crs.Earth α)) : String :=
  (let inverse := match sense with | Gen.crs.CartSense.Forward => "" | Gen.crs.CartSense.Inverse => "+inv "; inverse ++ "+proj=cart " ++ ((Gen.crs.ellipsoid_clause (α := α)) earth))

def Gen.crs.push_from_angular {α : Type} [Num α] (steps : (Array String)) (bound : (Gen.crs.Bound α)) : (Array String) := Id.run do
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

def Gen.crs.push_to_angular {α : Type} [Num α] (steps : (Array String)) (bound : (Gen.crs.Bound α)) : (Array String) := Id.run do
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

def Gen.crs.assemble {α : Type} [Num α] (src : (Gen.crs.Bound α)) (dst : (Gen.crs.Bound α)) (datum : (Option Gen.crs.DatumStep)) (vertical : (Option String)) : (Array String) := Id.run do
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

def Gen.crs.auth_rank {α : Type} [Num α] (auth : String) : Int :=
  match auth with | "EPSG" => (0 : Int) | "PROJ" => (1 : Int) | "ESRI" => (2 : Int) | _ => (3 : Int)

def Gen.crs.authority_code {α : Type} [Num α] (text : String) : (Option Int) := do
  let t'1 ← Rs.splitOnce text (Rs.pChar ':')
  let (authority, code) := t'1
  if ¬ ((Rs.eqIgnoreCase authority "EPSG") = true) then
    return (← none)
  (Rs.parseInt 0 (2 ^ 32 - 1) code).toOption

def Gen.crs.authority_kept {α : Type} [Num α] (auth : String) (allowed : (Array String)) : (Option Int) := do
  if (allowed.any (fun (item : String) => decide (item = "any"))) = true then
    return (← some ((Gen.crs.auth_rank (α := α)) auth))
  let t'1 ← (allowed.findIdx? (fun (item : String) => decide (item = auth))).map Int.ofNat
  let index := t'1
  (if 0 ≤ index ∧ index ≤ (2 ^ 8 - 1) then Except.ok index else Except.error ()).toOption

opaque Gen.crs.axes_of {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : String) (a2 : String) : (Except Gen.outside.SqlError (Array Gen.crs.AxisKind))

def Gen.crs.unsupported {α : Type} [Num α] (message : String) : Gen.outside.SqlError :=
  Gen.outside.SqlError.ToSqlConversionFailure (Gen.outside.IoError.to_string (α := α) ((Gen.outside.IoError.other (α := α)) message))

def Gen.crs.axis_swap {α : Type} [Num α] (axes : (Array Gen.crs.AxisKind)) (plane : Gen.crs.Plane) : (Except Gen.outside.SqlError Bool) := do
  let mut t'1 : Bool := default
  match (plane, Rs.getO axes 0, Rs.getO axes (1 : Int)) with
  | (Gen.crs.Plane.Geographic, some Gen.crs.AxisKind.Lat, some Gen.crs.AxisKind.Lon) =>
    t'1 := true
  | (Gen.crs.Plane.Geographic, some Gen.crs.AxisKind.Lon, some Gen.crs.AxisKind.Lat) =>
    t'1 := false
  | (Gen.crs.Plane.Projected, some Gen.crs.AxisKind.North, some Gen.crs.AxisKind.East) =>
    t'1 := true
  | (Gen.crs.Plane.Projected, some Gen.crs.AxisKind.East, some Gen.crs.AxisKind.North) =>
    t'1 := false
  | (Gen.crs.Plane.Geocentric, some Gen.crs.AxisKind.X, some Gen.crs.AxisKind.Y) =>
    t'1 := false
  | (Gen.crs.Plane.Geocentric, some Gen.crs.AxisKind.Y, some Gen.crs.AxisKind.X) =>
    t'1 := true
  | _ =>
    throw ((Gen.crs.unsupported (α := α)) "CRS axis order is not built")
  let swap := t'1
  match Rs.getO axes (2 : Int) with
  | some third =>
    let legal := match plane with | Gen.crs.Plane.Geocentric => (match third with | Gen.crs.AxisKind.Z => true | _ => false) | Gen.crs.Plane.Geographic | Gen.crs.Plane.Projected => (match third with | Gen.crs.AxisKind.Up | Gen.crs.AxisKind.Z => true | _ => false)
    if ¬ (legal = true) then
      throw ((Gen.crs.unsupported (α := α)) "CRS axis order is not built")
  | _ =>
    pure ()
  if (Int.ofNat axes.size) > (3 : Int) then
    throw ((Gen.crs.unsupported (α := α)) "CRS axis order is not built")
  return swap

def Gen.crs.grid_blockers {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (from_datums : (Array (String × String))) (to_datums : (Array (String × String))) (allowed : (Array String)) : (Except Gen.outside.SqlError (Array (Gen.crs.Blocker α))) :=
  (Gen.crs.accuracy_rows (α := α)) connection from_datums to_datums allowed "grid_transformation" "g"

opaque Gen.crs.other_blockers {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : (Array (String × String))) (a2 : (Array (String × String))) (a3 : (Array String)) : (Except Gen.outside.SqlError (Array (Gen.crs.Blocker α)))

def Gen.crs.blockers_of {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (from_datums : (Array (String × String))) (to_datums : (Array (String × String))) (allowed : (Array String)) : (Except Gen.outside.SqlError (Array (Gen.crs.Blocker α))) := do
  let t'1 ← (Gen.crs.grid_blockers (α := α)) connection from_datums to_datums allowed
  let mut blockers := t'1
  let t'2 ← (Gen.crs.other_blockers (α := α)) connection from_datums to_datums allowed
  blockers := blockers ++ t'2
  return blockers

opaque Gen.crs.bound_of {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : Int) : (Except Gen.outside.SqlError (Gen.crs.Bound α))

def Gen.crs.bridge_convention {α : Type} [Num α] (method : Int) : (Option String) :=
  match method with | 1031 | 9603 | 1035 => some "" | 1032 | 9607 | 1038 | 1056 | 1057 | 1066 => some "coordinate_frame" | 1033 | 9606 | 1037 | 1053 | 1054 | 1065 => some "position_vector" | _ => none

def Gen.crs.is_topocentric_crs {α : Type} [Num α] (definition : String) : Bool :=
  (let tokens := (Rs.words definition).map (fun (token : String) => Rs.trimStartMatches token (Rs.pChar '+')); (tokens.contains "proj=topocentric") && (tokens.contains "type=crs"))

def Gen.crs.is_ellipsoid_key {α : Type} [Num α] (bare : String) : Bool :=
  (let key := (Rs.getO (Rs.split bare (Rs.pChar '=')) 0).getD default; match key with | "ellps" | "datum" | "a" | "b" | "rf" | "f" | "es" | "e" | "R" => true | _ => false)

def Gen.crs.classify_axis {α : Type} [Num α] (name : String) (orientation : String) : (Option Gen.crs.AxisKind) :=
  (let name'1 := Rs.lower name; let orientation'2 := Rs.lower orientation; if (Rs.contains name'1 (Rs.pStr "latitude")) = true then (some Gen.crs.AxisKind.Lat) else (if (Rs.contains name'1 (Rs.pStr "longitude")) = true then (some Gen.crs.AxisKind.Lon) else (if ((Rs.contains name'1 (Rs.pStr "northing")) = true) ∨ (orientation'2 = "north") then (some Gen.crs.AxisKind.North) else (if ((Rs.contains name'1 (Rs.pStr "easting")) = true) ∨ (orientation'2 = "east") then (some Gen.crs.AxisKind.East) else (if ((Rs.contains name'1 (Rs.pStr "height")) = true) ∨ (orientation'2 = "up") then (some Gen.crs.AxisKind.Up) else (if (orientation'2 = "geocentricx") ∨ ((Rs.contains name'1 (Rs.pStr "geocentric x")) = true) then (some Gen.crs.AxisKind.X) else (if (orientation'2 = "geocentricy") ∨ ((Rs.contains name'1 (Rs.pStr "geocentric y")) = true) then (some Gen.crs.AxisKind.Y) else (if (orientation'2 = "geocentricz") ∨ ((Rs.contains name'1 (Rs.pStr "geocentric z")) = true) then (some Gen.crs.AxisKind.Z) else none))))))))

def Gen.crs.i64_to_f64 {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

def Gen.crs.column_f64_opt {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option α)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) row index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Real value =>
    return some value
  | Gen.outside.ValueRef.Integer value =>
    return some ((Gen.crs.i64_to_f64 (α := α)) value)
  | Gen.outside.ValueRef.Text bytes =>
    let text := Rs.fromUtf8Lossy bytes
    Except.mapError (fun (error : Unit) => Gen.outside.SqlError.ToSqlConversionFailure "") (Except.map some (Rs.parseF text : Except Unit α))
  | Gen.outside.ValueRef.Blob _ =>
    return none

def Gen.crs.column_f64 {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError α) := do
  let t'1 ← (Gen.crs.column_f64_opt (α := α)) row index
  Rs.okOr t'1 (Gen.outside.SqlError.InvalidColumnType index "null" Gen.outside.Type'.Null)

def Gen.crs.real_to_i64 {α : Type} [Num α] (value : α) : Int :=
  Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) value

def Gen.crs.column_i64_opt {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option Int)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) row index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Integer value =>
    return some value
  | Gen.outside.ValueRef.Text bytes =>
    let text := Rs.fromUtf8Lossy bytes
    Except.mapError (fun (error : Unit) => Gen.outside.SqlError.ToSqlConversionFailure "") (Except.map some (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) text))
  | Gen.outside.ValueRef.Real value =>
    if ¬ Num.eq (value - Num.trunc value) (0.0 : α) then
      throw (Gen.outside.SqlError.InvalidColumnType index "real" Gen.outside.Type'.Real)
    return some ((Gen.crs.real_to_i64 (α := α)) value)
  | Gen.outside.ValueRef.Blob _ =>
    return none

def Gen.crs.column_i64 {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError Int) := do
  let t'1 ← (Gen.crs.column_i64_opt (α := α)) row index
  Rs.okOr t'1 (Gen.outside.SqlError.InvalidColumnType index "null" Gen.outside.Type'.Null)

opaque Gen.crs.compound_bound {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : Int) : (Except Gen.outside.SqlError (Gen.crs.Bound α))

def Gen.crs.unit_of {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : String) (code : String) : (Except Gen.outside.SqlError (String × (Option α) × String)) :=
  (Gen.outside.Connection.query_row (α := α) connection "SELECT type, conv_factor, name FROM unit_of_measure WHERE auth_name = ?1 AND code = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'2 ← (Gen.crs.column_f64_opt (α := α)) row (1 : Int)
          let t'3 ← (Gen.crs.column_text (α := α)) row (2 : Int)
          return (t'1, t'2, t'3))) : (Except Gen.outside.SqlError (String × (Option α) × String)))

def Gen.crs.conv_of {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : (Option String)) (code : (Option String)) : (Except Gen.outside.SqlError (Option α)) := do
  match (auth, code) with
  | (some auth'1, some code'2) =>
    let t'3 ← (Gen.crs.unit_of (α := α)) connection auth'1 code'2
    let (_, conv, _) := t'3
    return conv
  | _ =>
    return none

opaque Gen.crs.conversion_row {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : String) : (Except Gen.outside.SqlError (Int × (Array (Gen.crs.RawParam α))))

def Gen.crs.method_spec {α : Type} [Num α] (method : Int) : (Option Gen.crs.MethodSpec) := Id.run do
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

def Gen.crs.sexagesimal_to_degrees {α : Type} [Num α] (value : α) : (Except String α) := do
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

def Gen.crs.to_degrees {α : Type} [Num α] (value : α) (conv : (Option α)) (name : String) : (Except String α) := do
  if (conv.isNone = true) ∨ ((Rs.contains (Rs.lower name) (Rs.pStr "sexagesimal")) = true) then
    return (← (Gen.crs.sexagesimal_to_degrees (α := α)) value)
  let conv'1 := conv.getD (1.0 : α)
  if (Num.abs (conv'1 - ((Num.pi : α) / (180.0 : α)))) < (1.0e-12 : α) then
    return value
  return Rs.toDegrees (value * conv'1)

def Gen.crs.to_metres {α : Type} [Num α] (value : α) (conv : (Option α)) : (Except String α) := do
  let t'1 ← Rs.okOr conv "length unit has no conversion factor"
  let factor := t'1
  return value * factor

def Gen.crs.to_scale {α : Type} [Num α] (value : α) (conv : (Option α)) : (Except String α) :=
  (let factor := conv.getD (1.0 : α); if (Num.abs (factor - (1.0 : α))) < (1.0e-12 : α) then (.ok value) else (.ok (value * factor)))

def Gen.crs.param_number {α : Type} [Num α] (param : (Gen.crs.RawParam α)) (u_key : String) : (Except String α) :=
  match param.unit_type with | "angle" => (Gen.crs.to_degrees (α := α)) param.value param.conv param.unit_name | "length" => (Gen.crs.to_metres (α := α)) param.value param.conv | "scale" => (Gen.crs.to_scale (α := α)) param.value param.conv | "" => .ok param.value | other => .error ("parameter unit type `" ++ other ++ "` is not built")

def Gen.crs.param_use {α : Type} [Num α] (method : Int) (param : Int) : Gen.crs.ParamUse := Id.run do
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

def Gen.crs.conversion_proj {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (conversion : String) (earth : (Gen.crs.Earth α)) (crs : Int) : (Except Gen.outside.SqlError String) := do
  let t'1 ← (Gen.crs.conversion_row (α := α)) connection conversion
  let (method, params) := t'1
  let some spec := (Gen.crs.method_spec (α := α)) method
    | throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString crs) ++ " method " ++ (toString method) ++ " is not built"))
  let mut parts : (Array String) := #[]
  parts := parts.push ("+proj=" ++ spec.proj)
  for flag in spec.flags do
    parts := parts.push ("+" ++ flag)
  for param in params do
    match (Gen.crs.param_use (α := α)) method param.code with
    | Gen.crs.ParamUse.Skip =>
      pure ()
    | Gen.crs.ParamUse.Reject =>
      throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString crs) ++ " parameter " ++ (toString param.code) ++ " is not built"))
    | Gen.crs.ParamUse.Key key =>
      let t'2 ← Except.mapError (Gen.crs.unsupported (α := α)) ((Gen.crs.param_number (α := α)) param key)
      let number := t'2
      if (method = (9801 : Int)) ∧ (param.code = (8801 : Int)) then
        parts := parts.push ("+lat_0=" ++ ((Gen.crs.format_f64 (α := α)) number))
        parts := parts.push ("+lat_1=" ++ ((Gen.crs.format_f64 (α := α)) number))
      else
        if (method = (9804 : Int)) ∧ (param.code = (8801 : Int)) then
          if ¬ Num.eq number (0.0 : α) then
            throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString crs) ++ " Mercator latitude of origin " ++ (Num.disp number) ++ " is not built"))
        else
          parts := parts.push ("+" ++ key ++ "=" ++ ((Gen.crs.format_f64 (α := α)) number))
  if spec.sphere_radius = true then
    parts := parts.push ("+a=" ++ ((Gen.crs.format_f64 (α := α)) earth.a))
    parts := parts.push ("+b=" ++ ((Gen.crs.format_f64 (α := α)) earth.a))
  else
    parts := parts.push ((Gen.crs.ellipsoid_clause (α := α)) earth)
  parts := parts.push "+units=m"
  parts := parts.push "+no_defs"
  return Rs.join parts " "

opaque Gen.crs.datum_family {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : String) (a2 : String) : (Except Gen.outside.SqlError (Array (String × String)))

def Gen.crs.datum_listed {α : Type} [Num α] (datums : (Array (String × String))) (auth : String) (code : String) : Bool :=
  datums.any (fun ((item_auth, item_code) : (String × String)) => (decide (item_auth = auth)) && (decide (item_code = code)))

def Gen.crs.datum_predicate {α : Type} [Num α] (alias : String) (datums : (Array (String × String))) (binds : (Array String)) : (String × (Array String)) := Id.run do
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

def Gen.crs.earth_of {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : Int) : (Except Gen.outside.SqlError (Gen.crs.Earth α)) :=
  (Gen.outside.Connection.query_row (α := α) connection "SELECT d.auth_name, d.code,\n                e.semi_major_axis, e.inv_flattening, e.semi_minor_axis,\n                u.conv_factor\n         FROM geodetic_crs g\n         JOIN geodetic_datum d\n           ON d.auth_name = g.datum_auth_name AND d.code = g.datum_code\n         JOIN ellipsoid e\n           ON e.auth_name = d.ellipsoid_auth_name AND e.code = d.ellipsoid_code\n         JOIN unit_of_measure u\n           ON u.auth_name = e.uom_auth_name AND u.code = e.uom_code\n         WHERE g.auth_name = 'EPSG' AND g.code = ?1" #[(Gen.outside.ValueRef.Integer code)] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← (Gen.crs.column_f64_opt (α := α)) row (5 : Int)
          let factor := t'1.getD (1.0 : α)
          let t'2 ← (Gen.crs.column_f64 (α := α)) row (2 : Int)
          let a := t'2 * factor
          let t'3 ← (Gen.crs.column_f64_opt (α := α)) row (3 : Int)
          let rf := t'3
          let t'4 ← (Gen.crs.column_f64_opt (α := α)) row (4 : Int)
          let b := Option.map (fun (axis : α) => axis * factor) t'4
          let t'5 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'6 ← (Gen.crs.column_text (α := α)) row (1 : Int)
          return ({ a := a, rf := rf, b := b, datum_auth := t'5, datum_code := t'6 } : (Gen.crs.Earth α)))) : (Except Gen.outside.SqlError (Gen.crs.Earth α)))

def Gen.crs.pipeline_string {α : Type} [Num α] (earth : (Gen.crs.Earth α)) (steps : (Array String)) : String := Id.run do
  let mut text := "+proj=pipeline " ++ ((Gen.crs.ellipsoid_clause (α := α)) earth)
  for step in steps do
    text := text ++ " +step "
    text := text ++ step
  return text

opaque Gen.crs.helmert_candidates {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : (Array (String × String))) (a2 : (Array (String × String))) (a3 : (Array String)) : (Except Gen.outside.SqlError (Array (Gen.crs.HelmertCandidate α)))

opaque Gen.crs.horizontal_grids {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : (Array (String × String))) (a2 : (Array (String × String))) (a3 : (Array String)) : (Except Gen.outside.SqlError (Array (Gen.crs.DatumChoice α)))

def Gen.crs.require_bridge {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (from' : (Gen.crs.Earth α)) (to : (Gen.crs.Earth α)) : (Except Gen.outside.SqlError Gen.crs.DatumStep) := do
  let t'1 ← (Gen.crs.datum_family (α := α)) connection from'.datum_auth from'.datum_code
  let from_datums := t'1
  let t'2 ← (Gen.crs.datum_family (α := α)) connection to.datum_auth to.datum_code
  let to_datums := t'2
  let t'3 ← (Gen.crs.allowed_authorities (α := α)) connection
  let allowed := t'3
  let t'4 ← (Gen.crs.helmert_candidates (α := α)) connection from_datums to_datums allowed
  let helmerts := t'4
  let mut choices := helmerts.map (fun (item : (Gen.crs.HelmertCandidate α)) => ({ accuracy := item.accuracy, rank := item.rank, step := Gen.crs.DatumStep.Helmert item.step } : (Gen.crs.DatumChoice α)))
  let t'5 ← (Gen.crs.horizontal_grids (α := α)) connection from_datums to_datums allowed
  choices := choices ++ t'5
  let t'6 ← (Gen.crs.blockers_of (α := α)) connection from_datums to_datums allowed
  let blockers := t'6
  let choice := Rs.minBy (fun (left : (Gen.crs.DatumChoice α)) (right : (Gen.crs.DatumChoice α)) => Ordering.then (Rs.totalCmpF left.accuracy right.accuracy) (Rs.cmpI left.rank right.rank)) choices
  let blocker := Rs.minBy (fun (left : (Gen.crs.Blocker α)) (right : (Gen.crs.Blocker α)) => Rs.totalCmpF left.accuracy right.accuracy) blockers
  let choice_accuracy := Option.map (fun (item : (Gen.crs.DatumChoice α)) => item.accuracy) choice
  match blocker with
  | some blocker'7 =>
    let wins := (Option.map (fun (accuracy : α) => decide (blocker'7.accuracy < accuracy)) choice_accuracy).getD true
    if wins = true then
      throw ((Gen.crs.unsupported (α := α)) (if blocker'7.grid = true then "grid step" else "method is not built"))
  | _ =>
    pure ()
  Rs.okOr (Option.map (fun (item : (Gen.crs.DatumChoice α)) => item.step) choice) ((Gen.crs.unsupported (α := α)) ("EPSG datum " ++ from'.datum_code ++ " to " ++ to.datum_code ++ " needs a grid, a deformation model, or a method this crate does not build"))

def Gen.crs.same_datum {α : Type} [Num α] (left : (Gen.crs.Earth α)) (right : (Gen.crs.Earth α)) : Bool :=
  ((!left.datum_code.isEmpty) && (decide (left.datum_auth = right.datum_auth))) && (decide (left.datum_code = right.datum_code))

opaque Gen.crs.vertical_step {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : (Gen.crs.Bound α)) (a2 : (Gen.crs.Bound α)) : (Except Gen.outside.SqlError (Option String))

def Gen.crs.pipeline_of {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (source : Int) (target : Int) : (Except Gen.outside.SqlError (String × Bool)) := do
  let t'1 ← (Gen.crs.bound_of (α := α)) connection source
  let src := t'1
  let t'2 ← (Gen.crs.bound_of (α := α)) connection target
  let dst := t'2
  let mut t'3 : (Option Gen.crs.DatumStep) := default
  if ((Gen.crs.same_datum (α := α)) src.earth dst.earth) = true then
    t'3 := none
  else
    let t'4 ← (Gen.crs.require_bridge (α := α)) connection src.earth dst.earth
    t'3 := some t'4
  let datum := t'3
  let t'5 ← (Gen.crs.vertical_step (α := α)) connection src dst
  let vertical := t'5
  let steps := (Gen.crs.assemble (α := α)) src dst datum vertical
  let text := (Gen.crs.pipeline_string (α := α)) dst.earth steps
  let lat_or_northing_first := dst.swap && (!(match dst.horizontal with | Gen.crs.Horizontal.Geocentric => true | _ => false))
  return (text, lat_or_northing_first)

def Gen.crs.factor_of {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : String) : (Except Gen.outside.SqlError α) := do
  let t'1 ← (Gen.crs.unit_of (α := α)) connection "EPSG" code
  let (_, conv, _) := t'1
  Rs.okOr conv ((Gen.crs.unsupported (α := α)) ("EPSG unit " ++ code ++ " has no conversion factor"))

opaque Gen.crs.geodetic_bound {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : Int) (a2 : String) : (Except Gen.outside.SqlError (Gen.crs.Bound α))

def Gen.crs.grid_method {α : Type} [Num α] (name : String) : Bool :=
  (let folded := Rs.lower name; ((Rs.contains folded (Rs.pStr "grid")) || (Rs.contains folded (Rs.pStr "deformation"))) || (Rs.contains folded (Rs.pStr "tinshift")))

def Gen.crs.scale_unit {α : Type} [Num α] (value : α) (factor : (Option α)) (target : α) : (Except Gen.outside.SqlError α) := do
  if Num.eq value (0.0 : α) then
    return (0.0 : α)
  let t'1 ← Rs.okOr factor ((Gen.crs.unsupported (α := α)) "helmert unit is missing")
  let factor'2 := t'1
  if ((Num.eq target (0.0 : α)) ∨ (¬ ((Num.isFinite factor'2) = true))) ∨ (¬ ((Num.isFinite target) = true)) then
    throw ((Gen.crs.unsupported (α := α)) "helmert unit is missing")
  let scaled := (value * factor'2) / target
  if (Num.isFinite scaled) = true then
    return scaled
  else
    throw ((Gen.crs.unsupported (α := α)) "helmert unit is missing")

def Gen.crs.helmert_candidate {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (raw : (Gen.crs.HelmertRaw α)) (from_datums : (Array (String × String))) (factors : (Gen.crs.UnitFactors α)) (allowed : (Array String)) : (Except Gen.outside.SqlError (Option (Gen.crs.HelmertCandidate α))) := do
  let some rank := (Gen.crs.authority_kept (α := α)) raw.auth allowed
    | return none
  let some convention := (Gen.crs.bridge_convention (α := α)) raw.method
    | return none
  if ((¬ Num.eq raw.px (0.0 : α)) ∨ (¬ Num.eq raw.py (0.0 : α))) ∨ (¬ Num.eq raw.pz (0.0 : α)) then
    return none
  let t'1 ← (Gen.crs.conv_of (α := α)) connection raw.translation.1 raw.translation.2
  let translation := t'1
  let t'2 ← (Gen.crs.conv_of (α := α)) connection raw.rotation.1 raw.rotation.2
  let rotation := t'2
  let t'3 ← (Gen.crs.conv_of (α := α)) connection raw.scale_unit.1 raw.scale_unit.2
  let scale := t'3
  let t'4 ← (Gen.crs.conv_of (α := α)) connection raw.rate_translation.1 raw.rate_translation.2
  let rate_translation := t'4
  let t'5 ← (Gen.crs.conv_of (α := α)) connection raw.rate_rotation.1 raw.rate_rotation.2
  let rate_rotation := t'5
  let t'6 ← (Gen.crs.conv_of (α := α)) connection raw.rate_scale.1 raw.rate_scale.2
  let rate_scale := t'6
  let t'7 ← (Gen.crs.conv_of (α := α)) connection raw.epoch_unit.1 raw.epoch_unit.2
  let epoch_unit := t'7
  let t'8 ← (Gen.crs.scale_unit (α := α)) raw.dx rate_translation factors.metre_per_year
  let dx := t'8
  let t'9 ← (Gen.crs.scale_unit (α := α)) raw.dy rate_translation factors.metre_per_year
  let dy := t'9
  let t'10 ← (Gen.crs.scale_unit (α := α)) raw.dz rate_translation factors.metre_per_year
  let dz := t'10
  let t'11 ← (Gen.crs.scale_unit (α := α)) raw.drx rate_rotation factors.arcsec_per_year
  let drx := t'11
  let t'12 ← (Gen.crs.scale_unit (α := α)) raw.dry rate_rotation factors.arcsec_per_year
  let dry := t'12
  let t'13 ← (Gen.crs.scale_unit (α := α)) raw.drz rate_rotation factors.arcsec_per_year
  let drz := t'13
  let t'14 ← (Gen.crs.scale_unit (α := α)) raw.ds rate_scale factors.ppm_per_year
  let ds := t'14
  let rated := ((((((decide (¬ Num.eq dx (0.0 : α))) || (decide (¬ Num.eq dy (0.0 : α)))) || (decide (¬ Num.eq dz (0.0 : α)))) || (decide (¬ Num.eq drx (0.0 : α)))) || (decide (¬ Num.eq dry (0.0 : α)))) || (decide (¬ Num.eq drz (0.0 : α)))) || (decide (¬ Num.eq ds (0.0 : α)))
  let mut t'15 : α := default
  if rated = true then
    let t'16 ← (Gen.crs.scale_unit (α := α)) raw.epoch epoch_unit factors.year
    t'15 := t'16
  else
    t'15 := (0.0 : α)
  let epoch := t'15
  let t'17 ← (Gen.crs.scale_unit (α := α)) raw.tx translation factors.metre
  let t'18 ← (Gen.crs.scale_unit (α := α)) raw.ty translation factors.metre
  let t'19 ← (Gen.crs.scale_unit (α := α)) raw.tz translation factors.metre
  let t'20 ← (Gen.crs.scale_unit (α := α)) raw.rx rotation factors.arcsec
  let t'21 ← (Gen.crs.scale_unit (α := α)) raw.ry rotation factors.arcsec
  let t'22 ← (Gen.crs.scale_unit (α := α)) raw.rz rotation factors.arcsec
  let t'23 ← (Gen.crs.scale_unit (α := α)) raw.scale scale factors.ppm
  let shift := ({ forward := from_datums.any (fun (datum : (String × String)) => decide (datum = raw.source)), x := t'17, y := t'18, z := t'19, rx := t'20, ry := t'21, rz := t'22, scale := t'23, dx := dx, dy := dy, dz := dz, drx := drx, dry := dry, drz := drz, ds := ds, epoch := epoch, rated := rated, convention := convention } : (Gen.crs.TimeShift α))
  return some ({ accuracy := raw.accuracy.getD (1.7976931348623157e308 : α), rank := rank, step := Gen.crs.TimeShift.step (α := α) shift } : (Gen.crs.HelmertCandidate α))

def Gen.crs.load_geodetic {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : Int) (crs_type : String) : (Except Gen.outside.SqlError (Gen.crs.Loaded α)) := do
  let mut t'1 : String := default
  match crs_type with
  | "geographic 2D" | "geographic 3D" =>
    t'1 := "longlat"
  | "geocentric" =>
    t'1 := "cart"
  | _ =>
    throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString code) ++ " (" ++ crs_type ++ ") is not built"))
  let proj := t'1
  let kind := if proj = "cart" then Gen.crs.LoadedKind.Geocentric else Gen.crs.LoadedKind.Geographic
  let t'5 ← (Gen.crs.earth_of (α := α)) connection code
  let earth := t'5
  return ({ definition := "+proj=" ++ proj ++ " " ++ ((Gen.crs.ellipsoid_clause (α := α)) earth) ++ " +no_defs", kind := kind, datum_auth := earth.datum_auth, datum_code := earth.datum_code, a := earth.a, rf := earth.rf, b := earth.b } : (Gen.crs.Loaded α))

opaque Gen.crs.load_projected {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : Int) : (Except Gen.outside.SqlError (Gen.crs.Loaded α))

def Gen.crs.missing {α : Type} [Num α] (code : Int) : Gen.outside.SqlError :=
  Gen.outside.SqlError.ToSqlConversionFailure (Gen.outside.IoError.to_string (α := α) ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.NotFound ("EPSG:" ++ (toString code) ++ " is not a CRS in proj.db")))

def Gen.crs.name_first {α : Type} [Num α] (name : String) (other : String) : Bool :=
  (decide ((Rs.slen name) < (Rs.slen other))) || ((decide ((Rs.slen name) = (Rs.slen other))) && (decide (name > other)))

def Gen.crs.pair_text {α : Type} [Num α] (row : (Gen.outside.Row α)) (auth : Int) (code : Int) : (Except Gen.outside.SqlError ((Option String) × (Option String))) := do
  let t'1 ← (Gen.crs.column_text_opt (α := α)) row auth
  let t'2 ← (Gen.crs.column_text_opt (α := α)) row code
  return (t'1, t'2)

opaque Gen.crs.prime_degrees {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : (Gen.crs.Earth α)) : (Except Gen.outside.SqlError α)

opaque Gen.crs.projected_bound {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : Int) : (Except Gen.outside.SqlError (Gen.crs.Bound α))

def Gen.crs.read_helmert_raw {α : Type} [Num α] (row : (Gen.outside.Row α)) : (Except Gen.outside.SqlError (Gen.crs.HelmertRaw α)) := do
  let t'1 ← (Gen.crs.column_text (α := α)) row (0 : Int)
  let t'2 ← (Gen.crs.column_i64 (α := α)) row (1 : Int)
  let t'3 ← (Gen.crs.column_f64_opt (α := α)) row (2 : Int)
  let t'4 ← (Gen.crs.column_f64_opt (α := α)) row (3 : Int)
  let t'5 ← (Gen.crs.column_f64_opt (α := α)) row (4 : Int)
  let t'6 ← (Gen.crs.column_f64_opt (α := α)) row (5 : Int)
  let t'7 ← (Gen.crs.pair_text (α := α)) row (6 : Int) (7 : Int)
  let t'8 ← (Gen.crs.column_f64_opt (α := α)) row (8 : Int)
  let t'9 ← (Gen.crs.column_f64_opt (α := α)) row (9 : Int)
  let t'10 ← (Gen.crs.column_f64_opt (α := α)) row (10 : Int)
  let t'11 ← (Gen.crs.pair_text (α := α)) row (11 : Int) (12 : Int)
  let t'12 ← (Gen.crs.column_f64_opt (α := α)) row (13 : Int)
  let t'13 ← (Gen.crs.pair_text (α := α)) row (14 : Int) (15 : Int)
  let t'14 ← (Gen.crs.column_f64_opt (α := α)) row (16 : Int)
  let t'15 ← (Gen.crs.column_f64_opt (α := α)) row (17 : Int)
  let t'16 ← (Gen.crs.column_f64_opt (α := α)) row (18 : Int)
  let t'17 ← (Gen.crs.pair_text (α := α)) row (19 : Int) (20 : Int)
  let t'18 ← (Gen.crs.column_f64_opt (α := α)) row (21 : Int)
  let t'19 ← (Gen.crs.column_f64_opt (α := α)) row (22 : Int)
  let t'20 ← (Gen.crs.column_f64_opt (α := α)) row (23 : Int)
  let t'21 ← (Gen.crs.pair_text (α := α)) row (24 : Int) (25 : Int)
  let t'22 ← (Gen.crs.column_f64_opt (α := α)) row (26 : Int)
  let t'23 ← (Gen.crs.pair_text (α := α)) row (27 : Int) (28 : Int)
  let t'24 ← (Gen.crs.column_f64_opt (α := α)) row (29 : Int)
  let t'25 ← (Gen.crs.pair_text (α := α)) row (30 : Int) (31 : Int)
  let t'26 ← (Gen.crs.column_f64_opt (α := α)) row (32 : Int)
  let t'27 ← (Gen.crs.column_f64_opt (α := α)) row (33 : Int)
  let t'28 ← (Gen.crs.column_f64_opt (α := α)) row (34 : Int)
  let t'29 ← (Gen.crs.column_text (α := α)) row (35 : Int)
  let t'30 ← (Gen.crs.column_text (α := α)) row (36 : Int)
  return ({ auth := t'1, method := t'2, accuracy := t'3, tx := t'4.getD (0.0 : α), ty := t'5.getD (0.0 : α), tz := t'6.getD (0.0 : α), translation := t'7, rx := t'8.getD (0.0 : α), ry := t'9.getD (0.0 : α), rz := t'10.getD (0.0 : α), rotation := t'11, scale := t'12.getD (0.0 : α), scale_unit := t'13, dx := t'14.getD (0.0 : α), dy := t'15.getD (0.0 : α), dz := t'16.getD (0.0 : α), rate_translation := t'17, drx := t'18.getD (0.0 : α), dry := t'19.getD (0.0 : α), drz := t'20.getD (0.0 : α), rate_rotation := t'21, ds := t'22.getD (0.0 : α), rate_scale := t'23, epoch := t'24.getD (0.0 : α), epoch_unit := t'25, px := t'26.getD (0.0 : α), py := t'27.getD (0.0 : α), pz := t'28.getD (0.0 : α), source := (t'29, t'30) } : (Gen.crs.HelmertRaw α))

def Gen.crs.require_up {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : String) (code : String) : (Except Gen.outside.SqlError Unit) := do
  let t'1 ← (Gen.outside.Connection.query_row (α := α) connection "SELECT a.orientation FROM vertical_crs v\n         JOIN axis a\n           ON a.coordinate_system_auth_name = v.coordinate_system_auth_name\n          AND a.coordinate_system_code = v.coordinate_system_code\n         WHERE v.auth_name = ?1 AND v.code = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (Gen.crs.column_text (α := α)) row (0 : Int)) : (Except Gen.outside.SqlError String))
  let orientation := t'1
  if (Rs.eqIgnoreCase orientation "up") = true then
    return ()
  else
    throw ((Gen.crs.unsupported (α := α)) ("vertical axis `" ++ orientation ++ "` is not built"))

def Gen.crs.safe_ident {α : Type} [Num α] (name : String) : Bool :=
  (!name.isEmpty) && ((Rs.bytes name).all (fun (byte : Int) => (Rs.isAlnum byte) || (decide (byte = (95 : Int)))))

def Gen.crs.u32_code {α : Type} [Num α] (code : Int) : (Except Gen.outside.SqlError Int) :=
  Except.mapError (fun (_ : Unit) => (Gen.crs.unsupported (α := α)) ("CRS code " ++ (toString code) ++ " does not fit u32")) (if 0 ≤ code ∧ code ≤ (2 ^ 32 - 1) then Except.ok code else Except.error ())

def Gen.crs.unit_factors {α : Type} [Num α] (connection : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError (Gen.crs.UnitFactors α)) := do
  let t'1 ← (Gen.crs.factor_of (α := α)) connection "9001"
  let t'2 ← (Gen.crs.factor_of (α := α)) connection "9104"
  let t'3 ← (Gen.crs.factor_of (α := α)) connection "9202"
  let t'4 ← (Gen.crs.factor_of (α := α)) connection "1042"
  let t'5 ← (Gen.crs.factor_of (α := α)) connection "1043"
  let t'6 ← (Gen.crs.factor_of (α := α)) connection "1041"
  let t'7 ← (Gen.crs.factor_of (α := α)) connection "1029"
  return ({ metre := t'1, arcsec := t'2, ppm := t'3, metre_per_year := t'4, arcsec_per_year := t'5, ppm_per_year := t'6, year := t'7 } : (Gen.crs.UnitFactors α))

def Gen.crs.with_linear_unit {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : Int) (definition : String) : (Except Gen.outside.SqlError String) := do
  let without_metres := Rs.replace definition (Rs.pStr " +units=m") ""
  if ((Rs.contains without_metres (Rs.pStr "units=")) = true) ∨ ((Rs.contains without_metres (Rs.pStr "to_meter=")) = true) then
    return definition
  let t'1 ← Gen.outside.optional (α := α) (Gen.outside.Connection.query_row (α := α) connection "SELECT u.conv_factor\n             FROM projected_crs p\n             JOIN axis a\n               ON a.coordinate_system_auth_name = p.coordinate_system_auth_name\n              AND a.coordinate_system_code = p.coordinate_system_code\n             JOIN unit_of_measure u\n               ON u.auth_name = a.uom_auth_name AND u.code = a.uom_code\n             WHERE p.auth_name = 'EPSG' AND p.code = ?1\n             ORDER BY a.coordinate_system_order LIMIT 1" #[(Gen.outside.ValueRef.Integer code)] (fun (row : (Gen.outside.Row α)) => (Gen.crs.column_f64_opt (α := α)) row (0 : Int)) : (Except Gen.outside.SqlError (Option α)))
  let factor := t'1.join
  let t'2 := factor
  match t'2 with
  | some factor'3 =>
    if ((Num.abs (factor'3 - (1.0 : α))) > (Num.epsilon : α)) then
      return without_metres ++ " +to_meter=" ++ ((Gen.crs.format_f64 (α := α)) factor'3)
    else
      match t'2 with
      | _ =>
        return definition
  | _ =>
    match t'2 with
    | _ =>
      return definition

end ProjModel

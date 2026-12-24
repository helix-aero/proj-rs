-- Written by formal/extract from src/projections/nkg.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.helmert
import ProjModel.Gen.outside

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.engine.nkg.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "nkg" then (some #["code"]) else none

inductive Gen.engine.nkg.Sense where
  | Forward
  | Reverse
deriving Inhabited, Repr, DecidableEq
def Gen.engine.nkg.Sense.toIdx : Gen.engine.nkg.Sense → Int
  | .Forward => 0
  | .Reverse => 1

structure Gen.engine.nkg.Shift (α : Type) where
  tx : α
  ty : α
  tz : α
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
  convention : Gen.helmert.HelmertConvention
deriving Inhabited

inductive Gen.engine.nkg.Link (α : Type) where
  | Helmert (f0 : Gen.engine.nkg.Sense) (f1 : (Gen.engine.nkg.Shift α))
  | Proj (f0 : Gen.engine.nkg.Sense) (f1 : String)
deriving Inhabited

inductive Gen.engine.nkg.Found (α : Type) where
  | Missing
  | Grid
  | Unsupported (f0 : String)
  | Ready (f0 : (Array (Gen.engine.nkg.Link α)))
deriving Inhabited

inductive Gen.engine.nkg.Direction where
  | Forward
  | Inverse
deriving Inhabited, Repr, DecidableEq
def Gen.engine.nkg.Direction.toIdx : Gen.engine.nkg.Direction → Int
  | .Forward => 0
  | .Inverse => 1

def Gen.engine.nkg.Shift.rated {α : Type} [Num α] (self : (Gen.engine.nkg.Shift α)) : Bool :=
  ((((((decide (¬ Num.eq self.dx (0.0 : α))) || (decide (¬ Num.eq self.dy (0.0 : α)))) || (decide (¬ Num.eq self.dz (0.0 : α)))) || (decide (¬ Num.eq self.drx (0.0 : α)))) || (decide (¬ Num.eq self.dry (0.0 : α)))) || (decide (¬ Num.eq self.drz (0.0 : α)))) || (decide (¬ Num.eq self.ds (0.0 : α)))

def Gen.engine.nkg.is_proj_nkg {α : Type} [Num α] (definition : String) : Bool :=
  (Rs.words definition).any (fun (token : String) => (let token'1 := Rs.trimStartMatches token (Rs.pChar '+'); decide (token'1 = "proj=nkg")))

def Gen.engine.nkg.strip_urn_prefix {α : Type} [Num α] (text : String) : (Option String) := do
  let PREFIX : String := "urn:ogc:def:"
  let t'1 ← Rs.getStr text 0 (Rs.slen PREFIX)
  let head := t'1
  if (Rs.eqIgnoreCase head PREFIX) then some (Rs.sliceStr text (Rs.slen PREFIX) (Rs.slen text)) else none

def Gen.engine.nkg.urn_code {α : Type} [Num α] (definition : String) : (Option String) := do
  let text := Rs.trim definition
  let t'1 ← (Gen.engine.nkg.strip_urn_prefix (α := α)) text
  let rest := t'1
  let mut parts := Rs.split rest (Rs.pChar ':')
  let t'2 := Rs.getO parts 0
  parts := Rs.slice parts 1 (Int.ofNat parts.size)
  let t'3 ← t'2
  let object := t'3
  if ¬ ((Rs.eqIgnoreCase object "coordinateOperation") = true) then
    return (← none)
  let t'4 := Rs.getO parts 0
  parts := Rs.slice parts 1 (Int.ofNat parts.size)
  let t'5 ← t'4
  let authority := t'5
  if ¬ ((Rs.eqIgnoreCase authority "NKG") = true) then
    return (← none)
  let t'6 := Rs.getO parts 0
  parts := Rs.slice parts 1 (Int.ofNat parts.size)
  let t'7 ← t'6
  let version_or_code := t'7
  let mut t'8 : String := default
  let t'9 := Rs.getO parts 0
  parts := Rs.slice parts 1 (Int.ofNat parts.size)
  match t'9 with
  | some code =>
    t'8 := code
  | none =>
    t'8 := version_or_code
  let code := t'8
  let mut t'12 : Bool := code.isEmpty
  if ¬ t'12 then
    let t'13 := Rs.getO parts 0
    parts := Rs.slice parts 1 (Int.ofNat parts.size)
    t'12 := t'13.isSome
  if t'12 = true then
    return (← none)
  some code

def Gen.engine.nkg.flip {α : Type} [Num α] (sense : Gen.engine.nkg.Sense) : Gen.engine.nkg.Sense :=
  match sense with | Gen.engine.nkg.Sense.Forward => Gen.engine.nkg.Sense.Reverse | Gen.engine.nkg.Sense.Reverse => Gen.engine.nkg.Sense.Forward

def Gen.engine.nkg.Link.with_sense {α : Type} [Num α] (self : (Gen.engine.nkg.Link α)) (outer : Gen.engine.nkg.Sense) : (Gen.engine.nkg.Link α) :=
  match outer with | Gen.engine.nkg.Sense.Forward => self | Gen.engine.nkg.Sense.Reverse => (match self with | Gen.engine.nkg.Link.Helmert sense shift => Gen.engine.nkg.Link.Helmert ((Gen.engine.nkg.flip (α := α)) sense) shift | Gen.engine.nkg.Link.Proj sense text => Gen.engine.nkg.Link.Proj ((Gen.engine.nkg.flip (α := α)) sense) text)

structure Gen.engine.nkg.Targets (α : Type) where
  metre : α
  arcsec : α
  ppm : α
  metre_per_year : α
  arcsec_per_year : α
  ppm_per_year : α
  year : α
deriving Inhabited

structure Gen.engine.nkg.ShiftParts (α : Type) where
  targets : (Gen.engine.nkg.Targets α)
  convention : Gen.helmert.HelmertConvention
  tx : α
  ty : α
  tz : α
  translation_unit : (Option α)
  rx : α
  ry : α
  rz : α
  rotation_unit : (Option α)
  scale : α
  scale_unit : (Option α)
  dx : α
  dy : α
  dz : α
  rate_translation_unit : (Option α)
  drx : α
  dry : α
  drz : α
  rate_rotation_unit : (Option α)
  ds : α
  rate_scale_unit : (Option α)
  epoch : α
  epoch_unit : (Option α)
deriving Inhabited

def Gen.engine.nkg.i64_to_f64 {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

def Gen.engine.nkg.cell_f64 {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option α)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) row index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Real value =>
    return some value
  | Gen.outside.ValueRef.Integer value =>
    return some ((Gen.engine.nkg.i64_to_f64 (α := α)) value)
  | Gen.outside.ValueRef.Text bytes =>
    let t'2 ← Except.mapError (fun (error : Unit) => Gen.outside.SqlError.ToSqlConversionFailure "") (Rs.fromUtf8 bytes)
    let text := t'2
    Except.mapError (fun (error : Unit) => Gen.outside.SqlError.ToSqlConversionFailure "") (Except.map some (Rs.parseF text : Except Unit α))
  | Gen.outside.ValueRef.Blob _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "blob" Gen.outside.Type'.Blob)

def Gen.engine.nkg.whole_i64 {α : Type} [Num α] (value : α) : (Option Int) := Id.run do
  if (¬ ((Num.isFinite value) = true)) ∨ (¬ Num.eq (value - Num.trunc value) (0.0 : α)) then
    return none
  let text := Num.fixed 0 value
  return (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) text).toOption

def Gen.engine.nkg.cell_i64 {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option Int)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) row index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Integer value =>
    return some value
  | Gen.outside.ValueRef.Text bytes =>
    let t'2 ← Except.mapError (fun (error : Unit) => Gen.outside.SqlError.ToSqlConversionFailure "") (Rs.fromUtf8 bytes)
    let text := t'2
    Except.mapError (fun (error : Unit) => Gen.outside.SqlError.ToSqlConversionFailure "") (Except.map some (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) text))
  | Gen.outside.ValueRef.Real value =>
    Rs.okOr (Option.map some ((Gen.engine.nkg.whole_i64 (α := α)) value)) (Gen.outside.SqlError.InvalidColumnType index "real" Gen.outside.Type'.Real)
  | Gen.outside.ValueRef.Blob _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "blob" Gen.outside.Type'.Blob)

def Gen.engine.nkg.whole_real {α : Type} [Num α] (value : α) : (Option String) :=
  Option.map (fun (number : Int) => toString number) ((Gen.engine.nkg.whole_i64 (α := α)) value)

def Gen.engine.nkg.cell_text {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option String)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) row index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Text bytes =>
    let t'2 ← Except.mapError (fun (error : Unit) => Gen.outside.SqlError.ToSqlConversionFailure "") (Rs.fromUtf8 bytes)
    let text := t'2
    return some text
  | Gen.outside.ValueRef.Integer value =>
    return some (toString value)
  | Gen.outside.ValueRef.Real value =>
    return some (((Gen.engine.nkg.whole_real (α := α)) value).getD (Num.disp value))
  | Gen.outside.ValueRef.Blob _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "blob" Gen.outside.Type'.Blob)

def Gen.engine.nkg.conv {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : String) (code : String) : (Except Gen.outside.SqlError (Option α)) :=
  match (Gen.outside.Connection.query_row (α := α) connection "SELECT conv_factor FROM unit_of_measure WHERE auth_name=?1 AND code=?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (Gen.engine.nkg.cell_f64 (α := α)) row (0 : Int)) : (Except Gen.outside.SqlError (Option α))) with | .ok value => .ok value | .error Gen.outside.SqlError.QueryReturnedNoRows => .ok none | .error error => .error error

opaque Gen.engine.nkg.describe_concat {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : String) (a2 : String) (a3 : (Array (String × String))) : (Except Gen.outside.SqlError ((Gen.engine.nkg.Found α) × (Array (String × String))))

opaque Gen.engine.nkg.read_helmert {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : String) (a2 : String) (a3 : (Gen.engine.nkg.Targets α)) : (Except Gen.outside.SqlError (Gen.engine.nkg.Found α))

opaque Gen.engine.nkg.read_other {α : Type} [Num α] (a0 : (Gen.outside.Connection α)) (a1 : String) (a2 : String) : (Except Gen.outside.SqlError (Gen.engine.nkg.Found α))

def Gen.engine.nkg.table_has {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (sql : String) (auth : String) (code : String) : (Except Gen.outside.SqlError Bool) :=
  match (Gen.outside.Connection.query_row (α := α) connection sql #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (_ : (Gen.outside.Row α)) => .ok ()) : (Except Gen.outside.SqlError Unit)) with | .ok () => .ok true | .error Gen.outside.SqlError.QueryReturnedNoRows => .ok false | .error error => .error error

def Gen.engine.nkg.required_conv {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : String) : (Except Gen.outside.SqlError α) := do
  let t'1 ← (Gen.engine.nkg.conv (α := α)) connection "EPSG" code
  Rs.okOr t'1 Gen.outside.SqlError.QueryReturnedNoRows

def Gen.engine.nkg.targets {α : Type} [Num α] (connection : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError (Gen.engine.nkg.Targets α)) := do
  let t'1 ← (Gen.engine.nkg.required_conv (α := α)) connection "9001"
  let t'2 ← (Gen.engine.nkg.required_conv (α := α)) connection "9104"
  let t'3 ← (Gen.engine.nkg.required_conv (α := α)) connection "9202"
  let t'4 ← (Gen.engine.nkg.required_conv (α := α)) connection "1042"
  let t'5 ← (Gen.engine.nkg.required_conv (α := α)) connection "1043"
  let t'6 ← (Gen.engine.nkg.required_conv (α := α)) connection "1041"
  let t'7 ← (Gen.engine.nkg.required_conv (α := α)) connection "1029"
  return ({ metre := t'1, arcsec := t'2, ppm := t'3, metre_per_year := t'4, arcsec_per_year := t'5, ppm_per_year := t'6, year := t'7 } : (Gen.engine.nkg.Targets α))

def Gen.engine.nkg.describe_one {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : String) (code : String) (stack : (Array (String × String))) : (Except Gen.outside.SqlError ((Gen.engine.nkg.Found α) × (Array (String × String)))) := do
  let mut stack := stack
  let t'1 ← (Gen.engine.nkg.table_has (α := α)) connection "SELECT 1 FROM concatenated_operation WHERE auth_name=?1 AND code=?2" auth code
  if t'1 = true then
    let t'4 := Gen.engine.nkg.describe_concat (α := α) connection auth code stack
    match t'4 with
    | .ok (t'2, t'3) =>
      stack := t'3
    | .error _ => pure ()
    let t'5 ← Except.map (fun x => x.1) t'4
    return (t'5, stack)
  let t'6 ← (Gen.engine.nkg.table_has (α := α)) connection "SELECT 1 FROM helmert_transformation WHERE auth_name=?1 AND code=?2" auth code
  if t'6 = true then
    let t'7 ← (Gen.engine.nkg.targets (α := α)) connection
    let targets := t'7
    let t'8 ← (Gen.engine.nkg.read_helmert (α := α)) connection auth code targets
    return (t'8, stack)
  let t'9 ← (Gen.engine.nkg.table_has (α := α)) connection "SELECT 1 FROM other_transformation WHERE auth_name=?1 AND code=?2" auth code
  if t'9 = true then
    let t'10 ← (Gen.engine.nkg.read_other (α := α)) connection auth code
    return (t'10, stack)
  let t'11 ← (Gen.engine.nkg.table_has (α := α)) connection "SELECT 1 FROM grid_transformation WHERE auth_name=?1 AND code=?2" auth code
  if t'11 = true then
    return (Gen.engine.nkg.Found.Grid, stack)
  return (Gen.engine.nkg.Found.Missing, stack)

def Gen.engine.nkg.describe {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : String) (code : String) (stack : (Array (String × String))) : (Except Gen.outside.SqlError ((Gen.engine.nkg.Found α) × (Array (String × String)))) := do
  let mut stack := stack
  if (stack.any (fun ((seen_auth, seen_code) : (String × String)) => (decide (seen_auth = auth)) && (decide (seen_code = code)))) = true then
    return (Gen.engine.nkg.Found.Unsupported "authority string", stack)
  stack := stack.push (auth, code)
  let (t'1, t'2) ← Gen.engine.nkg.describe_one (α := α) connection auth code stack
  stack := t'2
  let found := t'1
  let t'3 := stack.back?
  stack := stack.pop
  return (found, stack)

def Gen.engine.nkg.geocentric_convention {α : Type} [Num α] (method : Int) : (Except String Gen.helmert.HelmertConvention) :=
  match method with | 1031 | 1033 | 1053 | 1065 => .ok Gen.helmert.HelmertConvention.PositionVector | 1032 | 1056 | 1066 => .ok Gen.helmert.HelmertConvention.CoordinateFrame | _ => .error "helmert method"

opaque Gen.engine.nkg.grids_available {α : Type} [Num α] (a0 : String) : Bool

def Gen.engine.nkg.needs_grid {α : Type} [Num α] (definition : String) : Bool := Id.run do
  let folded := Rs.lower definition
  if (((Rs.contains folded (Rs.pStr "grids=")) = true) ∨ ((Rs.contains folded (Rs.pStr "xy_grids=")) = true)) ∨ ((Rs.contains folded (Rs.pStr "z_grids=")) = true) then
    return true
  let NAMES : (Array String) := #["deformation", "gridshift", "hgridshift", "vgridshift", "xyzgridshift", "tinshift", "horner", "defmodel"]
  return (Rs.words folded).any (fun (token : String) => (let token'1 := Rs.trimStartMatches token (Rs.pChar '+'); (Option.map (fun (name : String) => NAMES.contains name) (Rs.stripPrefix token'1 (Rs.pStr "proj="))).getD false))

def Gen.engine.nkg.pivot_set {α : Type} [Num α] (px : (Option α)) (py : (Option α)) (pz : (Option α)) : Bool :=
  ((decide (¬ Num.eq (px.getD (0.0 : α)) (0.0 : α))) || (decide (¬ Num.eq (py.getD (0.0 : α)) (0.0 : α)))) || (decide (¬ Num.eq (pz.getD (0.0 : α)) (0.0 : α)))

def Gen.engine.nkg.scale_to {α : Type} [Num α] (value : α) (source : (Option α)) (target : α) : (Except String α) := do
  if Num.eq value (0.0 : α) then
    return (0.0 : α)
  let t'1 ← Rs.okOr source "helmert unit"
  let source'2 := t'1
  if ((Num.eq target (0.0 : α)) ∨ (¬ ((Num.isFinite source'2) = true))) ∨ (¬ ((Num.isFinite target) = true)) then
    throw "helmert unit"
  let scaled := (value * source'2) / target
  if (Num.isFinite scaled) = true then
    return scaled
  else
    throw "helmert unit"

def Gen.engine.nkg.scaled_shift {α : Type} [Num α] (parts : (Gen.engine.nkg.ShiftParts α)) : (Except String (Gen.engine.nkg.Shift α)) := do
  let targets := parts.targets
  let t'1 ← (Gen.engine.nkg.scale_to (α := α)) parts.tx parts.translation_unit targets.metre
  let t'2 ← (Gen.engine.nkg.scale_to (α := α)) parts.ty parts.translation_unit targets.metre
  let t'3 ← (Gen.engine.nkg.scale_to (α := α)) parts.tz parts.translation_unit targets.metre
  let t'4 ← (Gen.engine.nkg.scale_to (α := α)) parts.rx parts.rotation_unit targets.arcsec
  let t'5 ← (Gen.engine.nkg.scale_to (α := α)) parts.ry parts.rotation_unit targets.arcsec
  let t'6 ← (Gen.engine.nkg.scale_to (α := α)) parts.rz parts.rotation_unit targets.arcsec
  let t'7 ← (Gen.engine.nkg.scale_to (α := α)) parts.scale parts.scale_unit targets.ppm
  let t'8 ← (Gen.engine.nkg.scale_to (α := α)) parts.dx parts.rate_translation_unit targets.metre_per_year
  let t'9 ← (Gen.engine.nkg.scale_to (α := α)) parts.dy parts.rate_translation_unit targets.metre_per_year
  let t'10 ← (Gen.engine.nkg.scale_to (α := α)) parts.dz parts.rate_translation_unit targets.metre_per_year
  let t'11 ← (Gen.engine.nkg.scale_to (α := α)) parts.drx parts.rate_rotation_unit targets.arcsec_per_year
  let t'12 ← (Gen.engine.nkg.scale_to (α := α)) parts.dry parts.rate_rotation_unit targets.arcsec_per_year
  let t'13 ← (Gen.engine.nkg.scale_to (α := α)) parts.drz parts.rate_rotation_unit targets.arcsec_per_year
  let t'14 ← (Gen.engine.nkg.scale_to (α := α)) parts.ds parts.rate_scale_unit targets.ppm_per_year
  let t'15 ← (Gen.engine.nkg.scale_to (α := α)) parts.epoch parts.epoch_unit targets.year
  return ({ tx := t'1, ty := t'2, tz := t'3, rx := t'4, ry := t'5, rz := t'6, scale := t'7, dx := t'8, dy := t'9, dz := t'10, drx := t'11, dry := t'12, drz := t'13, ds := t'14, epoch := t'15, convention := parts.convention } : (Gen.engine.nkg.Shift α))

def Gen.engine.nkg.sense_of {α : Type} [Num α] (direction : (Option String)) : Gen.engine.nkg.Sense :=
  (let t'1 := direction; match t'1 with | some text => (if ((Rs.eqIgnoreCase text "reverse") = true) then Gen.engine.nkg.Sense.Reverse else (match t'1 with | _ => Gen.engine.nkg.Sense.Forward)) | _ => (match t'1 with | _ => Gen.engine.nkg.Sense.Forward))

def Gen.engine.nkg.unit_factor {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : (Option String)) (code : (Option String)) : (Except Gen.outside.SqlError (Option α)) :=
  match (auth, code) with | (some auth'1, some code'2) => (Gen.engine.nkg.conv (α := α)) connection auth'1 code'2 | _ => .ok none

end ProjModel

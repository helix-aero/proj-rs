-- Written by formal/extract from src/projections/nkg.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.helmert

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.nkg.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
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

@[nospecialize] def Gen.engine.nkg.Shift.rated {α : Type} [Num α] (self : (Gen.engine.nkg.Shift α)) : Bool :=
  ((((((decide (¬ Num.eq self.dx (0.0 : α))) || (decide (¬ Num.eq self.dy (0.0 : α)))) || (decide (¬ Num.eq self.dz (0.0 : α)))) || (decide (¬ Num.eq self.drx (0.0 : α)))) || (decide (¬ Num.eq self.dry (0.0 : α)))) || (decide (¬ Num.eq self.drz (0.0 : α)))) || (decide (¬ Num.eq self.ds (0.0 : α)))

@[nospecialize] def Gen.engine.nkg.is_proj_nkg {α : Type} [Num α] (definition : String) : Bool :=
  (Rs.words definition).any (fun (token : String) => (let token'1 := Rs.trimStartMatches token (Rs.pChar '+'); decide (token'1 = "proj=nkg")))

@[nospecialize] def Gen.engine.nkg.strip_urn_prefix {α : Type} [Num α] (text : String) : (Option String) := do
  let PREFIX : String := "urn:ogc:def:"
  let t'1 ← Rs.getStr text 0 (Rs.slen PREFIX)
  let head := t'1
  if (Rs.eqIgnoreCase head PREFIX) then some (Rs.sliceStr text (Rs.slen PREFIX) (Rs.slen text)) else none

@[nospecialize] def Gen.engine.nkg.urn_code {α : Type} [Num α] (definition : String) : (Option String) := do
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

@[nospecialize] def Gen.engine.nkg.flip {α : Type} [Num α] (sense : Gen.engine.nkg.Sense) : Gen.engine.nkg.Sense :=
  match sense with | Gen.engine.nkg.Sense.Forward => Gen.engine.nkg.Sense.Reverse | Gen.engine.nkg.Sense.Reverse => Gen.engine.nkg.Sense.Forward

@[nospecialize] def Gen.engine.nkg.Link.with_sense {α : Type} [Num α] (self : (Gen.engine.nkg.Link α)) (outer : Gen.engine.nkg.Sense) : (Gen.engine.nkg.Link α) :=
  match outer with | Gen.engine.nkg.Sense.Forward => self | Gen.engine.nkg.Sense.Reverse => (match self with | Gen.engine.nkg.Link.Helmert sense shift => Gen.engine.nkg.Link.Helmert ((Gen.engine.nkg.flip (α := α)) sense) shift | Gen.engine.nkg.Link.Proj sense text => Gen.engine.nkg.Link.Proj ((Gen.engine.nkg.flip (α := α)) sense) text)

@[nospecialize] def Gen.engine.nkg.whole_i64 {α : Type} [Num α] (value : α) : (Option Int) := Id.run do
  if (¬ ((Num.isFinite value) = true)) ∨ (¬ Num.eq (value - Num.trunc value) (0.0 : α)) then
    return none
  let text := Num.fixed 0 value
  return (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) text).toOption

@[nospecialize] def Gen.engine.nkg.whole_real {α : Type} [Num α] (value : α) : (Option String) :=
  Option.map (fun (number : Int) => toString number) ((Gen.engine.nkg.whole_i64 (α := α)) value)

@[nospecialize] def Gen.engine.nkg.sense_of {α : Type} [Num α] (direction : (Option String)) : Gen.engine.nkg.Sense :=
  (let t'1 := direction; match t'1 with | some text => (if ((Rs.eqIgnoreCase text "reverse") = true) then Gen.engine.nkg.Sense.Reverse else (match t'1 with | _ => Gen.engine.nkg.Sense.Forward)) | _ => (match t'1 with | _ => Gen.engine.nkg.Sense.Forward))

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

@[nospecialize] def Gen.engine.nkg.i64_to_f64 {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

@[nospecialize] def Gen.engine.nkg.geocentric_convention {α : Type} [Num α] (method : Int) : (Except String Gen.helmert.HelmertConvention) :=
  match method with | 1031 | 1033 | 1053 | 1065 => .ok Gen.helmert.HelmertConvention.PositionVector | 1032 | 1056 | 1066 => .ok Gen.helmert.HelmertConvention.CoordinateFrame | _ => .error "helmert method"

@[nospecialize] def Gen.engine.nkg.pivot_set {α : Type} [Num α] (px : (Option α)) (py : (Option α)) (pz : (Option α)) : Bool :=
  ((decide (¬ Num.eq (px.getD (0.0 : α)) (0.0 : α))) || (decide (¬ Num.eq (py.getD (0.0 : α)) (0.0 : α)))) || (decide (¬ Num.eq (pz.getD (0.0 : α)) (0.0 : α)))

@[nospecialize] def Gen.engine.nkg.scale_to {α : Type} [Num α] (value : α) (source : (Option α)) (target : α) : (Except String α) := do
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

@[nospecialize] def Gen.engine.nkg.scaled_shift {α : Type} [Num α] (parts : (Gen.engine.nkg.ShiftParts α)) : (Except String (Gen.engine.nkg.Shift α)) := do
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

@[nospecialize] def Gen.engine.nkg.needs_grid {α : Type} [Num α] (definition : String) : Bool := Id.run do
  let folded := Rs.lower definition
  if (((Rs.contains folded (Rs.pStr "grids=")) = true) ∨ ((Rs.contains folded (Rs.pStr "xy_grids=")) = true)) ∨ ((Rs.contains folded (Rs.pStr "z_grids=")) = true) then
    return true
  let NAMES : (Array String) := #["deformation", "gridshift", "hgridshift", "vgridshift", "xyzgridshift", "tinshift", "horner", "defmodel"]
  return (Rs.words folded).any (fun (token : String) => (let token'1 := Rs.trimStartMatches token (Rs.pChar '+'); (Option.map (fun (name : String) => NAMES.contains name) (Rs.stripPrefix token'1 (Rs.pStr "proj="))).getD false))

end ProjModel

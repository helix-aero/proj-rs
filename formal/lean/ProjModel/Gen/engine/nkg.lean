-- Written by formal/extract from src/projections/nkg.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.error
import ProjModel.Gen.helmert

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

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

inductive Gen.engine.nkg.Baked (α : Type) where
  | Helmert (f0 : Gen.engine.nkg.Sense) (f1 : (Gen.engine.nkg.Shift α))
  | Other (f0 : Gen.engine.nkg.Sense) (f1 : (Gen.engine.Operation α))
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

def Gen.engine.nkg.helmert_at {α : Type} [Num α] (shift : (Gen.engine.nkg.Shift α)) (t : α) : (Except Gen.engine.TransformError (Gen.helmert.Helmert α)) := do
  let t_obs := if (((Gen.engine.nkg.Shift.rated (α := α) shift) = true) ∧ ((Num.isFinite t) = true)) ∧ (¬ Num.eq t (0.0 : α)) then t else shift.epoch
  let dt := t_obs - shift.epoch
  let scale := shift.scale + (shift.ds * dt)
  let params := ({ translation_x := shift.tx + (shift.dx * dt), translation_y := shift.ty + (shift.dy * dt), translation_z := shift.tz + (shift.dz * dt), rotation_x_arcsec := shift.rx + (shift.drx * dt), rotation_y_arcsec := shift.ry + (shift.dry * dt), rotation_z_arcsec := shift.rz + (shift.drz * dt), scale_ppm := scale, convention := shift.convention } : (Gen.helmert.HelmertParams α))
  if (((((((scale ≤ (-1.0e6 : α)) ∨ (¬ ((Num.isFinite params.translation_x) = true))) ∨ (¬ ((Num.isFinite params.translation_y) = true))) ∨ (¬ ((Num.isFinite params.translation_z) = true))) ∨ (¬ ((Num.isFinite params.rotation_x_arcsec) = true))) ∨ (¬ ((Num.isFinite params.rotation_y_arcsec) = true))) ∨ (¬ ((Num.isFinite params.rotation_z_arcsec) = true))) ∨ (¬ ((Num.isFinite params.scale_ppm) = true)) then
    throw Gen.engine.TransformError.InvalidCoord
  Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.TransformError.NonFinite) ((Gen.helmert.Helmert.try_new (α := α)) params)

def Gen.engine.nkg.apply_shift {α : Type} [Num α] (shift : (Gen.engine.nkg.Shift α)) (coord : (Gen.engine.Coord α)) (direction : Gen.engine.nkg.Direction) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← (Gen.engine.nkg.helmert_at (α := α)) shift coord.t
  let helmert := t'1
  let (x, y, z) := match direction with | Gen.engine.nkg.Direction.Forward => Gen.helmert.Helmert.apply (α := α) helmert coord.x coord.y coord.z | Gen.engine.nkg.Direction.Inverse => Gen.helmert.Helmert.apply_inverse (α := α) helmert coord.x coord.y coord.z
  return ({ x := x, y := y, z := z, t := coord.t } : (Gen.engine.Coord α))

def Gen.engine.nkg.Baked.forward {α : Type} [Num α] (self : (Gen.engine.nkg.Baked α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  match self with | Gen.engine.nkg.Baked.Helmert Gen.engine.nkg.Sense.Forward shift => (Gen.engine.nkg.apply_shift (α := α)) shift coord Gen.engine.nkg.Direction.Forward | Gen.engine.nkg.Baked.Helmert Gen.engine.nkg.Sense.Reverse shift => (Gen.engine.nkg.apply_shift (α := α)) shift coord Gen.engine.nkg.Direction.Inverse | Gen.engine.nkg.Baked.Other Gen.engine.nkg.Sense.Forward operation => Gen.engine.Operation.forward (α := α) operation coord | Gen.engine.nkg.Baked.Other Gen.engine.nkg.Sense.Reverse operation => Gen.engine.Operation.inverse (α := α) operation coord

def Gen.engine.nkg.Baked.inverse {α : Type} [Num α] (self : (Gen.engine.nkg.Baked α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  match self with | Gen.engine.nkg.Baked.Helmert Gen.engine.nkg.Sense.Forward shift => (Gen.engine.nkg.apply_shift (α := α)) shift coord Gen.engine.nkg.Direction.Inverse | Gen.engine.nkg.Baked.Helmert Gen.engine.nkg.Sense.Reverse shift => (Gen.engine.nkg.apply_shift (α := α)) shift coord Gen.engine.nkg.Direction.Forward | Gen.engine.nkg.Baked.Other Gen.engine.nkg.Sense.Forward operation => Gen.engine.Operation.inverse (α := α) operation coord | Gen.engine.nkg.Baked.Other Gen.engine.nkg.Sense.Reverse operation => Gen.engine.Operation.forward (α := α) operation coord

structure Gen.engine.nkg.Chain (α : Type) where
  links : (Array (Gen.engine.nkg.Baked α))
  a : α
  es : α
deriving Inhabited

def Gen.engine.nkg.Chain.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.nkg.Chain α)) : (α × α) :=
  (self.a, self.es)

def Gen.engine.nkg.Chain.forward {α : Type} [Num α] (self : (Gen.engine.nkg.Chain α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  for link in self.links do
    let t'1 ← Gen.engine.nkg.Baked.forward (α := α) link coord
    coord := t'1
  return coord

def Gen.engine.nkg.Chain.input_kind {α : Type} [Num α] (self : (Gen.engine.nkg.Chain α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

def Gen.engine.nkg.Chain.inverse {α : Type} [Num α] (self : (Gen.engine.nkg.Chain α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  for link in self.links.reverse do
    let t'1 ← Gen.engine.nkg.Baked.inverse (α := α) link coord
    coord := t'1
  return coord

def Gen.engine.nkg.Chain.output_kind {α : Type} [Num α] (self : (Gen.engine.nkg.Chain α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

def Gen.engine.nkg.Chain.toStep {α : Type} [Num α] (self : (Gen.engine.nkg.Chain α)) : (Gen.engine.Step α) where
  forward := Gen.engine.nkg.Chain.forward (α := α) self
  inverse := Gen.engine.nkg.Chain.inverse (α := α) self
  input_kind := Gen.engine.nkg.Chain.input_kind (α := α) self
  output_kind := Gen.engine.nkg.Chain.output_kind (α := α) self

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

def Gen.engine.nkg.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "nkg" then (some #["code"]) else none

def Gen.engine.nkg.geocentric_convention {α : Type} [Num α] (method : Int) : (Except String Gen.helmert.HelmertConvention) :=
  match method with | 1031 | 1033 | 1053 | 1065 => .ok Gen.helmert.HelmertConvention.PositionVector | 1032 | 1056 | 1066 => .ok Gen.helmert.HelmertConvention.CoordinateFrame | _ => .error "helmert method"

def Gen.engine.nkg.i64_to_f64 {α : Type} [Num α] (value : Int) : α :=
  (Num.ofInt value : α)

def Gen.engine.nkg.is_proj_nkg {α : Type} [Num α] (definition : String) : Bool :=
  (Rs.words definition).any (fun (token : String) => (let token'1 := Rs.trimStartMatches token (Rs.pChar '+'); decide (token'1 = "proj=nkg")))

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
  (let t'1 := direction; match t'1 with | .some text => (if ((Rs.eqIgnoreCase text "reverse") = true) then Gen.engine.nkg.Sense.Reverse else (match t'1 with | _ => Gen.engine.nkg.Sense.Forward)) | _ => (match t'1 with | _ => Gen.engine.nkg.Sense.Forward))

def Gen.engine.nkg.strip_urn_prefix {α : Type} [Num α] (text : String) : (Option String) := do
  let PREFIX : String := "urn:ogc:def:"
  let t'1 ← Rs.getStr text 0 (Rs.slen PREFIX)
  let head := t'1
  if (Rs.eqIgnoreCase head PREFIX) then some (Rs.sliceStr text (Rs.slen PREFIX) (Rs.slen text)) else none

def Gen.engine.nkg.unused_frame {α : Type} [Num α] : (Gen.engine.Frame α) :=
  ({ earth := Gen.ellipsoid.Ellipsoid.grs80 (α := α), factor_es := Gen.ellipsoid.Ellipsoid.es' (α := α) (Gen.ellipsoid.Ellipsoid.grs80 (α := α)), factor_one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) (Gen.ellipsoid.Ellipsoid.grs80 (α := α)), lam0 := (0.0 : α), phi0 := (0.0 : α), x0 := (0.0 : α), y0 := (0.0 : α), z0 := (0.0 : α), k0 := (1.0 : α), to_meter := (1.0 : α), fr_meter := (1.0 : α), vto_meter := (1.0 : α), vfr_meter := (1.0 : α), over := false, geoc := false, from_greenwich := (0.0 : α), lon_wrap := none } : (Gen.engine.Frame α))

def Gen.engine.nkg.whole_i64 {α : Type} [Num α] (value : α) : (Option Int) := Id.run do
  if (¬ ((Num.isFinite value) = true)) ∨ (¬ Num.eq (value - Num.trunc value) (0.0 : α)) then
    return none
  let text := Num.fixed 0 value
  return (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) text).toOption

def Gen.engine.nkg.whole_real {α : Type} [Num α] (value : α) : (Option String) :=
  Option.map (fun (number : Int) => toString number) ((Gen.engine.nkg.whole_i64 (α := α)) value)

end ProjModel

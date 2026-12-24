-- Written by formal/extract from src/projections/datum_ops.rs, src/projections/helmert_batch.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.engine.datum_ops

def ARCSEC_TO_RAD {α : Type} [Num α] : α :=
  (Num.pi : α) / ((180.0 : α) * (3600.0 : α))

inductive AngleLaw where
  | Exact
  | Linear
deriving Inhabited, Repr, DecidableEq
def AngleLaw.toIdx : AngleLaw → Int
  | .Exact => 0
  | .Linear => 1

inductive Convention where
  | PositionVector
  | CoordinateFrame
deriving Inhabited, Repr, DecidableEq
def Convention.toIdx : Convention → Int
  | .PositionVector => 0
  | .CoordinateFrame => 1

inductive Law (α : Type) where
  | Spatial (angles : Gen.engine.datum_ops.AngleLaw) (convention : Gen.engine.datum_ops.Convention) (ppm : α) (dppm : α) (rx : α) (ry : α) (rz : α) (drx : α) (dry : α) (drz : α) (px : α) (py : α) (pz : α)
  | Planar (scale : α) (dscale : α) (theta : α) (dtheta : α)
deriving Inhabited

end Gen.engine.datum_ops

namespace Gen.engine.datum_ops.helmert_batch

structure Fixed (α : Type) where
  matrix : (Array (Array α))
  factor : α
  translation : (Array α)
  reference : (Array α)
deriving Inhabited

end Gen.engine.datum_ops.helmert_batch

namespace Gen.engine.datum_ops

structure EpochShift (α : Type) where
  frame : (Gen.engine.Frame α)
  tx : α
  ty : α
  tz : α
  dtx : α
  dty : α
  dtz : α
  t_epoch : α
  law : (Gen.engine.datum_ops.Law α)
  fixed : (Option (Gen.engine.datum_ops.helmert_batch.Fixed α))
deriving Inhabited

def EpochShift.observed_dt {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) (t : α) : α :=
  (let observed := if (Num.isFinite t) = true then t else self.t_epoch; observed - self.t_epoch)

structure PlanarNow (α : Type) where
  tx : α
  ty : α
  scale : α
  theta : α
deriving Inhabited

inductive Sense where
  | Forward
  | Inverse
deriving Inhabited, Repr, DecidableEq
def Sense.toIdx : Sense → Int
  | .Forward => 0
  | .Inverse => 1

structure SpatialNow (α : Type) where
  tx : α
  ty : α
  tz : α
  ppm : α
  rx : α
  ry : α
  rz : α
  px : α
  py : α
  pz : α
  angles : Gen.engine.datum_ops.AngleLaw
  convention : Gen.engine.datum_ops.Convention
deriving Inhabited

def planar_kernel {α : Type} [Num α] (now : (Gen.engine.datum_ops.PlanarNow α)) (x : α) (y : α) (z : α) (sense : Gen.engine.datum_ops.Sense) : (α × α × α) :=
  match sense with | Gen.engine.datum_ops.Sense.Forward => (let cr := (Num.cos now.theta) * now.scale; let sr := (Num.sin now.theta) * now.scale; (((cr * x) + (sr * y)) + now.tx, (((-sr) * x) + (cr * y)) + now.ty, z)) | Gen.engine.datum_ops.Sense.Inverse => (let cr := (Num.cos now.theta) / now.scale; let sr := (Num.sin now.theta) / now.scale; let x := x - now.tx; let y := y - now.ty; ((x * cr) - (y * sr), (x * sr) + (y * cr), z))

def matvec {α : Type} [Num α] (matrix : (Array (Array α))) (x : α) (y : α) (z : α) : (α × α × α) :=
  ((((Rs.idx (Rs.idx matrix (0 : Int)) (0 : Int)) * x) + ((Rs.idx (Rs.idx matrix (0 : Int)) (1 : Int)) * y)) + ((Rs.idx (Rs.idx matrix (0 : Int)) (2 : Int)) * z), (((Rs.idx (Rs.idx matrix (1 : Int)) (0 : Int)) * x) + ((Rs.idx (Rs.idx matrix (1 : Int)) (1 : Int)) * y)) + ((Rs.idx (Rs.idx matrix (1 : Int)) (2 : Int)) * z), (((Rs.idx (Rs.idx matrix (2 : Int)) (0 : Int)) * x) + ((Rs.idx (Rs.idx matrix (2 : Int)) (1 : Int)) * y)) + ((Rs.idx (Rs.idx matrix (2 : Int)) (2 : Int)) * z))

def rotation_matrix {α : Type} [Num α] (rx : α) (ry : α) (rz : α) (angles : Gen.engine.datum_ops.AngleLaw) (convention : Gen.engine.datum_ops.Convention) : (Array (Array α)) := Id.run do
  let (f, t, p) := (rx, ry, rz)
  let mut matrix := match angles with | Gen.engine.datum_ops.AngleLaw.Exact => (let (sf, cf) := (Num.sin f, Num.cos f); let (st, ct) := (Num.sin t, Num.cos t); let (sp, cp) := (Num.sin p, Num.cos p); #[#[ct * cp, (cf * sp) + ((sf * st) * cp), (sf * sp) - ((cf * st) * cp)], #[(-ct) * sp, (cf * cp) - ((sf * st) * sp), (sf * cp) + ((cf * st) * sp)], #[st, (-sf) * ct, cf * ct]]) | Gen.engine.datum_ops.AngleLaw.Linear => #[#[(1.0 : α), p, -t], #[-p, (1.0 : α), f], #[t, -f, (1.0 : α)]]
  if (match convention with | Gen.engine.datum_ops.Convention.PositionVector => true | _ => false) = true then
    matrix := #[#[Rs.idx (Rs.idx matrix (0 : Int)) (0 : Int), Rs.idx (Rs.idx matrix (1 : Int)) (0 : Int), Rs.idx (Rs.idx matrix (2 : Int)) (0 : Int)], #[Rs.idx (Rs.idx matrix (0 : Int)) (1 : Int), Rs.idx (Rs.idx matrix (1 : Int)) (1 : Int), Rs.idx (Rs.idx matrix (2 : Int)) (1 : Int)], #[Rs.idx (Rs.idx matrix (0 : Int)) (2 : Int), Rs.idx (Rs.idx matrix (1 : Int)) (2 : Int), Rs.idx (Rs.idx matrix (2 : Int)) (2 : Int)]]
  return matrix

def spatial_kernel {α : Type} [Num α] (now : (Gen.engine.datum_ops.SpatialNow α)) (x : α) (y : α) (z : α) (sense : Gen.engine.datum_ops.Sense) : (α × α × α) :=
  (let matrix := (Gen.engine.datum_ops.rotation_matrix (α := α)) now.rx now.ry now.rz now.angles now.convention; let factor := (1.0 : α) + (now.ppm * (1.0e-6 : α)); match sense with | Gen.engine.datum_ops.Sense.Forward => (let (x, y, z) := (Gen.engine.datum_ops.matvec (α := α)) matrix (x - now.px) (y - now.py) (z - now.pz); ((factor * x) + now.tx, (factor * y) + now.ty, (factor * z) + now.tz)) | Gen.engine.datum_ops.Sense.Inverse => (let x := (x - now.tx) / factor; let y := (y - now.ty) / factor; let z := (z - now.tz) / factor; (((((Rs.idx (Rs.idx matrix (0 : Int)) (0 : Int)) * x) + ((Rs.idx (Rs.idx matrix (1 : Int)) (0 : Int)) * y)) + ((Rs.idx (Rs.idx matrix (2 : Int)) (0 : Int)) * z)) + now.px, ((((Rs.idx (Rs.idx matrix (0 : Int)) (1 : Int)) * x) + ((Rs.idx (Rs.idx matrix (1 : Int)) (1 : Int)) * y)) + ((Rs.idx (Rs.idx matrix (2 : Int)) (1 : Int)) * z)) + now.py, ((((Rs.idx (Rs.idx matrix (0 : Int)) (2 : Int)) * x) + ((Rs.idx (Rs.idx matrix (1 : Int)) (2 : Int)) * y)) + ((Rs.idx (Rs.idx matrix (2 : Int)) (2 : Int)) * z)) + now.pz)))

def EpochShift.apply {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) (coord : (Gen.engine.Coord α)) (sense : Gen.engine.datum_ops.Sense) : (Gen.engine.Coord α) :=
  (let dt := Gen.engine.datum_ops.EpochShift.observed_dt (α := α) self coord.t; let (x, y, z) := match self.law with | Gen.engine.datum_ops.Law.Planar scale dscale theta dtheta => (let now := ({ tx := self.tx, ty := self.ty, scale := scale + (dscale * dt), theta := theta + (dtheta * dt) } : (Gen.engine.datum_ops.PlanarNow α)); match sense with | Gen.engine.datum_ops.Sense.Forward => (let (x, y, z) := (Gen.engine.datum_ops.planar_kernel (α := α)) now coord.x coord.y coord.z sense; let frame := self.frame; (frame.fr_meter * (x + frame.x0), frame.fr_meter * (y + frame.y0), frame.vfr_meter * (z + frame.z0))) | Gen.engine.datum_ops.Sense.Inverse => (let frame := self.frame; (Gen.engine.datum_ops.planar_kernel (α := α)) now ((frame.to_meter * coord.x) - frame.x0) ((frame.to_meter * coord.y) - frame.y0) ((frame.vto_meter * coord.z) - frame.z0) sense)) | Gen.engine.datum_ops.Law.Spatial angles convention ppm dppm rx ry rz drx dry drz px py pz => (let now := ({ tx := self.tx + (self.dtx * dt), ty := self.ty + (self.dty * dt), tz := self.tz + (self.dtz * dt), ppm := ppm + (dppm * dt), rx := rx + (drx * dt), ry := ry + (dry * dt), rz := rz + (drz * dt), px := px, py := py, pz := pz, angles := angles, convention := convention } : (Gen.engine.datum_ops.SpatialNow α)); let meter := match sense with | Gen.engine.datum_ops.Sense.Forward => (1.0 : α) | Gen.engine.datum_ops.Sense.Inverse => self.frame.to_meter; let (x, y, z) := (Gen.engine.datum_ops.spatial_kernel (α := α)) now (meter * coord.x) (meter * coord.y) (meter * coord.z) sense; match sense with | Gen.engine.datum_ops.Sense.Forward => (let out := self.frame.fr_meter; (out * x, out * y, out * z)) | Gen.engine.datum_ops.Sense.Inverse => (x, y, z)); ({ x := x, y := y, z := z, t := coord.t } : (Gen.engine.Coord α)))

def EpochShift.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

def EpochShift.forward {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok (Gen.engine.datum_ops.EpochShift.apply (α := α) self coord Gen.engine.datum_ops.Sense.Forward)

def EpochShift.input_kind {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) : Gen.engine.IoKind :=
  match self.law with | Gen.engine.datum_ops.Law.Planar _ _ _ _ => Gen.engine.IoKind.Projected | Gen.engine.datum_ops.Law.Spatial _ _ _ _ _ _ _ _ _ _ _ _ _ => Gen.engine.IoKind.Cartesian

def EpochShift.inverse {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  .ok (Gen.engine.datum_ops.EpochShift.apply (α := α) self coord Gen.engine.datum_ops.Sense.Inverse)

end Gen.engine.datum_ops

namespace Gen.engine.datum_ops.helmert_batch

def Fixed.new {α : Type} [Num α] (shift : (Gen.engine.datum_ops.EpochShift α)) : (Option (Gen.engine.datum_ops.helmert_batch.Fixed α)) := Id.run do
  let Gen.engine.datum_ops.Law.Spatial angles convention ppm dppm rx ry rz drx dry drz px py pz := shift.law
    | return none
  let rates := #[shift.dtx, shift.dty, shift.dtz, dppm, drx, dry, drz]
  if ((rates.any (fun (rate : α) => decide (¬ Num.eq rate (0.0 : α)))) = true) ∨ (¬ ((Num.isFinite shift.t_epoch) = true)) then
    return none
  return some ({ matrix := (Gen.engine.datum_ops.rotation_matrix (α := α)) rx ry rz angles convention, factor := (1.0 : α) + (ppm * (1.0e-6 : α)), translation := #[shift.tx, shift.ty, shift.tz], reference := #[px, py, pz] } : (Gen.engine.datum_ops.helmert_batch.Fixed α))

end Gen.engine.datum_ops.helmert_batch

namespace Gen.engine.datum_ops

def EpochShift.new {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (translation : (Array α)) (rate : (Array α)) (t_epoch : α) (law : (Gen.engine.datum_ops.Law α)) : (Gen.engine.datum_ops.EpochShift α) := Id.run do
  let mut shift := ({ frame := frame, tx := Rs.idx translation (0 : Int), ty := Rs.idx translation (1 : Int), tz := Rs.idx translation (2 : Int), dtx := Rs.idx rate (0 : Int), dty := Rs.idx rate (1 : Int), dtz := Rs.idx rate (2 : Int), t_epoch := t_epoch, law := law, fixed := none } : (Gen.engine.datum_ops.EpochShift α))
  shift := ({ shift with fixed := (Gen.engine.datum_ops.helmert_batch.Fixed.new (α := α)) shift } : (Gen.engine.datum_ops.EpochShift α))
  return shift

def EpochShift.output_kind {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) : Gen.engine.IoKind :=
  Gen.engine.datum_ops.EpochShift.input_kind (α := α) self

def EpochShift.toStep {α : Type} [Num α] (self : (Gen.engine.datum_ops.EpochShift α)) : (Gen.engine.Step α) where
  forward := Gen.engine.datum_ops.EpochShift.forward (α := α) self
  inverse := Gen.engine.datum_ops.EpochShift.inverse (α := α) self
  input_kind := Gen.engine.datum_ops.EpochShift.input_kind (α := α) self
  output_kind := Gen.engine.datum_ops.EpochShift.output_kind (α := α) self

def HELMERT_KEYS {α : Type} [Num α] : (Array String) :=
  #["x", "y", "z", "rx", "ry", "rz",
    "s", "convention", "exact", "theta", "dx", "dy",
    "dz", "drx", "dry", "drz", "ds", "dtheta",
    "t_epoch", "towgs84", "transpose"]

def MOLOBADEKAS_KEYS {α : Type} [Num α] : (Array String) :=
  #["x", "y", "z", "rx", "ry", "rz",
    "s", "convention", "exact", "px", "py", "pz"]

def MOLODENSKY_KEYS {α : Type} [Num α] : (Array String) :=
  #["dx", "dy", "dz", "da", "df", "abridged"]

inductive MolodenskyForm where
  | Standard
  | Abridged
deriving Inhabited, Repr, DecidableEq
def MolodenskyForm.toIdx : MolodenskyForm → Int
  | .Standard => 0
  | .Abridged => 1

structure Molodensky (α : Type) where
  frame : (Gen.engine.Frame α)
  dx : α
  dy : α
  dz : α
  da : α
  df : α
  form : Gen.engine.datum_ops.MolodenskyForm
deriving Inhabited

def Molodensky.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.datum_ops.Molodensky α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

def Molodensky.input_kind {α : Type} [Num α] (self : (Gen.engine.datum_ops.Molodensky α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def Molodensky.output_kind {α : Type} [Num α] (self : (Gen.engine.datum_ops.Molodensky α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

inductive Switch where
  | Off
  | On
deriving Inhabited, Repr, DecidableEq
def Switch.toIdx : Switch → Int
  | .Off => 0
  | .On => 1

structure WebMerc where
deriving Inhabited, Repr, DecidableEq

def WebMerc.forward {α : Type} [Num α] (self : Gen.engine.datum_ops.WebMerc) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let y := Num.asinh (Num.tan phi)
  if (¬ ((Num.isFinite lam) = true)) ∨ (¬ ((Num.isFinite y) = true)) then
    throw Gen.engine.TransformError.OutsideDomain
  return (lam, y)

def WebMerc.inverse {α : Type} [Num α] (self : Gen.engine.datum_ops.WebMerc) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let phi := Num.atan (Num.sinh y)
  if (¬ ((Num.isFinite x) = true)) ∨ (¬ ((Num.isFinite phi) = true)) then
    throw Gen.engine.TransformError.OutsideDomain
  return (x, phi)

def invalid_convention {α : Type} [Num α] : Gen.engine.CreateError :=
  (Gen.engine.CreateError.illegal "helmert: invalid value for 'convention' argument")

def convention_of {α : Type} [Num α] (params : (Gen.engine.Params α)) (helmert_towgs84 : Bool) : (Except Gen.engine.CreateError Gen.engine.datum_ops.Convention) := do
  let mut t'1 : Gen.engine.datum_ops.Convention := default
  let t'2 := Gen.engine.Params.text params "convention"
  if (let None := t'2; (Gen.engine.Params.flag params "convention") = true) then
    let None := t'2
    throw (Gen.engine.datum_ops.invalid_convention (α := α))
  else
    let None := t'2
    throw (Gen.engine.CreateError.missing "helmert: missing 'convention' argument")
  let convention := t'1
  if ((helmert_towgs84 = true) ∧ ((Gen.engine.Params.flag params "towgs84") = true)) ∧ ((match convention with | Gen.engine.datum_ops.Convention.CoordinateFrame => true | _ => false) = true) then
    throw (Gen.engine.CreateError.illegal "helmert: towgs84 should only be used with convention=position_vector")
  return convention

def extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "helmert" => some (Gen.engine.datum_ops.HELMERT_KEYS (α := α) : (Array String)) | "molodensky" => some (Gen.engine.datum_ops.MOLODENSKY_KEYS (α := α) : (Array String)) | "molobadekas" => some (Gen.engine.datum_ops.MOLOBADEKAS_KEYS (α := α) : (Array String)) | "webmerc" => some #[] | _ => none

def key_name {α : Type} [Num α] (key : String) : String :=
  match key with | "x" => "x" | "y" => "y" | "z" => "z" | "rx" => "rx" | "ry" => "ry" | "rz" => "rz" | "s" => "s" | "convention" => "convention" | "exact" => "exact" | "theta" => "theta" | "dx" => "dx" | "dy" => "dy" | "dz" => "dz" | "drx" => "drx" | "dry" => "dry" | "drz" => "drz" | "ds" => "ds" | "dtheta" => "dtheta" | "t_epoch" => "t_epoch" | "towgs84" => "towgs84" | "transpose" => "transpose" | "px" => "px" | "py" => "py" | "pz" => "pz" | "da" => "da" | "df" => "df" | "abridged" => "abridged" | _ => "parameter"

def meridian {α : Type} [Num α] (a : α) (es : α) (phi : α) : α := Id.run do
  if Num.eq es (0.0 : α) then
    return a
  if Num.eq phi (0.0 : α) then
    return a * ((1.0 : α) - es)
  if Num.eq (Num.abs phi) (Rs.fracPi2 : α) then
    return a / (Num.sqrt ((1.0 : α) - es))
  let s := Num.sin phi
  let denom := (1.0 : α) - ((es * s) * s)
  return (a * ((1.0 : α) - es)) / (Num.powf denom (1.5 : α))

def optional_number {α : Type} [Num α] (params : (Gen.engine.Params α)) (key : String) : (Except Gen.engine.CreateError α) := do
  if ¬ ((Gen.engine.Params.flag params key) = true) then
    return (0.0 : α)
  let t'1 ← Gen.engine.Params.number params key
  let value := t'1.getD (0.0 : α)
  if ¬ ((Num.isFinite value) = true) then
    throw (Gen.engine.CreateError.IllegalValue ((Gen.engine.datum_ops.key_name (α := α)) key))
  return value

def prime_vertical {α : Type} [Num α] (a : α) (es : α) (phi : α) : α := Id.run do
  if Num.eq es (0.0 : α) then
    return a
  let s := Num.sin phi
  return a / (Num.sqrt ((1.0 : α) - ((es * s) * s)))

def required_number {α : Type} [Num α] (params : (Gen.engine.Params α)) (key : String) : (Except Gen.engine.CreateError α) := do
  if ¬ ((Gen.engine.Params.flag params key) = true) then
    throw (Gen.engine.CreateError.missing "missing {key}")
  (Gen.engine.datum_ops.optional_number (α := α)) params key

end Gen.engine.datum_ops

namespace Gen.engine.datum_ops.helmert_batch

def CHUNK {α : Type} [Num α] : Int :=
  (256 : Int)

def Fixed.forward {α : Type} [Num α] (self : (Gen.engine.datum_ops.helmert_batch.Fixed α)) (x : α) (y : α) (z : α) : (α × α × α) :=
  (let m := self.matrix; let (u, v, w) := (x - (Rs.idx self.reference (0 : Int)), y - (Rs.idx self.reference (1 : Int)), z - (Rs.idx self.reference (2 : Int))); let rotated := ((((Rs.idx (Rs.idx m (0 : Int)) (0 : Int)) * u) + ((Rs.idx (Rs.idx m (0 : Int)) (1 : Int)) * v)) + ((Rs.idx (Rs.idx m (0 : Int)) (2 : Int)) * w), (((Rs.idx (Rs.idx m (1 : Int)) (0 : Int)) * u) + ((Rs.idx (Rs.idx m (1 : Int)) (1 : Int)) * v)) + ((Rs.idx (Rs.idx m (1 : Int)) (2 : Int)) * w), (((Rs.idx (Rs.idx m (2 : Int)) (0 : Int)) * u) + ((Rs.idx (Rs.idx m (2 : Int)) (1 : Int)) * v)) + ((Rs.idx (Rs.idx m (2 : Int)) (2 : Int)) * w)); ((self.factor * rotated.1) + (Rs.idx self.translation (0 : Int)), (self.factor * rotated.2.1) + (Rs.idx self.translation (1 : Int)), (self.factor * rotated.2.2) + (Rs.idx self.translation (2 : Int))))

def Fixed.inverse {α : Type} [Num α] (self : (Gen.engine.datum_ops.helmert_batch.Fixed α)) (x : α) (y : α) (z : α) : (α × α × α) :=
  (let m := self.matrix; let u := (x - (Rs.idx self.translation (0 : Int))) / self.factor; let v := (y - (Rs.idx self.translation (1 : Int))) / self.factor; let w := (z - (Rs.idx self.translation (2 : Int))) / self.factor; (((((Rs.idx (Rs.idx m (0 : Int)) (0 : Int)) * u) + ((Rs.idx (Rs.idx m (1 : Int)) (0 : Int)) * v)) + ((Rs.idx (Rs.idx m (2 : Int)) (0 : Int)) * w)) + (Rs.idx self.reference (0 : Int)), ((((Rs.idx (Rs.idx m (0 : Int)) (1 : Int)) * u) + ((Rs.idx (Rs.idx m (1 : Int)) (1 : Int)) * v)) + ((Rs.idx (Rs.idx m (2 : Int)) (1 : Int)) * w)) + (Rs.idx self.reference (1 : Int)), ((((Rs.idx (Rs.idx m (0 : Int)) (2 : Int)) * u) + ((Rs.idx (Rs.idx m (1 : Int)) (2 : Int)) * v)) + ((Rs.idx (Rs.idx m (2 : Int)) (2 : Int)) * w)) + (Rs.idx self.reference (2 : Int))))

structure Forward (α : Type) where
  f0 : (Gen.engine.datum_ops.helmert_batch.Fixed α)
deriving Inhabited

def Forward.point {α : Type} [Num α] (self : (Gen.engine.datum_ops.helmert_batch.Forward α)) (x : α) (y : α) (z : α) : (α × α × α) :=
  Gen.engine.datum_ops.helmert_batch.Fixed.forward (α := α) self.f0 x y z

structure Inverse (α : Type) where
  f0 : (Gen.engine.datum_ops.helmert_batch.Fixed α)
deriving Inhabited

def Inverse.point {α : Type} [Num α] (self : (Gen.engine.datum_ops.helmert_batch.Inverse α)) (x : α) (y : α) (z : α) : (α × α × α) :=
  Gen.engine.datum_ops.helmert_batch.Fixed.inverse (α := α) self.f0 x y z

end Gen.engine.datum_ops.helmert_batch

end ProjModel

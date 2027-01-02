-- Written by formal/extract from src/projections/datum_ops.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.engine.datum_ops.WebMerc where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.engine.datum_ops.ARCSEC_TO_RAD {α : Type} [Num α] : α :=
  (Num.pi : α) / ((180.0 : α) * (3600.0 : α))

inductive Gen.engine.datum_ops.AngleLaw where
  | Exact
  | Linear
deriving Inhabited, Repr, DecidableEq
def Gen.engine.datum_ops.AngleLaw.toIdx : Gen.engine.datum_ops.AngleLaw → Int
  | .Exact => 0
  | .Linear => 1

inductive Gen.engine.datum_ops.Convention where
  | PositionVector
  | CoordinateFrame
deriving Inhabited, Repr, DecidableEq
def Gen.engine.datum_ops.Convention.toIdx : Gen.engine.datum_ops.Convention → Int
  | .PositionVector => 0
  | .CoordinateFrame => 1

inductive Gen.engine.datum_ops.Law (α : Type) where
  | Spatial (angles : Gen.engine.datum_ops.AngleLaw) (convention : Gen.engine.datum_ops.Convention) (ppm : α) (dppm : α) (rx : α) (ry : α) (rz : α) (drx : α) (dry : α) (drz : α) (px : α) (py : α) (pz : α)
  | Planar (scale : α) (dscale : α) (theta : α) (dtheta : α)
deriving Inhabited

@[nospecialize] def Gen.engine.datum_ops.rotation_matrix {α : Type} [Num α] (rx : α) (ry : α) (rz : α) (angles : Gen.engine.datum_ops.AngleLaw) (convention : Gen.engine.datum_ops.Convention) : (Array (Array α)) := Id.run do
  let (f, t, p) := (rx, ry, rz)
  let mut matrix := match angles with | Gen.engine.datum_ops.AngleLaw.Exact => (let (sf, cf) := (Num.sin f, Num.cos f); let (st, ct) := (Num.sin t, Num.cos t); let (sp, cp) := (Num.sin p, Num.cos p); #[#[ct * cp, (cf * sp) + ((sf * st) * cp), (sf * sp) - ((cf * st) * cp)], #[(-ct) * sp, (cf * cp) - ((sf * st) * sp), (sf * cp) + ((cf * st) * sp)], #[st, (-sf) * ct, cf * ct]]) | Gen.engine.datum_ops.AngleLaw.Linear => #[#[(1.0 : α), p, -t], #[-p, (1.0 : α), f], #[t, -f, (1.0 : α)]]
  if (match convention with | Gen.engine.datum_ops.Convention.PositionVector => true | _ => false) = true then
    matrix := #[#[Rs.idx (Rs.idx matrix (0 : Int)) (0 : Int), Rs.idx (Rs.idx matrix (1 : Int)) (0 : Int), Rs.idx (Rs.idx matrix (2 : Int)) (0 : Int)], #[Rs.idx (Rs.idx matrix (0 : Int)) (1 : Int), Rs.idx (Rs.idx matrix (1 : Int)) (1 : Int), Rs.idx (Rs.idx matrix (2 : Int)) (1 : Int)], #[Rs.idx (Rs.idx matrix (0 : Int)) (2 : Int), Rs.idx (Rs.idx matrix (1 : Int)) (2 : Int), Rs.idx (Rs.idx matrix (2 : Int)) (2 : Int)]]
  return matrix

structure Gen.engine.datum_ops.PlanarNow (α : Type) where
  tx : α
  ty : α
  scale : α
  theta : α
deriving Inhabited

inductive Gen.engine.datum_ops.Sense where
  | Forward
  | Inverse
deriving Inhabited, Repr, DecidableEq
def Gen.engine.datum_ops.Sense.toIdx : Gen.engine.datum_ops.Sense → Int
  | .Forward => 0
  | .Inverse => 1

structure Gen.engine.datum_ops.SpatialNow (α : Type) where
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

@[nospecialize] def Gen.engine.datum_ops.planar_kernel {α : Type} [Num α] (now : (Gen.engine.datum_ops.PlanarNow α)) (x : α) (y : α) (z : α) (sense : Gen.engine.datum_ops.Sense) : (α × α × α) :=
  match sense with | Gen.engine.datum_ops.Sense.Forward => (let cr := (Num.cos now.theta) * now.scale; let sr := (Num.sin now.theta) * now.scale; (((cr * x) + (sr * y)) + now.tx, (((-sr) * x) + (cr * y)) + now.ty, z)) | Gen.engine.datum_ops.Sense.Inverse => (let cr := (Num.cos now.theta) / now.scale; let sr := (Num.sin now.theta) / now.scale; let x'1 := x - now.tx; let y'2 := y - now.ty; ((x'1 * cr) - (y'2 * sr), (x'1 * sr) + (y'2 * cr), z))

@[nospecialize] def Gen.engine.datum_ops.matvec {α : Type} [Num α] (matrix : (Array (Array α))) (x : α) (y : α) (z : α) : (α × α × α) :=
  ((((Rs.idx (Rs.idx matrix (0 : Int)) (0 : Int)) * x) + ((Rs.idx (Rs.idx matrix (0 : Int)) (1 : Int)) * y)) + ((Rs.idx (Rs.idx matrix (0 : Int)) (2 : Int)) * z), (((Rs.idx (Rs.idx matrix (1 : Int)) (0 : Int)) * x) + ((Rs.idx (Rs.idx matrix (1 : Int)) (1 : Int)) * y)) + ((Rs.idx (Rs.idx matrix (1 : Int)) (2 : Int)) * z), (((Rs.idx (Rs.idx matrix (2 : Int)) (0 : Int)) * x) + ((Rs.idx (Rs.idx matrix (2 : Int)) (1 : Int)) * y)) + ((Rs.idx (Rs.idx matrix (2 : Int)) (2 : Int)) * z))

@[nospecialize] def Gen.engine.datum_ops.spatial_kernel {α : Type} [Num α] (now : (Gen.engine.datum_ops.SpatialNow α)) (x : α) (y : α) (z : α) (sense : Gen.engine.datum_ops.Sense) : (α × α × α) :=
  (let matrix := (Gen.engine.datum_ops.rotation_matrix (α := α)) now.rx now.ry now.rz now.angles now.convention; let factor := (1.0 : α) + (now.ppm * (1.0e-6 : α)); match sense with | Gen.engine.datum_ops.Sense.Forward => (let (x'1, y'2, z'3) := (Gen.engine.datum_ops.matvec (α := α)) matrix (x - now.px) (y - now.py) (z - now.pz); ((factor * x'1) + now.tx, (factor * y'2) + now.ty, (factor * z'3) + now.tz)) | Gen.engine.datum_ops.Sense.Inverse => (let x'4 := (x - now.tx) / factor; let y'5 := (y - now.ty) / factor; let z'6 := (z - now.tz) / factor; (((((Rs.idx (Rs.idx matrix (0 : Int)) (0 : Int)) * x'4) + ((Rs.idx (Rs.idx matrix (1 : Int)) (0 : Int)) * y'5)) + ((Rs.idx (Rs.idx matrix (2 : Int)) (0 : Int)) * z'6)) + now.px, ((((Rs.idx (Rs.idx matrix (0 : Int)) (1 : Int)) * x'4) + ((Rs.idx (Rs.idx matrix (1 : Int)) (1 : Int)) * y'5)) + ((Rs.idx (Rs.idx matrix (2 : Int)) (1 : Int)) * z'6)) + now.py, ((((Rs.idx (Rs.idx matrix (0 : Int)) (2 : Int)) * x'4) + ((Rs.idx (Rs.idx matrix (1 : Int)) (2 : Int)) * y'5)) + ((Rs.idx (Rs.idx matrix (2 : Int)) (2 : Int)) * z'6)) + now.pz)))

inductive Gen.engine.datum_ops.Switch where
  | Off
  | On
deriving Inhabited, Repr, DecidableEq
def Gen.engine.datum_ops.Switch.toIdx : Gen.engine.datum_ops.Switch → Int
  | .Off => 0
  | .On => 1

@[nospecialize] def Gen.engine.datum_ops.key_name {α : Type} [Num α] (key : String) : String :=
  match key with | "x" => "x" | "y" => "y" | "z" => "z" | "rx" => "rx" | "ry" => "ry" | "rz" => "rz" | "s" => "s" | "convention" => "convention" | "exact" => "exact" | "theta" => "theta" | "dx" => "dx" | "dy" => "dy" | "dz" => "dz" | "drx" => "drx" | "dry" => "dry" | "drz" => "drz" | "ds" => "ds" | "dtheta" => "dtheta" | "t_epoch" => "t_epoch" | "towgs84" => "towgs84" | "transpose" => "transpose" | "px" => "px" | "py" => "py" | "pz" => "pz" | "da" => "da" | "df" => "df" | "abridged" => "abridged" | _ => "parameter"

inductive Gen.engine.datum_ops.MolodenskyForm where
  | Standard
  | Abridged
deriving Inhabited, Repr, DecidableEq
def Gen.engine.datum_ops.MolodenskyForm.toIdx : Gen.engine.datum_ops.MolodenskyForm → Int
  | .Standard => 0
  | .Abridged => 1

@[nospecialize] def Gen.engine.datum_ops.meridian {α : Type} [Num α] (a : α) (es : α) (phi : α) : α := Id.run do
  if Num.eq es (0.0 : α) then
    return a
  if Num.eq phi (0.0 : α) then
    return a * ((1.0 : α) - es)
  if Num.eq (Num.abs phi) (Rs.fracPi2 : α) then
    return a / (Num.sqrt ((1.0 : α) - es))
  let s := Num.sin phi
  let denom := (1.0 : α) - ((es * s) * s)
  return (a * ((1.0 : α) - es)) / (Num.powf denom (1.5 : α))

@[nospecialize] def Gen.engine.datum_ops.prime_vertical {α : Type} [Num α] (a : α) (es : α) (phi : α) : α := Id.run do
  if Num.eq es (0.0 : α) then
    return a
  let s := Num.sin phi
  return a / (Num.sqrt ((1.0 : α) - ((es * s) * s)))

@[nospecialize] def Gen.engine.datum_ops.HELMERT_KEYS {α : Type} [Num α] : (Array String) :=
  #["x", "y", "z", "rx", "ry", "rz",
    "s", "convention", "exact", "theta", "dx", "dy",
    "dz", "drx", "dry", "drz", "ds", "dtheta",
    "t_epoch", "towgs84", "transpose"]

@[nospecialize] def Gen.engine.datum_ops.MOLOBADEKAS_KEYS {α : Type} [Num α] : (Array String) :=
  #["x", "y", "z", "rx", "ry", "rz",
    "s", "convention", "exact", "px", "py", "pz"]

@[nospecialize] def Gen.engine.datum_ops.MOLODENSKY_KEYS {α : Type} [Num α] : (Array String) :=
  #["dx", "dy", "dz", "da", "df", "abridged"]

@[nospecialize] def Gen.engine.datum_ops.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  match name with | "helmert" => some (Gen.engine.datum_ops.HELMERT_KEYS (α := α) : (Array String)) | "molodensky" => some (Gen.engine.datum_ops.MOLODENSKY_KEYS (α := α) : (Array String)) | "molobadekas" => some (Gen.engine.datum_ops.MOLOBADEKAS_KEYS (α := α) : (Array String)) | "webmerc" => some #[] | _ => none

end ProjModel

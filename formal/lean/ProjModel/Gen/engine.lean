-- Written by formal/extract from src/engine.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.angle
import ProjModel.Gen.coord
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.errno
import ProjModel.Gen.error
import ProjModel.Gen.fmath
import ProjModel.Gen.lcc
import ProjModel.Gen.merc
import ProjModel.Gen.tmerc
import ProjModel.Gen.tmerc_approx

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.engine

inductive TransformError where
  | OutsideDomain
  | OutsideGrid
  | MissingTime
  | NoInverse
  | InvalidCoord
  | NonFinite
  | NetworkUnavailable
deriving Inhabited, Repr, DecidableEq
def TransformError.toIdx : TransformError → Int
  | .OutsideDomain => 0
  | .OutsideGrid => 1
  | .MissingTime => 2
  | .NoInverse => 3
  | .InvalidCoord => 4
  | .NonFinite => 5
  | .NetworkUnavailable => 6

structure Coord (α : Type) where
  x : α
  y : α
  z : α
  t : α
deriving Inhabited

inductive CreateError where
  | UnknownProj (f0 : String)
  | UnknownParameter (f0 : String)
  | IllegalValue (f0 : String)
  | MissingArgument (f0 : String)
  | Unsupported (f0 : String)
  | NoInverse (f0 : String)
  | Rejected (code : Int) (text : String)
  | NoShape
  | Syntax (f0 : String)
deriving Inhabited, Repr, DecidableEq

def BATCH_CHUNK {α : Type} [Num α] : Int :=
  (256 : Int)

structure Frame (α : Type) where
  earth : (Gen.ellipsoid.Ellipsoid α)
  factor_es : α
  factor_one_es : α
  lam0 : α
  phi0 : α
  x0 : α
  y0 : α
  z0 : α
  k0 : α
  to_meter : α
  fr_meter : α
  vto_meter : α
  vfr_meter : α
  over : Bool
  geoc : Bool
  from_greenwich : α
  lon_wrap : (Option α)
deriving Inhabited

structure Item where
  key : String
  value : (Option String)
  text : String
  visible : Bool
  used : Bool
deriving Inhabited, Repr, DecidableEq

structure Params where
  items : (Array Gen.engine.Item)
deriving Inhabited, Repr, DecidableEq

inductive IoKind where
  | Angular
  | Degrees
  | Projected
  | Cartesian
  | Any
deriving Inhabited, Repr, DecidableEq
def IoKind.toIdx : IoKind → Int
  | .Angular => 0
  | .Degrees => 1
  | .Projected => 2
  | .Cartesian => 3
  | .Any => 4

/-- `dyn Step`: a built operation is what it computes. -/
structure Step (α : Type) where
  forward : Coord α → Except TransformError (Coord α)
  inverse : Coord α → Except TransformError (Coord α)
  input_kind : IoKind := default
  output_kind : IoKind := default
  computes_height : Bool := false
instance {α : Type} : Inhabited (Step α) :=
  ⟨{ forward := fun _ => .error default, inverse := fun _ => .error default }⟩

structure Built (α : Type) where
  name : String
  keys : (Array String)
  build : (Gen.engine.Params → (Gen.engine.Frame α) → (Except Gen.engine.CreateError (Gen.engine.Step α)))
deriving Inhabited

structure CartStep (α : Type) where
  frame : (Gen.engine.Frame α)
deriving Inhabited

def CartStep.computes_height {α : Type} [Num α] (self : (Gen.engine.CartStep α)) : Bool :=
  true

def CartStep.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.CartStep α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

def geodetic_to_cartesian {α : Type} [Num α] (earth : (Gen.ellipsoid.Ellipsoid α)) (lam : α) (phi : α) (height : α) : (α × α × α) :=
  (let sinphi := Num.sin phi; let cosphi := Num.cos phi; let n := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) earth) (0.0 : α) then (Gen.ellipsoid.Ellipsoid.a' (α := α) earth) else ((Gen.ellipsoid.Ellipsoid.a' (α := α) earth) / (Num.sqrt ((1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) earth) * sinphi) * sinphi)))); let x := ((n + height) * cosphi) * (Num.cos lam); let y := ((n + height) * cosphi) * (Num.sin lam); let z := ((n * ((1.0 : α) - (Gen.ellipsoid.Ellipsoid.es' (α := α) earth))) + height) * sinphi; (x, y, z))

def geocentric_to_geographic {α : Type} [Num α] (phi : α) (one_es : α) : α :=
  (let limit := (Rs.fracPi2 : α) - (1.0e-9 : α); if ((phi > limit) ∨ (phi < (-limit))) ∨ (Num.eq one_es (1.0 : α)) then phi else (Num.atan ((Num.tan phi) / one_es)))

def EPS_LAT {α : Type} [Num α] : α :=
  (1.0e-12 : α)

def latitude_gate {α : Type} [Num α] (lat : α) : (Except Gen.engine.TransformError α) := do
  if (Num.abs lat) ≤ (Rs.fracPi2 : α) then
    return lat
  if lat > (0.0 : α) then
    if (lat - (Rs.fracPi2 : α)) > (Gen.engine.EPS_LAT (α := α) : α) then
      throw Gen.engine.TransformError.InvalidCoord
    return (Rs.fracPi2 : α)
  else
    if (lat - (Rs.fracPi2 : α)) < (-(Gen.engine.EPS_LAT (α := α) : α)) then
      throw Gen.engine.TransformError.InvalidCoord
    else
      return -(Rs.fracPi2 : α)

def prepare_forward {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (lon : α) (lat : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lon := lon
  let mut lat := lat
  if (¬ ((Num.isFinite lon) = true)) ∨ (¬ ((Num.isFinite lat) = true)) then
    throw Gen.engine.TransformError.NonFinite
  let t'1 ← (Gen.engine.latitude_gate (α := α)) lat
  lat := t'1
  if (Num.abs lon) > (Num.pi : α) then
    if (Num.abs lon) > (10.0 : α) then
      throw Gen.engine.TransformError.InvalidCoord
    if ¬ (frame.over = true) then
      lon := (Gen.angle.adjlon (α := α)) lon
  if frame.geoc = true then
    lat := (Gen.engine.geocentric_to_geographic (α := α)) lat (Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth)
  lon := (lon - frame.from_greenwich) - frame.lam0
  if ¬ (frame.over = true) then
    lon := (Gen.angle.adjlon (α := α)) lon
  return (lon, lat)

def CartStep.forward {α : Type} [Num α] (self : (Gen.engine.CartStep α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← (Gen.engine.prepare_forward (α := α)) self.frame coord.x coord.y
  let (lam, phi) := t'1
  let (x, y, z) := (Gen.engine.geodetic_to_cartesian (α := α)) self.frame.earth lam phi coord.z
  return ({ x := self.frame.fr_meter * x, y := self.frame.fr_meter * y, z := self.frame.fr_meter * z, t := coord.t } : (Gen.engine.Coord α))

def CartStep.input_kind {α : Type} [Num α] (self : (Gen.engine.CartStep α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def geocentric_radius {α : Type} [Num α] (a : α) (b_div_a : α) (cosphi : α) (sinphi : α) : α :=
  (let cos2 := cosphi * cosphi; let sin2 := sinphi * sinphi; let b2 := b_div_a * b_div_a; let b2sin2 := b2 * sin2; a * (Num.sqrt ((cos2 + (b2 * b2sin2)) / (cos2 + b2sin2))))

def cartesian_to_geodetic {α : Type} [Num α] (earth : (Gen.ellipsoid.Ellipsoid α)) (x : α) (y : α) (z : α) : (α × α × α) :=
  (let x_div := x * (Gen.ellipsoid.Ellipsoid.ra' (α := α) earth); let y_div := y * (Gen.ellipsoid.Ellipsoid.ra' (α := α) earth); let z_div := z * (Gen.ellipsoid.Ellipsoid.ra' (α := α) earth); let p_div := Num.sqrt ((x_div * x_div) + (y_div * y_div)); let b_div := (1.0 : α) - (Gen.ellipsoid.Ellipsoid.flattening (α := α) earth); let p_b := p_div * b_div; let norm := Num.sqrt ((z_div * z_div) + (p_b * p_b)); let (c, s) := if ¬ Num.eq norm (0.0 : α) then (let inv_norm := (1.0 : α) / norm; (p_b * inv_norm, z_div * inv_norm)) else ((1.0 : α), (0.0 : α)); let y_phi := z_div + (((((Gen.ellipsoid.Ellipsoid.e2s (α := α) earth) * b_div) * s) * s) * s); let x_phi := p_div - ((((Gen.ellipsoid.Ellipsoid.es' (α := α) earth) * c) * c) * c); let norm_phi := Num.sqrt ((y_phi * y_phi) + (x_phi * x_phi)); let (cosphi, sinphi, phi) := if x_phi ≤ (0.0 : α) then (let sign := if z ≥ (0.0 : α) then (1.0 : α) else (-1.0 : α); ((0.0 : α), sign, sign * (Rs.fracPi2 : α))) else (if ¬ Num.eq norm_phi (0.0 : α) then (let inv_norm_phi := (1.0 : α) / norm_phi; let cosphi := x_phi * inv_norm_phi; let sinphi := y_phi * inv_norm_phi; (cosphi, sinphi, Num.atan (y_phi / x_phi))) else ((1.0 : α), (0.0 : α), (0.0 : α))); let lam := Num.atan2 y_div x_div; let height := if cosphi < (1.0e-6 : α) then (let r := (Gen.engine.geocentric_radius (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) earth) b_div cosphi sinphi; (Num.abs z) - r) else (let n := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) earth) (0.0 : α) then (Gen.ellipsoid.Ellipsoid.a' (α := α) earth) else ((Gen.ellipsoid.Ellipsoid.a' (α := α) earth) / (Num.sqrt ((1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) earth) * sinphi) * sinphi)))); (((Gen.ellipsoid.Ellipsoid.a' (α := α) earth) * p_div) / cosphi) - n); (lam, phi, height))

def geographic_to_geocentric {α : Type} [Num α] (phi : α) (one_es : α) : α :=
  (let limit := (Rs.fracPi2 : α) - (1.0e-9 : α); if ((phi > limit) ∨ (phi < (-limit))) ∨ (Num.eq one_es (1.0 : α)) then phi else (Num.atan (one_es * (Num.tan phi))))

def CartStep.inverse {α : Type} [Num α] (self : (Gen.engine.CartStep α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let (lam, phi, z) := (Gen.engine.cartesian_to_geodetic (α := α)) self.frame.earth (self.frame.to_meter * coord.x) (self.frame.to_meter * coord.y) (self.frame.to_meter * coord.z)
  let mut lam := lam
  let mut phi := phi
  lam := (lam + self.frame.from_greenwich) + self.frame.lam0
  if ¬ (self.frame.over = true) then
    lam := (Gen.angle.adjlon (α := α)) lam
  if self.frame.geoc = true then
    phi := (Gen.engine.geographic_to_geocentric (α := α)) phi (Gen.ellipsoid.Ellipsoid.one_es (α := α) self.frame.earth)
  return ({ x := lam, y := phi, z := z, t := coord.t } : (Gen.engine.Coord α))

def CartStep.lam0 {α : Type} [Num α] (self : (Gen.engine.CartStep α)) : α :=
  self.frame.lam0

def CartStep.output_kind {α : Type} [Num α] (self : (Gen.engine.CartStep α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

def CartStep.toStep {α : Type} [Num α] (self : (Gen.engine.CartStep α)) : (Gen.engine.Step α) where
  forward := Gen.engine.CartStep.forward (α := α) self
  inverse := Gen.engine.CartStep.inverse (α := α) self
  input_kind := Gen.engine.CartStep.input_kind (α := α) self
  output_kind := Gen.engine.CartStep.output_kind (α := α) self
  computes_height := Gen.engine.CartStep.computes_height (α := α) self

def CartStep.unit_forward {α : Type} [Num α] (self : (Gen.engine.CartStep α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let (x, y, _) := (Gen.engine.geodetic_to_cartesian (α := α)) self.frame.earth lam phi (0.0 : α); .ok (x, y))

def Coord.beq {α : Type} [Num α] (a b : (Gen.engine.Coord α)) : Bool :=
  (decide (Num.eq a.x b.x)) && (decide (Num.eq a.y b.y)) && (decide (Num.eq a.z b.z)) && (decide (Num.eq a.t b.t))

def Coord.xy {α : Type} [Num α] (x : α) (y : α) : (Gen.engine.Coord α) :=
  ({ x := x, y := y, z := (0.0 : α), t := (0.0 : α) } : (Gen.engine.Coord α))

def CreateError.rejected {α : Type} [Num α] (code : Int) (text : String) : Gen.engine.CreateError :=
  Gen.engine.CreateError.Rejected code text

def CreateError.file {α : Type} [Num α] (text : String) : Gen.engine.CreateError :=
  (Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID (α := α) : Int) text

def CreateError.illegal {α : Type} [Num α] (text : String) : Gen.engine.CreateError :=
  (Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int) text

def CreateError.is_missing_file {α : Type} [Num α] (self : Gen.engine.CreateError) : Bool :=
  match self with | Gen.engine.CreateError.Unsupported what => decide (what = "grid") | Gen.engine.CreateError.Rejected code _ => decide (code = (Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID (α := α) : Int)) | _ => false

def CreateError.missing {α : Type} [Num α] (text : String) : Gen.engine.CreateError :=
  (Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_MISSING_ARG (α := α) : Int) text

inductive DatumMode where
  | Shift
  | Projection
deriving Inhabited, Repr, DecidableEq
def DatumMode.toIdx : DatumMode → Int
  | .Shift => 0
  | .Projection => 1

inductive DatumShift where
  | None
  | Towgs84 (f0 : String)
  | Nadgrids (f0 : String)
deriving Inhabited, Repr, DecidableEq

def GLOBAL_KEYS {α : Type} [Num α] : (Array String) :=
  #["proj", "ellps", "datum", "a", "b", "rf",
    "f", "es", "e", "R", "r_a", "R_A",
    "R_V", "R_a", "R_g", "R_h", "R_lat_a", "R_lat_g",
    "R_C", "lon_0", "lat_0", "x_0", "y_0", "z_0",
    "t_0", "k", "k_0", "units", "to_meter", "vunits",
    "vto_meter", "no_defs", "nodefs", "wktext", "type", "pm",
    "axis", "over", "geoc", "lon_wrap", "inv", "omit_fwd",
    "omit_inv", "step", "towgs84", "nadgrids", "geoidgrids"]

structure GeocentIdentity (α : Type) where
  frame : (Gen.engine.Frame α)
deriving Inhabited

def GeocentIdentity.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

def GeocentIdentity.forward {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← (Gen.engine.prepare_forward (α := α)) self.frame coord.x coord.y
  let (lam, phi) := t'1
  return ({ x := self.frame.fr_meter * lam, y := self.frame.fr_meter * phi, z := self.frame.fr_meter * coord.z, t := coord.t } : (Gen.engine.Coord α))

def GeocentIdentity.input_kind {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def GeocentIdentity.inverse {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut phi := self.frame.to_meter * coord.y
  if self.frame.geoc = true then
    phi := (Gen.engine.geographic_to_geocentric (α := α)) phi (Gen.ellipsoid.Ellipsoid.one_es (α := α) self.frame.earth)
  let mut lam := ((self.frame.to_meter * coord.x) + self.frame.from_greenwich) + self.frame.lam0
  if ¬ (self.frame.over = true) then
    lam := (Gen.angle.adjlon (α := α)) lam
  return ({ x := lam, y := phi, z := (self.frame.vto_meter * (self.frame.to_meter * coord.z)) - self.frame.z0, t := coord.t } : (Gen.engine.Coord α))

def GeocentIdentity.lam0 {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) : α :=
  self.frame.lam0

def GeocentIdentity.output_kind {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

def GeocentIdentity.toStep {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) : (Gen.engine.Step α) where
  forward := Gen.engine.GeocentIdentity.forward (α := α) self
  inverse := Gen.engine.GeocentIdentity.inverse (α := α) self
  input_kind := Gen.engine.GeocentIdentity.input_kind (α := α) self
  output_kind := Gen.engine.GeocentIdentity.output_kind (α := α) self

def GeocentIdentity.unit_forward {α : Type} [Num α] (self : (Gen.engine.GeocentIdentity α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok (lam, phi)

def Item.is_used {α : Type} [Num α] (self : Gen.engine.Item) : Bool :=
  self.used

def Item.clone {α : Type} [Num α] (self : Gen.engine.Item) : Gen.engine.Item :=
  ({ key := self.key, value := self.value, text := self.text, visible := self.visible, used := Gen.engine.Item.is_used (α := α) self } : Gen.engine.Item)

def Item.mark_used {α : Type} [Num α] (self : Gen.engine.Item) : Unit := Id.run do
  return ()

def Item.new {α : Type} [Num α] (key : String) (value : (Option String)) (text : String) (visible : Bool) : Gen.engine.Item :=
  ({ key := key, value := value, text := text, visible := visible, used := false } : Gen.engine.Item)

inductive LatitudeMean where
  | Arithmetic
  | Geometric
deriving Inhabited, Repr, DecidableEq
def LatitudeMean.toIdx : LatitudeMean → Int
  | .Arithmetic => 0
  | .Geometric => 1

structure LccBatch (α : Type) where
  f0 : (Gen.lcc.Lcc α)
deriving Inhabited

structure LongLat (α : Type) where
  frame : (Gen.engine.Frame α)
deriving Inhabited

def LongLat.distance_ellipsoid {α : Type} [Num α] (self : (Gen.engine.LongLat α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

def wrap_longitude {α : Type} [Num α] (center : (Option α)) (lam : α) : α := Id.run do
  let .some center := center
    | return lam
  if ¬ ((Num.isFinite lam) = true) then
    return lam
  return center + ((Gen.angle.adjlon (α := α)) (lam - center))

def LongLat.forward {α : Type} [Num α] (self : (Gen.engine.LongLat α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← (Gen.engine.prepare_forward (α := α)) self.frame coord.x coord.y
  let (lam, phi) := t'1
  return ({ x := (Gen.engine.wrap_longitude (α := α)) self.frame.lon_wrap lam, y := phi, z := self.frame.vfr_meter * (coord.z + self.frame.z0), t := coord.t } : (Gen.engine.Coord α))

def LongLat.input_kind {α : Type} [Num α] (self : (Gen.engine.LongLat α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def LongLat.inverse {α : Type} [Num α] (self : (Gen.engine.LongLat α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut phi := coord.y
  if self.frame.geoc = true then
    phi := (Gen.engine.geographic_to_geocentric (α := α)) phi (Gen.ellipsoid.Ellipsoid.one_es (α := α) self.frame.earth)
  let mut lam := (coord.x + self.frame.from_greenwich) + self.frame.lam0
  if ¬ (self.frame.over = true) then
    lam := (Gen.angle.adjlon (α := α)) lam
  return ({ x := lam, y := phi, z := (self.frame.vto_meter * coord.z) - self.frame.z0, t := coord.t } : (Gen.engine.Coord α))

def LongLat.output_kind {α : Type} [Num α] (self : (Gen.engine.LongLat α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def LongLat.toStep {α : Type} [Num α] (self : (Gen.engine.LongLat α)) : (Gen.engine.Step α) where
  forward := Gen.engine.LongLat.forward (α := α) self
  inverse := Gen.engine.LongLat.inverse (α := α) self
  input_kind := Gen.engine.LongLat.input_kind (α := α) self
  output_kind := Gen.engine.LongLat.output_kind (α := α) self

structure MercBatch (α : Type) where
  f0 : (Gen.merc.Mercator α)
deriving Inhabited

structure ParamUse where
  text : String
  used : Bool
deriving Inhabited, Repr, DecidableEq

def Params.append {α : Type} [Num α] (self : Gen.engine.Params) (text : String) (visible : Bool) : (Int × Gen.engine.Params) := Id.run do
  let mut self := self
  let (key, value) := match Rs.splitOnce text (Rs.pChar '=') with | .some (key, value) => (key, some value) | .none => (text, none)
  self := ({ self with items := self.items.push ((Gen.engine.Item.new (α := α)) key value text visible) } : Gen.engine.Params)
  return ((Int.ofNat self.items.size) - (1 : Int), self)

def Params.lookup {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : (Option Gen.engine.Item) :=
  self.items.find? (fun (item : Gen.engine.Item) => item.visible && (decide (item.key = key)))

def Params.contains {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : Bool :=
  (Gen.engine.Params.lookup (α := α) self key).isSome

def Params.first_visible {α : Type} [Num α] (self : Gen.engine.Params) : (Array Gen.engine.Item) :=
  (self.items.mapIdx fun k x => ((k : Int), x)).filterMap (fun ((index, item) : (Int × Gen.engine.Item)) => (let shadowed := (Rs.slice self.items (0 : Int) index).any (fun (earlier : Gen.engine.Item) => earlier.visible && (decide (earlier.key = item.key))); if (item.visible && (!shadowed)) then some item else none))

def Params.entries {α : Type} [Num α] (self : Gen.engine.Params) : (Array (String × (Option String))) :=
  (Gen.engine.Params.first_visible (α := α) self).map (fun (item : Gen.engine.Item) => (item.key, item.value))

def Params.read {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : (Option Gen.engine.Item) := do
  let t'1 ← Gen.engine.Params.lookup (α := α) self key
  let item := t'1
  some item

def Params.flag {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : Bool :=
  (Gen.engine.Params.read (α := α) self key).isSome

def Params.hide {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : Gen.engine.Params := Id.run do
  let mut self := self
  for t'2 in Rs.rangeI 0 (Int.ofNat self.items.size) do
    let t'5 := t'2
    if (Rs.idx self.items t'5).key = key then
      self := ({ self with items := Rs.setIdx self.items t'5 ({ (Rs.idx self.items t'5) with visible := false } : Gen.engine.Item) } : Gen.engine.Params)
  return self

def Params.text {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : (Option String) :=
  (Gen.engine.Params.read (α := α) self key).bind (fun (item : Gen.engine.Item) => item.value)

def leak_key {α : Type} [Num α] (key : String) : String :=
  match key with | "lat_0" => "lat_0" | "lat_1" => "lat_1" | "lat_2" => "lat_2" | "lon_0" => "lon_0" | "k" | "k_0" => "k_0" | "x_0" => "x_0" | "y_0" => "y_0" | "a" | "R" => "a" | "b" => "b" | "rf" => "rf" | "f" => "f" | "es" => "es" | "e" => "e" | "ellps" => "ellps" | "zone" => "zone" | "pm" => "pm" | "units" => "units" | "to_meter" => "to_meter" | _ => "parameter"

def proj_number {α : Type} [Num α] (text : String) : (Option α) := Id.run do
  let text := Rs.trim text
  if text.isEmpty = true then
    return none
  let mut filtered : String := ""
  for ch in Rs.chars text do
    if ch ≠ '_' then
      filtered := filtered.push ch
  let mut end' := (0 : Int)
  let bytes := Rs.bytes filtered
  if ((Rs.getO bytes 0) = (some (43 : Int))) ∨ ((Rs.getO bytes 0) = (some (45 : Int))) then
    end' := (1 : Int)
  let mut saw_digit := false
  let mut saw_dot := false
  for _ in [0:Rs.loopFuel] do
    if ¬ (end' < (Int.ofNat bytes.size)) then break
    let t'1 := Rs.idx bytes end'
    if (48 : Int) ≤ t'1 ∧ t'1 ≤ (57 : Int) then
      saw_digit := true
      end' := end' + (1 : Int)
    else
      if (t'1 = (46 : Int)) ∧ (¬ (saw_dot = true)) then
        saw_dot := true
        end' := end' + (1 : Int)
      else
        if ((t'1 = (101 : Int)) ∨ (t'1 = (69 : Int))) ∧ (saw_digit = true) then
          end' := end' + (1 : Int)
          if (end' < (Int.ofNat bytes.size)) ∧ (((Rs.idx bytes end') = (43 : Int)) ∨ ((Rs.idx bytes end') = (45 : Int))) then
            end' := end' + (1 : Int)
          let exp := end'
          for _ in [0:Rs.loopFuel] do
            if ¬ ((end' < (Int.ofNat bytes.size)) ∧ ((Rs.isDigit (Rs.idx bytes end')) = true)) then break
            end' := end' + (1 : Int)
          if end' = exp then
            end' := end' - (1 : Int)
            if ((Rs.getO bytes end') = (some (43 : Int))) ∨ ((Rs.getO bytes end') = (some (45 : Int))) then
              end' := end' - (1 : Int)
          break
        else
          break
  if ¬ (saw_digit = true) then
    return none
  return (Rs.parseF (Rs.sliceStr filtered 0 end') : Except Unit α).toOption

def Params.number {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError (Option α)) := do
  let .some text := Gen.engine.Params.text (α := α) self key
    | return none
  Rs.okOr (Option.map some ((Gen.engine.proj_number (α := α)) text)) (Gen.engine.CreateError.IllegalValue ((Gen.engine.leak_key (α := α)) key))

def Params.integer {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError (Option Int)) := do
  let .some text := Gen.engine.Params.text (α := α) self key
    | return none
  if ¬ (((Rs.bytes text).all (fun (byte : Int) => ((Rs.isDigit byte) || (decide (byte = (43 : Int)))) || (decide (byte = (45 : Int))))) = true) then
    throw (Gen.engine.CreateError.IllegalValue ((Gen.engine.leak_key (α := α)) key))
  let t'1 ← Gen.engine.Params.number (α := α) self key
  let .some value := t'1
    | throw (Gen.engine.CreateError.IllegalValue ((Gen.engine.leak_key (α := α)) key))
  if ((¬ Num.eq (value - Num.trunc value) (0.0 : α)) ∨ (value < (Num.ofInt ((-(2 ^ 31)) : Int) : α))) ∨ (value > (Num.ofInt ((2 ^ 31 - 1) : Int) : α)) then
    throw (Gen.engine.CreateError.IllegalValue ((Gen.engine.leak_key (α := α)) key))
  return some (Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) value)

def Params.keys {α : Type} [Num α] (self : Gen.engine.Params) : (Array String) :=
  (Gen.engine.Params.first_visible (α := α) self).map (fun (item : Gen.engine.Item) => item.key)

def Params.listing {α : Type} [Num α] (self : Gen.engine.Params) : (Array Gen.engine.ParamUse) :=
  self.items.map (fun (item : Gen.engine.Item) => ({ text := item.text, used := Gen.engine.Item.is_used (α := α) item } : Gen.engine.ParamUse))

def Params.mark_read_texts {α : Type} [Num α] (self : Gen.engine.Params) (texts : (Array String)) : Unit := Id.run do
  let texts := texts
  for item in self.items do
    if (texts.contains item.text) = true then
      pure ()
  return ()

def Params.pairs {α : Type} [Num α] (self : Gen.engine.Params) : (Array (String × (Option String))) :=
  (Gen.engine.Params.first_visible (α := α) self).map (fun (item : Gen.engine.Item) => (item.key, item.value))

def hemisphere {α : Type} [Num α] (text : String) : (Option α) :=
  match Rs.trim text with | "" => none | "N" | "n" | "E" | "e" => some (1.0 : α) | "S" | "s" | "W" | "w" => some (-1.0 : α) | _ => none

def hemisphere_only {α : Type} [Num α] (signed : α) (rest : String) : (Option α) :=
  Option.map (fun (hemi : α) => (Num.abs signed) * hemi) ((Gen.engine.hemisphere (α := α)) rest)

def take_number {α : Type} [Num α] (text : String) : (Option (α × String)) := do
  let trimmed := Rs.trimStart text
  let offset := (Rs.slen text) - (Rs.slen trimmed)
  let mut end' := (0 : Int)
  let bytes := Rs.bytes trimmed
  if ((Rs.getO bytes 0) = (some (43 : Int))) ∨ ((Rs.getO bytes 0) = (some (45 : Int))) then
    end' := (1 : Int)
  let mut saw := false
  let mut dot := false
  for _ in [0:Rs.loopFuel] do
    if ¬ (end' < (Int.ofNat bytes.size)) then break
    let t'1 := Rs.idx bytes end'
    if (48 : Int) ≤ t'1 ∧ t'1 ≤ (57 : Int) then
      saw := true
      end' := end' + (1 : Int)
    else
      if t'1 = (95 : Int) then
        end' := end' + (1 : Int)
      else
        if (t'1 = (46 : Int)) ∧ (¬ (dot = true)) then
          dot := true
          end' := end' + (1 : Int)
        else
          if ((t'1 = (101 : Int)) ∨ (t'1 = (69 : Int))) ∧ (saw = true) then
            let mark := end'
            end' := end' + (1 : Int)
            if (end' < (Int.ofNat bytes.size)) ∧ (((Rs.idx bytes end') = (43 : Int)) ∨ ((Rs.idx bytes end') = (45 : Int))) then
              end' := end' + (1 : Int)
            let exp := end'
            for _ in [0:Rs.loopFuel] do
              if ¬ ((end' < (Int.ofNat bytes.size)) ∧ ((Rs.isDigit (Rs.idx bytes end')) = true)) then break
              end' := end' + (1 : Int)
            if end' = exp then
              end' := mark
            break
          else
            break
  if ¬ (saw = true) then
    return (← none)
  let t'2 ← (Gen.engine.proj_number (α := α)) (Rs.sliceStr trimmed 0 end')
  let value := t'2
  some (value, Rs.sliceStr text (offset + end') (Rs.slen text))

def assemble_dms {α : Type} [Num α] (text : String) : (Option α) := do
  let t'1 ← (Gen.engine.take_number (α := α)) (Rs.trim text)
  let (signed, rest) := t'1
  let sign := if (Num.isSignNegative signed) = true then (-1.0 : α) else (1.0 : α)
  let mut degrees := Num.abs signed
  let rest := Rs.trimStart rest
  if rest.isEmpty = true then
    return (← some signed)
  let bytes := Rs.bytes rest
  if ((Rs.idx bytes (0 : Int)) ≠ (100 : Int)) ∧ ((Rs.idx bytes (0 : Int)) ≠ (68 : Int)) then
    return (← (Gen.engine.hemisphere_only (α := α)) signed rest)
  let mut cursor := Rs.trimStart (Rs.sliceStr rest (1 : Int) (Rs.slen rest))
  match (Gen.engine.take_number (α := α)) cursor with
  | .some (minutes, next) =>
    degrees := degrees + ((Num.abs minutes) / (60.0 : α))
    cursor := Rs.trimStart next
    if (((Rs.startsWith cursor (Rs.pChar '\'')) = true) ∨ ((Rs.startsWith cursor (Rs.pChar 'm')) = true)) ∨ ((Rs.startsWith cursor (Rs.pChar 'M')) = true) then
      cursor := Rs.trimStart (Rs.sliceStr cursor (1 : Int) (Rs.slen cursor))
    match (Gen.engine.take_number (α := α)) cursor with
    | .some (seconds, next) =>
      degrees := degrees + ((Num.abs seconds) / (3600.0 : α))
      cursor := Rs.trimStart next
      if ((Rs.startsWith cursor (Rs.pChar '"')) = true) ∨ ((((Rs.startsWith cursor (Rs.pChar 's')) = true) ∨ ((Rs.startsWith cursor (Rs.pChar 'S')) = true)) ∧ (((Gen.engine.hemisphere (α := α)) cursor).isNone = true)) then
        cursor := Rs.trimStart (Rs.sliceStr cursor (1 : Int) (Rs.slen cursor))
    | _ =>
      pure ()
  | _ =>
    pure ()
  match (Gen.engine.hemisphere (α := α)) cursor with
  | .some hemi =>
    return (← some ((Num.abs degrees) * hemi))
  | _ =>
    pure ()
  if ¬ (cursor.isEmpty = true) then
    return (← none)
  some (degrees * sign)

def parse_dms_degrees {α : Type} [Num α] (text : String) : (Option α) :=
  (Gen.engine.assemble_dms (α := α)) (Rs.trim text)

def Params.radians {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : (Except Gen.engine.CreateError (Option α)) := do
  let .some text := Gen.engine.Params.text (α := α) self key
    | return none
  let text := Rs.trim text
  match Rs.stripSuffix text (Rs.pAny #['r', 'R']) with
  | .some stem =>
    return (← Rs.okOr (Option.map some ((Gen.engine.proj_number (α := α)) (Rs.trim stem))) (Gen.engine.CreateError.IllegalValue ((Gen.engine.leak_key (α := α)) key)))
  | _ =>
    pure ()
  Rs.okOr (Option.map (fun (deg : α) => some (Rs.toRadians deg)) ((Gen.engine.parse_dms_degrees (α := α)) text)) (Gen.engine.CreateError.IllegalValue ((Gen.engine.leak_key (α := α)) key))

def Params.read_datum_keys {α : Type} [Num α] (self : Gen.engine.Params) : Unit := Id.run do
  let first := fun (key : String) => self.items.find? (fun (item : Gen.engine.Item) => decide (item.key = key))
  match (first "nadgrids").or (first "towgs84") with
  | .some item =>
    pure ()
  | _ =>
    pure ()
  match first "geoidgrids" with
  | .some item =>
    pure ()
  | _ =>
    pure ()
  return ()

def Params.remove {α : Type} [Num α] (self : Gen.engine.Params) (key : String) : Gen.engine.Params := Id.run do
  let mut self := self
  self := ({ self with items := self.items.filter (fun (item : Gen.engine.Item) => decide (item.key ≠ key)) } : Gen.engine.Params)
  return self

structure PipeStep (α : Type) where
  name : String
  inverted : Bool
  omit_fwd : Bool
  omit_inv : Bool
  inner : (Gen.engine.Step α)
deriving Inhabited

structure PipelineStack (α : Type) where
  axes : (Array (Array α))
deriving Inhabited

def PipelineStack.new {α : Type} [Num α] : (Gen.engine.PipelineStack α) :=
  ({ axes := #[#[], #[], #[], #[]] } : (Gen.engine.PipelineStack α))

def PipelineStack.pop_axis {α : Type} [Num α] (self : (Gen.engine.PipelineStack α)) (axis : Int) : ((Option α) × (Gen.engine.PipelineStack α)) := Id.run do
  let mut self := self
  let t'1 := (Rs.idx self.axes axis).back?
  self := ({ self with axes := Rs.setIdx self.axes axis (Rs.idx self.axes axis).pop } : (Gen.engine.PipelineStack α))
  return (t'1, self)

def PipelineStack.push_axis {α : Type} [Num α] (self : (Gen.engine.PipelineStack α)) (axis : Int) (value : α) : (Gen.engine.PipelineStack α) := Id.run do
  let mut self := self
  self := ({ self with axes := Rs.setIdx self.axes axis ((Rs.idx self.axes axis).push value) } : (Gen.engine.PipelineStack α))
  return self

structure SphereTmerc (α : Type) where
  a : α
  k0 : α
  lam0 : α
  phi0 : α
  x0 : α
  y0 : α
deriving Inhabited

inductive TmercAlgo where
  | Exact
  | Evenden
  | Auto
deriving Inhabited, Repr, DecidableEq
def TmercAlgo.toIdx : TmercAlgo → Int
  | .Exact => 0
  | .Evenden => 1
  | .Auto => 2

structure TmercBatch (α : Type) where
  f0 : (Gen.tmerc.Tmerc α)
deriving Inhabited

def TransformError.from_ProjectionError {α : Type} [Num α] (error : Gen.error.ProjectionError) : Gen.engine.TransformError :=
  match error with | Gen.error.ProjectionError.OutsideDomain | Gen.error.ProjectionError.InvalidLatitude | Gen.error.ProjectionError.InvalidParallel | Gen.error.ProjectionError.DegenerateCone => Gen.engine.TransformError.OutsideDomain | Gen.error.ProjectionError.NonFinite => Gen.engine.TransformError.NonFinite | Gen.error.ProjectionError.InvalidScale | Gen.error.ProjectionError.InvalidZone => Gen.engine.TransformError.InvalidCoord

inductive UnknownKeys where
  | Refuse
  | Keep
deriving Inhabited, Repr, DecidableEq
def UnknownKeys.toIdx : UnknownKeys → Int
  | .Refuse => 0
  | .Keep => 1

def append_default_ellipsoid {α : Type} [Num α] (params : Gen.engine.Params) : Gen.engine.Params := Id.run do
  let mut params := params
  let given' := #["no_defs", "datum", "ellps", "a", "b", "rf",
    "f", "e", "es"].any (fun (key : String) => Gen.engine.Params.flag (α := α) params key)
  if given' = true then
    return params
  let (t'1, t'2) := Gen.engine.Params.append (α := α) params "ellps=GRS80" false
  params := t'2
  let index := t'1
  if ¬ ((Gen.engine.Params.contains (α := α) params "R") = true) then
    pure ()
  return params

def approx_from_degrees {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (lon0_deg : α) (lat0_deg : α) (k0 : α) (x0 : α) (y0 : α) : (Except Gen.engine.CreateError (Gen.tmerc_approx.ApproxTmerc α)) :=
  Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.CreateError.IllegalValue "tmerc") ((Gen.tmerc_approx.ApproxTmerc.try_new (α := α)) frame.earth lon0_deg lat0_deg k0 x0 y0)

def auto_is_exact_only {α : Type} [Num α] (es : α) (phi0 : α) (k0 : α) : Bool :=
  ((decide (es > (0.1 : α))) || (decide (¬ Num.eq phi0 (0.0 : α)))) || (decide ((Num.abs (k0 - (1.0 : α))) > (0.01 : α)))

def build_cart {α : Type} [Num α] (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) :=
  .ok (Gen.engine.CartStep.toStep (α := α) ({ frame := frame } : (Gen.engine.CartStep α)))

def build_geocent {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  if (Gen.engine.Params.flag (α := α) params "break_cs2cs_recursion") = true then
    return Gen.engine.GeocentIdentity.toStep (α := α) ({ frame := frame } : (Gen.engine.GeocentIdentity α))
  (Gen.engine.build_cart (α := α)) params frame

def build_longlat {α : Type} [Num α] (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) :=
  .ok (Gen.engine.LongLat.toStep (α := α) ({ frame := frame } : (Gen.engine.LongLat α)))

def finish_angular {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (lam : α) (phi : α) : (α × α) := Id.run do
  let mut lam := lam
  let mut phi := phi
  lam := (lam + frame.from_greenwich) + frame.lam0
  if ¬ (frame.over = true) then
    lam := (Gen.angle.adjlon (α := α)) lam
  if frame.geoc = true then
    phi := (Gen.engine.geographic_to_geocentric (α := α)) phi (Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth)
  return (lam, phi)

/-- `impl Step for Classic<K>`: the frame around a kernel. -/
def classic_step {α : Type} [Num α] (frame : Frame α)
    (fwd inv : α → α → Except TransformError (α × α)) : Step α where
  forward coord := do
    if Num.isNan coord.x || Num.isNan coord.y then
      return { x := Num.nan, y := Num.nan, z := coord.z, t := coord.t }
    let (lam, phi) ← prepare_forward (α := α) frame coord.x coord.y
    let (x, y) ← fwd lam phi
    return {
      x := frame.fr_meter * (frame.earth.a * x + frame.x0)
      y := frame.fr_meter * (frame.earth.a * y + frame.y0)
      z := frame.vfr_meter * (coord.z + frame.z0)
      t := coord.t }
  inverse coord := do
    if Num.isNan coord.x || Num.isNan coord.y then
      return { x := Num.nan, y := Num.nan, z := coord.z, t := coord.t }
    let x := (frame.to_meter * coord.x - frame.x0) * frame.earth.ra
    let y := (frame.to_meter * coord.y - frame.y0) * frame.earth.ra
    let (lam, phi) ← inv x y
    let (lam, phi) := finish_angular (α := α) frame lam phi
    return { x := lam, y := phi, z := frame.vto_meter * coord.z - frame.z0, t := coord.t }
  input_kind := .Angular
  output_kind := .Projected

def datum_record {α : Type} [Num α] (name : String) : (Option (String × Gen.engine.DatumShift)) := Id.run do
  let mut t'1 : (String × Gen.engine.DatumShift) := default
  match name with
  | "WGS84" =>
    t'1 := ("WGS84", Gen.engine.DatumShift.None)
  | "NAD83" | "GRS80" =>
    t'1 := ("GRS80", Gen.engine.DatumShift.None)
  | "GGRS87" =>
    t'1 := ("GRS80", (Gen.engine.DatumShift.Towgs84 "-199.87,74.79,246.62"))
  | "NAD27" =>
    t'1 := ("clrk66", (Gen.engine.DatumShift.Nadgrids "@conus,@alaska,@ntv2_0.gsb,@ntv1_can.dat"))
  | "potsdam" =>
    t'1 := ("bessel", Gen.engine.DatumShift.Nadgrids "@BETA2007.gsb")
  | "carthage" =>
    t'1 := ("clrk80ign", (Gen.engine.DatumShift.Towgs84 "-263.0,6.0,431.0"))
  | "hermannskogel" =>
    t'1 := ("bessel", (Gen.engine.DatumShift.Towgs84 "577.326,90.129,463.919,5.137,1.474,5.297,2.4232"))
  | "ire65" =>
    t'1 := ("mod_airy", (Gen.engine.DatumShift.Towgs84 "482.530,-130.596,564.557,-1.042,-0.214,-0.631,8.15"))
  | "nzgd49" =>
    t'1 := ("intl", (Gen.engine.DatumShift.Towgs84 "59.47,-5.04,187.44,0.47,-0.1,1.024,-4.5993"))
  | "OSGB36" =>
    t'1 := ("airy", (Gen.engine.DatumShift.Towgs84 "446.448,-125.157,542.060,0.1502,0.2470,0.8421,-20.4894"))
  | _ =>
    return none
  return some t'1

def ell_err {α : Type} [Num α] (error : Gen.error.EllipsoidError) : Gen.engine.CreateError :=
  match error with | Gen.error.EllipsoidError.NonFiniteParameter | Gen.error.EllipsoidError.NonPositiveSemiMajorAxis | Gen.error.EllipsoidError.InvalidFlattening => Gen.engine.CreateError.NoShape

def exact_from_frame {α : Type} [Num α] (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.tmerc.Tmerc α)) :=
  Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.CreateError.IllegalValue "tmerc") ((Gen.tmerc.Tmerc.try_new (α := α)) frame.earth (Rs.toDegrees frame.lam0) (Rs.toDegrees frame.phi0) frame.k0 frame.x0 frame.y0)

def expand_datum {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError Gen.engine.Params) := do
  let mut params := params
  match Option.map (fun (x__ : String) => x__) (Gen.engine.Params.text (α := α) params "datum") with
  | .some name =>
    let .some (ellps, shift) := (Gen.engine.datum_record (α := α)) name
      | throw (Gen.engine.CreateError.IllegalValue "datum")
    let visible := !(Gen.engine.Params.contains (α := α) params "ellps")
    let (t'1, t'2) := Gen.engine.Params.append (α := α) params ("ellps=" ++ ellps) visible
    params := t'2
    match shift with
    | Gen.engine.DatumShift.None =>
      let (t'3, t'4) := Gen.engine.Params.append (α := α) params "towgs84=0,0,0" false
      params := t'4
    | Gen.engine.DatumShift.Towgs84 text =>
      let visible := (!(Gen.engine.Params.contains (α := α) params "towgs84")) && (!(Gen.engine.Params.contains (α := α) params "nadgrids"))
      let (t'5, t'6) := Gen.engine.Params.append (α := α) params ("towgs84=" ++ text) visible
      params := t'6
    | Gen.engine.DatumShift.Nadgrids text =>
      let visible := (!(Gen.engine.Params.contains (α := α) params "nadgrids")) && (!(Gen.engine.Params.contains (α := α) params "towgs84"))
      let (t'7, t'8) := Gen.engine.Params.append (α := α) params ("nadgrids=" ++ text) visible
      params := t'8
  | _ =>
    pure ()
  return params

def has_shape {α : Type} [Num α] (params : Gen.engine.Params) : Bool :=
  ((((Gen.engine.Params.flag (α := α) params "rf") || (Gen.engine.Params.flag (α := α) params "f")) || (Gen.engine.Params.flag (α := α) params "es")) || (Gen.engine.Params.flag (α := α) params "e")) || (Gen.engine.Params.flag (α := α) params "b")

def has_size {α : Type} [Num α] (params : Gen.engine.Params) : Bool :=
  (((Gen.engine.Params.flag (α := α) params "R") || (Gen.engine.Params.flag (α := α) params "a")) || (Gen.engine.Params.flag (α := α) params "ellps")) || (Gen.engine.Params.flag (α := α) params "b")

def kind_in {α : Type} [Num α] (inverted : Bool) (step : (Gen.engine.Step α)) : Gen.engine.IoKind :=
  if inverted = true then step.output_kind else step.input_kind

def kind_out {α : Type} [Num α] (inverted : Bool) (step : (Gen.engine.Step α)) : Gen.engine.IoKind :=
  if inverted = true then step.input_kind else step.output_kind

def kinds_compatible {α : Type} [Num α] (left : Gen.engine.IoKind) (right : Gen.engine.IoKind) : Bool :=
  ((decide (left = Gen.engine.IoKind.Any)) || (decide (right = Gen.engine.IoKind.Any))) || (decide (left = right))

def latitude_radius {α : Type} [Num α] (params : Gen.engine.Params) (a : α) (es : α) (key : String) (kind : Gen.engine.LatitudeMean) : (Except Gen.engine.CreateError α) := do
  let mut t'1 : α := default
  match Gen.engine.Params.radians (α := α) params key with
  | .ok (.some phi) =>
    t'1 := phi
  | .ok .none =>
    t'1 := (0.0 : α)
  | .error _ =>
    throw (Gen.engine.CreateError.IllegalValue key)
  let phi := t'1
  if (Num.abs phi) > (Rs.fracPi2 : α) then
    throw (Gen.engine.CreateError.IllegalValue key)
  let sinphi := Num.sin phi
  let t := (1.0 : α) - ((es * sinphi) * sinphi)
  if Num.eq t (0.0 : α) then
    throw (Gen.engine.CreateError.IllegalValue key)
  let radius := match kind with | Gen.engine.LatitudeMean.Arithmetic => (a * (((1.0 : α) - es) + t)) / (((2.0 : α) * t) * (Num.sqrt t)) | Gen.engine.LatitudeMean.Geometric => (a * (Num.sqrt ((1.0 : α) - es))) / t
  if (¬ ((Num.isFinite radius) = true)) ∨ (radius ≤ (0.0 : α)) then
    throw (Gen.engine.CreateError.IllegalValue key)
  return radius

def meter_ratio {α : Type} [Num α] (text : String) (key : String) : (Except Gen.engine.CreateError α) := do
  let (num, den) := (Rs.splitOnce text (Rs.pChar '/')).getD (text, "")
  let value := ((Gen.engine.proj_number (α := α)) num).getD (0.0 : α)
  if (Rs.contains text (Rs.pChar '/')) = true then
    let denom := ((Gen.engine.proj_number (α := α)) den).getD (0.0 : α)
    if Num.eq denom (0.0 : α) then
      throw ((Gen.engine.CreateError.illegal (α := α)) ("Invalid value for " ++ key ++ " donominator"))
    return value / denom
  return value

def linear_unit {α : Type} [Num α] (params : Gen.engine.Params) (units_key : String) (meter_key : String) : (Except Gen.engine.CreateError α) := do
  let UNITS : (Array (String × α)) := #[("km", (1000.0 : α)), ("m", (1.0 : α)), ("dm", (0.1 : α)), ("cm", (0.01 : α)), ("mm", (0.001 : α)), ("kmi", (1852.0 : α)),
    ("in", (0.0254 : α)), ("ft", (0.3048 : α)), ("yd", (0.9144 : α)), ("mi", (1609.344 : α)), ("fath", (1.8288 : α)), ("ch", (20.1168 : α)),
    ("link", (0.201168 : α)), ("us-in", (100.0 : α) / (3937.0 : α)), ("us-ft", (1200.0 : α) / (3937.0 : α)), ("us-yd", (3600.0 : α) / (3937.0 : α)), ("us-ch", (79200.0 : α) / (3937.0 : α)), ("us-mi", (6336000.0 : α) / (3937.0 : α)),
    ("ind-yd", (0.91439523 : α)), ("ind-ft", (0.30479841 : α)), ("ind-ch", (20.11669506 : α))]
  let mut t'1 : α := default
  match Gen.engine.Params.text (α := α) params units_key with
  | .some name =>
    let t'2 ← Rs.okOr (Option.map (fun ((_, factor) : (String × α)) => factor) (UNITS.find? (fun ((id', _) : (String × α)) => decide (id' = name)))) ((Gen.engine.CreateError.illegal (α := α)) ("Invalid value for " ++ units_key))
    t'1 := t'2
  | _ =>
    match Gen.engine.Params.text (α := α) params meter_key with
    | .some raw =>
      let t'3 ← (Gen.engine.meter_ratio (α := α)) raw meter_key
      t'1 := t'3
    | _ =>
      t'1 := (1.0 : α)
  let text := t'1
  if ¬ (text > (0.0 : α)) then
    throw ((Gen.engine.CreateError.illegal (α := α)) ("Invalid value for " ++ meter_key))
  return text

def lpz_dist {α : Type} [Num α] (a : α) (es : α) (left : (Gen.engine.Coord α)) (right : (Gen.engine.Coord α)) : α := Id.run do
  if (¬ ((Num.isFinite left.x) = true)) ∨ (¬ ((Num.isFinite right.x) = true)) then
    return (Num.infinity : α)
  let phi := (0.5 : α) * (left.y + right.y)
  let sinphi := Num.sin phi
  let one := (1.0 : α) - ((es * sinphi) * sinphi)
  let meridional := (a * ((1.0 : α) - es)) / (one * (Num.sqrt one))
  let parallel := (a * (Num.cos phi)) / (Num.sqrt one)
  let east := ((Gen.angle.adjlon (α := α)) (right.x - left.x)) * parallel
  let north := (right.y - left.y) * meridional
  return Num.sqrt (((east * east) + (north * north)) + (Num.powi (right.z - left.z) (2 : Int)))

def parse_gie_coord {α : Type} [Num α] (text : String) : (Option ((Gen.engine.Coord α) × Int)) := Id.run do
  let mut coord := ({ x := (0.0 : α), y := (0.0 : α), z := (0.0 : α), t := (0.0 : α) } : (Gen.engine.Coord α))
  let mut count := (0 : Int)
  for token in Rs.words text do
    if count = (4 : Int) then
      break
    let mut t'1 : α := default
    if token = "HUGE_VAL" then
      t'1 := (Num.infinity : α)
    else
      if (Rs.eqIgnoreCase token "nan") = true then
        t'1 := (Num.nan : α)
      else
        if ((((Rs.contains token (Rs.pChar 'd')) = true) ∨ ((Rs.contains token (Rs.pChar 'D')) = true)) ∨ ((Rs.contains token (Rs.pChar '\'')) = true)) ∨ ((Rs.contains token (Rs.pChar '"')) = true) then
          let .some parsed := (Gen.engine.assemble_dms (α := α)) token
            | break
          t'1 := parsed
        else
          let .some parsed := (Gen.engine.proj_number (α := α)) token
            | break
          t'1 := parsed
    let value := t'1
    match count with
    | 0 =>
      coord := ({ coord with x := value } : (Gen.engine.Coord α))
    | 1 =>
      coord := ({ coord with y := value } : (Gen.engine.Coord α))
    | 2 =>
      coord := ({ coord with z := value } : (Gen.engine.Coord α))
    | _ =>
      coord := ({ coord with t := value } : (Gen.engine.Coord α))
    count := count + (1 : Int)
  if count < (2 : Int) then
    return none
  else
    return some (coord, count)

def prime_meridian {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError α) := do
  let .some name := Gen.engine.Params.text (α := α) params "pm"
    | return (0.0 : α)
  let MERIDIANS : (Array (String × String)) := #[("greenwich", "0dE"), ("lisbon", "9d07'54.862\"W"), ("paris", "2d20'14.025\"E"), ("bogota", "74d04'51.3\"W"), ("madrid", "3d41'16.58\"W"), ("rome", "12d27'8.4\"E"),
    ("bern", "7d26'22.5\"E"), ("jakarta", "106d48'27.79\"E"), ("ferro", "17d40'W"), ("brussels", "4d22'4.71\"E"), ("stockholm", "18d3'29.8\"E"), ("athens", "23d42'58.815\"E"),
    ("oslo", "10d43'22.5\"E"), ("copenhagen", "12d34'40.35\"E")]
  let text := (Option.map (fun ((_, def') : (String × String)) => def') (MERIDIANS.find? (fun ((id', _) : (String × String)) => decide (id' = name)))).getD name
  Rs.okOr (Option.map (fun (deg : α) => Rs.toRadians deg) ((Gen.engine.parse_dms_degrees (α := α)) text)) ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for pm")

def shape_in_range {α : Type} [Num α] (value : α) : Bool :=
  (decide (value ≥ (0.0 : α))) && (decide (value < (1.0 : α)))

def shape_es {α : Type} [Num α] (params : Gen.engine.Params) (previous_es : α) (previous_a : α) : (Except Gen.engine.CreateError α) := do
  let t'1 ← Gen.engine.Params.number (α := α) params "rf"
  match t'1 with
  | .some rf =>
    if rf ≤ (0.0 : α) then
      throw Gen.engine.CreateError.NoShape
    let f := (1.0 : α) / rf
    return f * ((2.0 : α) - f)
  | _ =>
    pure ()
  let t'2 ← Gen.engine.Params.number (α := α) params "f"
  match t'2 with
  | .some f =>
    if ¬ (((Gen.engine.shape_in_range (α := α)) f) = true) then
      throw Gen.engine.CreateError.NoShape
    return f * ((2.0 : α) - f)
  | _ =>
    pure ()
  let t'3 ← Gen.engine.Params.number (α := α) params "es"
  match t'3 with
  | .some es =>
    if ¬ (((Gen.engine.shape_in_range (α := α)) es) = true) then
      throw Gen.engine.CreateError.NoShape
    return es
  | _ =>
    pure ()
  let t'4 ← Gen.engine.Params.number (α := α) params "e"
  match t'4 with
  | .some e =>
    if ¬ (((Gen.engine.shape_in_range (α := α)) e) = true) then
      throw Gen.engine.CreateError.NoShape
    return e * e
  | _ =>
    pure ()
  let previous := previous_a
  let t'5 ← Gen.engine.Params.number (α := α) params "b"
  match t'5 with
  | .some b =>
    let t'6 ← Gen.engine.Params.number (α := α) params "a"
    let a := t'6.getD previous
    if (b ≤ (0.0 : α)) ∨ (a ≤ (0.0 : α)) then
      throw Gen.engine.CreateError.NoShape
    if Num.eq b a then
      return (0.0 : α)
    let f := (a - b) / a
    return f * ((2.0 : α) - f)
  | _ =>
    pure ()
  return previous_es

def sphere_tmerc_forward {α : Type} [Num α] (sphere : (Gen.engine.SphereTmerc α)) (lon : α) (lat : α) : (Except Gen.error.ProjectionError (Gen.coord.Projected α)) := do
  let { a := a, k0 := k0, lam0 := lam0, phi0 := phi0, x0 := x0, y0 := y0 } := sphere
  let EPS10 : α := (1.0e-10 : α)
  let lam := (Gen.angle.adjlon (α := α)) (((Gen.angle.adjlon (α := α)) lon) - lam0)
  let phi := Rs.clampF lat (-(Rs.fracPi2 : α)) (Rs.fracPi2 : α)
  let cosphi := Num.cos phi
  let b := cosphi * (Num.sin lam)
  if (Num.abs ((Num.abs b) - (1.0 : α))) ≤ EPS10 then
    throw Gen.error.ProjectionError.OutsideDomain
  let x := k0 * ((Gen.fmath.asinh (α := α)) ((Num.sin lam) / ((Gen.fmath.hypot (α := α)) (Num.tan phi) (Num.cos lam))))
  let angle := Num.atan2 (Num.sin phi) (cosphi * (Num.cos lam))
  let angle := k0 * (angle - phi0)
  return ({ east := (a * x) + x0, north := (a * angle) + y0 } : (Gen.coord.Projected α))

def sphere_tmerc_inverse {α : Type} [Num α] (sphere : (Gen.engine.SphereTmerc α)) (xy : (Gen.coord.Projected α)) : (Except Gen.error.ProjectionError (Gen.coord.Geographic α)) := do
  let { a := a, k0 := k0, lam0 := lam0, phi0 := phi0, x0 := x0, y0 := y0 } := sphere
  let x := (xy.east - x0) / a
  let y := (xy.north - y0) / a
  let g := (Gen.fmath.sinh (α := α)) (x / k0)
  if (Num.isInfinite g) = true then
    throw Gen.error.ProjectionError.OutsideDomain
  let d := phi0 + (y / k0)
  let cos_d := Num.cos d
  let phi := Num.atan2 (Num.sin d) ((Gen.fmath.hypot (α := α)) g cos_d)
  let lam := Num.atan2 g cos_d
  return ({ lon_deg := Rs.toDegrees ((Gen.angle.adjlon (α := α)) (lam + lam0)), lat_deg := Rs.toDegrees phi } : (Gen.coord.Geographic α))

def spherify {α : Type} [Num α] (params : Gen.engine.Params) (earth : (Gen.ellipsoid.Ellipsoid α)) (phi0 : α) : (Except Gen.engine.CreateError (Gen.ellipsoid.Ellipsoid α)) := do
  let es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth
  let a := Gen.ellipsoid.Ellipsoid.a' (α := α) earth
  let b := Gen.ellipsoid.Ellipsoid.b (α := α) earth
  let mut t'1 : α := default
  if (Gen.engine.Params.flag (α := α) params "R_A") = true then
    t'1 := a * ((1.0 : α) - (es * (((1.0 : α) / (6.0 : α)) + (es * (((17.0 : α) / (360.0 : α)) + ((es * (67.0 : α)) / (3024.0 : α)))))))
  else
    if (Gen.engine.Params.flag (α := α) params "R_V") = true then
      t'1 := a * ((1.0 : α) - (es * (((1.0 : α) / (6.0 : α)) + (es * (((5.0 : α) / (72.0 : α)) + ((es * (55.0 : α)) / (1296.0 : α)))))))
    else
      if (Gen.engine.Params.flag (α := α) params "R_a") = true then
        t'1 := (a + b) / (2.0 : α)
      else
        if (Gen.engine.Params.flag (α := α) params "R_g") = true then
          t'1 := Num.sqrt (a * b)
        else
          if (Gen.engine.Params.flag (α := α) params "R_h") = true then
            t'1 := (((2.0 : α) * a) * b) / (a + b)
          else
            if (Gen.engine.Params.flag (α := α) params "R_C") = true then
              t'1 := a * (Num.sqrt ((1.0 : α) - es))
            else
              if ((Gen.engine.Params.flag (α := α) params "R_lat_a") = true) ∨ ((Gen.engine.Params.flag (α := α) params "R_lat_g") = true) then
                let (key, kind) := if (Gen.engine.Params.flag (α := α) params "R_lat_a") = true then ("R_lat_a", Gen.engine.LatitudeMean.Arithmetic) else ("R_lat_g", Gen.engine.LatitudeMean.Geometric)
                let t'2 ← (Gen.engine.latitude_radius (α := α)) params a es key kind
                t'1 := t'2
              else
                return earth
  let radius := t'1
  Except.mapError (Gen.engine.ell_err (α := α)) ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) radius (0.0 : α))

def tmerc_algo {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError Gen.engine.TmercAlgo) := do
  if (Gen.engine.Params.flag (α := α) params "approx") = true then
    return Gen.engine.TmercAlgo.Evenden
  match Gen.engine.Params.text (α := α) params "algo" with
  | .none =>
    return Gen.engine.TmercAlgo.Exact
  | .some "evenden_snyder" =>
    return Gen.engine.TmercAlgo.Evenden
  | .some "poder_engsager" =>
    return Gen.engine.TmercAlgo.Exact
  | .some "auto" =>
    return Gen.engine.TmercAlgo.Auto
  | .some _ =>
    throw (Gen.engine.CreateError.IllegalValue "algo")

def to_degrees_chunk {α : Type} [Num α] (radians : (Array α)) (degrees : (Array α)) : (Array α) := Id.run do
  let mut degrees := degrees
  for t'2 in Rs.rangeI 0 (Rs.imin (Int.ofNat degrees.size) (Int.ofNat radians.size)) do
    let t'5 := t'2
    let radian := Rs.idx radians t'2
    degrees := Rs.setIdx degrees t'5 (Rs.toDegrees radian)
  return degrees

def xyz_dist {α : Type} [Num α] (left : (Gen.engine.Coord α)) (right : (Gen.engine.Coord α)) : α :=
  (let dx := left.x - right.x; let dy := left.y - right.y; let dz := left.z - right.z; Num.sqrt (((dx * dx) + (dy * dy)) + (dz * dz)))

end Gen.engine

end ProjModel

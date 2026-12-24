-- Written by formal/extract from src/engine.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.angle
import ProjModel.Gen.coord
import ProjModel.Gen.ellipsoid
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

def BATCH_CHUNK {α : Type} [Num α] : Int :=
  (256 : Int)

/-- `CreateError`: PROJ's code when the Rust code gives one, and a text. Interpolated texts are cut. -/
structure CreateError where
  code : Int
  text : String
deriving Inhabited, Repr, DecidableEq
def CreateError.UnknownProj (s : String) : CreateError := ⟨-1, "unknown +proj=" ++ s⟩
def CreateError.UnknownParameter (s : String) : CreateError := ⟨-2, "unknown parameter +" ++ s⟩
def CreateError.IllegalValue (s : String) : CreateError := ⟨-3, "illegal value for +" ++ s⟩
def CreateError.MissingArgument (s : String) : CreateError := ⟨-4, "missing +" ++ s⟩
def CreateError.Unsupported (s : String) : CreateError := ⟨-5, s ++ " is not built"⟩
def CreateError.NoInverse (s : String) : CreateError := ⟨-6, s⟩
def CreateError.NoShape : CreateError := ⟨-7, "Must specify ellipsoid or sphere"⟩
def CreateError.Syntax (s : String) : CreateError := ⟨-8, s⟩
def CreateError.rejected (code : Int) (s : String) : CreateError := ⟨code, s⟩
def CreateError.illegal (s : String) : CreateError := ⟨1027, s⟩
def CreateError.missing (s : String) : CreateError := ⟨1026, s⟩
def CreateError.file (s : String) : CreateError := ⟨1029, s⟩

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

/-- The parameters of one step after the text is read: the first visible token of each key, and the number
its text gives (`none` in `num` when the text is not one). The text parser is modelled in `ProjModel/Text`. -/
structure Param (α : Type) where
  key : String
  value : Option String
  num : Option α := none
  rad : Option α := none
deriving Inhabited
abbrev Params (α : Type) := Array (Param α)
def Params.find {α : Type} (p : Params α) (key : String) : Option (Param α) := p.find? (·.key == key)
def Params.text {α : Type} (p : Params α) (key : String) : Option String := (Params.find p key).bind (·.value)
def Params.contains {α : Type} (p : Params α) (key : String) : Bool := (Params.find p key).isSome
def Params.flag {α : Type} (p : Params α) (key : String) : Bool :=
  Params.contains p key
def Params.number {α : Type} (p : Params α) (key : String) : Except CreateError (Option α) :=
  match Params.find p key with
  | none => .ok none
  | some q => match q.value with
    | none => .ok none
    | some _ => match q.num with
      | some x => .ok (some x)
      | none => .error (CreateError.IllegalValue key)
def Params.radians {α : Type} (p : Params α) (key : String) : Except CreateError (Option α) :=
  match Params.find p key with
  | none => .ok none
  | some q => match q.value with
    | none => .ok none
    | some _ => match q.rad with
      | some x => .ok (some x)
      | none => .error (CreateError.IllegalValue key)
def Params.integer {α : Type} (p : Params α) (key : String) : Except CreateError (Option Int) :=
  match Params.text p key with
  | none => .ok none
  | some v => match (if v.startsWith "+" then (v.drop 1).toString else v).toInt? with
    | some x => .ok (some x)
    | none => .error (CreateError.IllegalValue key)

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
  build : ((Gen.engine.Params α) → (Gen.engine.Frame α) → (Except Gen.engine.CreateError (Gen.engine.Step α)))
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

def Coord.xy {α : Type} [Num α] (x : α) (y : α) : (Gen.engine.Coord α) :=
  ({ x := x, y := y, z := (0.0 : α), t := (0.0 : α) } : (Gen.engine.Coord α))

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

def approx_from_degrees {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (lon0_deg : α) (lat0_deg : α) (k0 : α) (x0 : α) (y0 : α) : (Except Gen.engine.CreateError (Gen.tmerc_approx.ApproxTmerc α)) :=
  Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.CreateError.IllegalValue "tmerc") ((Gen.tmerc_approx.ApproxTmerc.try_new (α := α)) frame.earth lon0_deg lat0_deg k0 x0 y0)

def auto_is_exact_only {α : Type} [Num α] (es : α) (phi0 : α) (k0 : α) : Bool :=
  ((decide (es > (0.1 : α))) || (decide (¬ Num.eq phi0 (0.0 : α)))) || (decide ((Num.abs (k0 - (1.0 : α))) > (0.01 : α)))

def build_cart {α : Type} [Num α] (u_params : (Gen.engine.Params α)) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) :=
  .ok (Gen.engine.CartStep.toStep (α := α) ({ frame := frame } : (Gen.engine.CartStep α)))

def build_geocent {α : Type} [Num α] (params : (Gen.engine.Params α)) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  if (Gen.engine.Params.flag params "break_cs2cs_recursion") = true then
    return Gen.engine.GeocentIdentity.toStep (α := α) ({ frame := frame } : (Gen.engine.GeocentIdentity α))
  (Gen.engine.build_cart (α := α)) params frame

def build_longlat {α : Type} [Num α] (u_params : (Gen.engine.Params α)) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) :=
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

def has_shape {α : Type} [Num α] (params : (Gen.engine.Params α)) : Bool :=
  ((((Gen.engine.Params.flag params "rf") || (Gen.engine.Params.flag params "f")) || (Gen.engine.Params.flag params "es")) || (Gen.engine.Params.flag params "e")) || (Gen.engine.Params.flag params "b")

def has_size {α : Type} [Num α] (params : (Gen.engine.Params α)) : Bool :=
  (((Gen.engine.Params.flag params "R") || (Gen.engine.Params.flag params "a")) || (Gen.engine.Params.flag params "ellps")) || (Gen.engine.Params.flag params "b")

def kind_in {α : Type} [Num α] (inverted : Bool) (step : (Gen.engine.Step α)) : Gen.engine.IoKind :=
  if inverted = true then step.output_kind else step.input_kind

def kind_out {α : Type} [Num α] (inverted : Bool) (step : (Gen.engine.Step α)) : Gen.engine.IoKind :=
  if inverted = true then step.input_kind else step.output_kind

def kinds_compatible {α : Type} [Num α] (left : Gen.engine.IoKind) (right : Gen.engine.IoKind) : Bool :=
  ((decide (left = Gen.engine.IoKind.Any)) || (decide (right = Gen.engine.IoKind.Any))) || (decide (left = right))

def latitude_radius {α : Type} [Num α] (params : (Gen.engine.Params α)) (a : α) (es : α) (key : String) (kind : Gen.engine.LatitudeMean) : (Except Gen.engine.CreateError α) := do
  let mut t'1 : α := default
  match Gen.engine.Params.radians params key with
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

def leak_key {α : Type} [Num α] (key : String) : String :=
  match key with | "lat_0" => "lat_0" | "lat_1" => "lat_1" | "lat_2" => "lat_2" | "lon_0" => "lon_0" | "k" | "k_0" => "k_0" | "x_0" => "x_0" | "y_0" => "y_0" | "a" | "R" => "a" | "b" => "b" | "rf" => "rf" | "f" => "f" | "es" => "es" | "e" => "e" | "ellps" => "ellps" | "zone" => "zone" | "pm" => "pm" | "units" => "units" | "to_meter" => "to_meter" | _ => "parameter"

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

def shape_in_range {α : Type} [Num α] (value : α) : Bool :=
  (decide (value ≥ (0.0 : α))) && (decide (value < (1.0 : α)))

def shape_es {α : Type} [Num α] (params : (Gen.engine.Params α)) (previous_es : α) (previous_a : α) : (Except Gen.engine.CreateError α) := do
  let t'1 ← Gen.engine.Params.number params "rf"
  match t'1 with
  | .some rf =>
    if rf ≤ (0.0 : α) then
      throw Gen.engine.CreateError.NoShape
    let f := (1.0 : α) / rf
    return f * ((2.0 : α) - f)
  | _ =>
    pure ()
  let t'2 ← Gen.engine.Params.number params "f"
  match t'2 with
  | .some f =>
    if ¬ (((Gen.engine.shape_in_range (α := α)) f) = true) then
      throw Gen.engine.CreateError.NoShape
    return f * ((2.0 : α) - f)
  | _ =>
    pure ()
  let t'3 ← Gen.engine.Params.number params "es"
  match t'3 with
  | .some es =>
    if ¬ (((Gen.engine.shape_in_range (α := α)) es) = true) then
      throw Gen.engine.CreateError.NoShape
    return es
  | _ =>
    pure ()
  let t'4 ← Gen.engine.Params.number params "e"
  match t'4 with
  | .some e =>
    if ¬ (((Gen.engine.shape_in_range (α := α)) e) = true) then
      throw Gen.engine.CreateError.NoShape
    return e * e
  | _ =>
    pure ()
  let previous := previous_a
  let t'5 ← Gen.engine.Params.number params "b"
  match t'5 with
  | .some b =>
    let t'6 ← Gen.engine.Params.number params "a"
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

def tmerc_algo {α : Type} [Num α] (params : (Gen.engine.Params α)) : (Except Gen.engine.CreateError Gen.engine.TmercAlgo) := do
  if (Gen.engine.Params.flag params "approx") = true then
    return Gen.engine.TmercAlgo.Evenden
  match Gen.engine.Params.text params "algo" with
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

def xyz_dist {α : Type} [Num α] (left : (Gen.engine.Coord α)) (right : (Gen.engine.Coord α)) : α :=
  (let dx := left.x - right.x; let dy := left.y - right.y; let dz := left.z - right.z; Num.sqrt (((dx * dx) + (dy * dy)) + (dz * dz)))

end Gen.engine

end ProjModel

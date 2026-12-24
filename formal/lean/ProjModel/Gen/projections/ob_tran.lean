-- Written by formal/extract from src/projections/ob_tran.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.angle
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.ob_tran.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "ob_tran" then (some #["o_proj", "o_lat_p", "o_lon_p", "o_alpha", "o_lon_c", "o_lat_c",
    "o_lon_1", "o_lat_1", "o_lon_2", "o_lat_2"]) else none

def Gen.projections.ob_tran.EPS_LAT {α : Type} [Num α] : α :=
  (1.0e-12 : α)

def Gen.projections.ob_tran.ONE_TOL {α : Type} [Num α] : α :=
  (1.00000000000001 : α)

structure Gen.projections.ob_tran.ObTran (α : Type) where
  frame : (Gen.engine.Frame α)
  lamp : α
  sin_pole : α
  cos_pole : α
  transverse : Bool
  child : (Option (Gen.engine.Operation α))
  has_inverse : Bool
deriving Inhabited

def Gen.projections.ob_tran.ObTran.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

def Gen.projections.ob_tran.asin_checked {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) := do
  let magnitude := Num.abs value
  if magnitude ≥ (1.0 : α) then
    if magnitude > (Gen.projections.ob_tran.ONE_TOL (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    return if value < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)
  return Num.asin value

def Gen.projections.ob_tran.atan2_small {α : Type} [Num α] (y : α) (x : α) : α :=
  if ((Num.abs y) < (1.0e-50 : α)) ∧ ((Num.abs x) < (1.0e-50 : α)) then (0.0 : α) else (Num.atan2 y x)

def Gen.projections.ob_tran.ObTran.rotate_transverse {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) (lam : α) (phi : α) (inverse : Bool) : (Except Gen.engine.TransformError (α × α)) := do
  if inverse = true then
    let cosphi := Num.cos phi
    let shifted := lam - self.lamp
    let lam'1 := (Gen.projections.ob_tran.atan2_small (α := α)) (cosphi * (Num.sin shifted)) (-(Num.sin phi))
    let t'2 ← (Gen.projections.ob_tran.asin_checked (α := α)) (cosphi * (Num.cos shifted))
    let phi'3 := t'2
    return (lam'1, phi'3)
  else
    let cosphi := Num.cos phi
    let coslam := Num.cos lam
    let lam'4 := (Gen.angle.adjlon (α := α)) (((Gen.projections.ob_tran.atan2_small (α := α)) (cosphi * (Num.sin lam)) (Num.sin phi)) + self.lamp)
    let t'5 ← (Gen.projections.ob_tran.asin_checked (α := α)) ((-cosphi) * coslam)
    let phi'6 := t'5
    return (lam'4, phi'6)

def Gen.projections.ob_tran.ObTran.rotate {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) (lam : α) (phi : α) (inverse : Bool) : (Except Gen.engine.TransformError (α × α)) := do
  if self.transverse = true then
    return (← Gen.projections.ob_tran.ObTran.rotate_transverse (α := α) self lam phi inverse)
  if inverse = true then
    let shifted := lam - self.lamp
    let (sinphi, cosphi) := (Num.sin phi, Num.cos phi)
    let coslam := Num.cos shifted
    let t'1 ← (Gen.projections.ob_tran.asin_checked (α := α)) ((self.sin_pole * sinphi) + ((self.cos_pole * cosphi) * coslam))
    let phi'2 := t'1
    let lam'3 := (Gen.projections.ob_tran.atan2_small (α := α)) (cosphi * (Num.sin shifted)) (((self.sin_pole * cosphi) * coslam) - (self.cos_pole * sinphi))
    return (lam'3, phi'2)
  else
    let (sinphi, cosphi) := (Num.sin phi, Num.cos phi)
    let coslam := Num.cos lam
    let lam'4 := (Gen.angle.adjlon (α := α)) (((Gen.projections.ob_tran.atan2_small (α := α)) (cosphi * (Num.sin lam)) (((self.sin_pole * cosphi) * coslam) + (self.cos_pole * sinphi))) + self.lamp)
    let t'5 ← (Gen.projections.ob_tran.asin_checked (α := α)) ((self.sin_pole * sinphi) - ((self.cos_pole * cosphi) * coslam))
    let phi'6 := t'5
    return (lam'4, phi'6)

def Gen.projections.ob_tran.geographic {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (lon : α) (lat : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lon := lon
  let mut lat := lat
  if (¬ ((Num.isFinite lon) = true)) ∨ (¬ ((Num.isFinite lat) = true)) then
    throw Gen.engine.TransformError.NonFinite
  if (Num.abs lat) > (Rs.fracPi2 : α) then
    if lat > (0.0 : α) then
      if (lat - (Rs.fracPi2 : α)) > (Gen.projections.ob_tran.EPS_LAT (α := α) : α) then
        throw Gen.engine.TransformError.InvalidCoord
      lat := (Rs.fracPi2 : α)
    else
      if (lat - (Rs.fracPi2 : α)) < (-(Gen.projections.ob_tran.EPS_LAT (α := α) : α)) then
        throw Gen.engine.TransformError.InvalidCoord
      else
        lat := -(Rs.fracPi2 : α)
  if ((Num.abs lon) > (Num.pi : α)) ∧ ((Num.abs lon) > (10.0 : α)) then
    throw Gen.engine.TransformError.InvalidCoord
  lon := (lon - frame.from_greenwich) - frame.lam0
  if ¬ (frame.over = true) then
    lon := (Gen.angle.adjlon (α := α)) lon
  return (lon, lat)

def Gen.projections.ob_tran.ObTran.forward {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let t'1 ← (Gen.projections.ob_tran.geographic (α := α)) self.frame coord.x coord.y
  let (lam, phi) := t'1
  let t'2 ← Gen.projections.ob_tran.ObTran.rotate (α := α) self lam phi false
  let (lam'3, phi'4) := t'2
  match self.child with
  | .some child =>
    return (← Gen.engine.Operation.forward (α := α) child ({ x := lam'3, y := phi'4, z := coord.z, t := coord.t } : (Gen.engine.Coord α)))
  | _ =>
    pure ()
  return ({ x := lam'3, y := phi'4, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.ob_tran.ObTran.input_kind {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def Gen.projections.ob_tran.ObTran.inverse {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ¬ (self.has_inverse = true) then
    throw Gen.engine.TransformError.NoInverse
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let mut t'1 : (α × α) := default
  match self.child with
  | .some child =>
    let t'2 ← Gen.engine.Operation.inverse (α := α) child coord
    let geo := t'2
    let t'3 ← Gen.projections.ob_tran.ObTran.rotate (α := α) self geo.x geo.y true
    t'1 := t'3
  | _ =>
    let t'4 ← Gen.projections.ob_tran.ObTran.rotate (α := α) self coord.x coord.y true
    t'1 := t'4
  let (lam, phi) := t'1
  let mut lam'5 := (lam + self.frame.from_greenwich) + self.frame.lam0
  if ¬ (self.frame.over = true) then
    lam'5 := (Gen.angle.adjlon (α := α)) lam'5
  return ({ x := lam'5, y := phi, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.ob_tran.ObTran.output_kind {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Projected

def Gen.projections.ob_tran.ObTran.toStep {α : Type} [Num α] (self : (Gen.projections.ob_tran.ObTran α)) : (Gen.engine.Step α) where
  forward := Gen.projections.ob_tran.ObTran.forward (α := α) self
  inverse := Gen.projections.ob_tran.ObTran.inverse (α := α) self
  input_kind := Gen.projections.ob_tran.ObTran.input_kind (α := α) self
  output_kind := Gen.projections.ob_tran.ObTran.output_kind (α := α) self

def Gen.projections.ob_tran.TOL {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def Gen.projections.ob_tran.asin_clamped {α : Type} [Num α] (value : α) : (Except Gen.engine.CreateError α) :=
  Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.engine.CreateError.IllegalValue "o_alpha") ((Gen.projections.ob_tran.asin_checked (α := α)) value)

def Gen.projections.ob_tran.child_definition {α : Type} [Num α] (target : String) (params : Gen.engine.Params) : String := Id.run do
  let mut parts := #["proj=" ++ target]
  for (key, value) in Gen.engine.Params.entries (α := α) params do
    if (match key with | "proj" | "break_cs2cs_recursion" | "o_proj" | "o_lat_p" | "o_lon_p" | "o_alpha" | "o_lon_c" | "o_lat_c" | "o_lon_1" | "o_lat_1" | "o_lon_2" | "o_lat_2" | "inv" | "lon_0" | "pm" => true | _ => false) = true then
      continue
    match value with
    | .some text =>
      parts := parts.push (key ++ "=" ++ text)
    | .none =>
      parts := parts.push key
  return Rs.join parts " "

def Gen.projections.ob_tran.child_is_cartesian {α : Type} [Num α] (name : String) : Bool :=
  match name with | "helmert" | "molobadekas" | "cart" | "geocent" | "topocentric" => true | _ => false

def Gen.projections.ob_tran.pole {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError (α × α)) := do
  if (Gen.engine.Params.flag (α := α) params "o_alpha") = true then
    let t'1 ← Gen.engine.Params.radians (α := α) params "o_lon_c"
    let lamc := t'1.getD (0.0 : α)
    let t'2 ← Gen.engine.Params.radians (α := α) params "o_lat_c"
    let phic := t'2.getD (0.0 : α)
    let t'3 ← Gen.engine.Params.radians (α := α) params "o_alpha"
    let alpha := t'3.getD (0.0 : α)
    if (Num.abs ((Num.abs phic) - (Rs.fracPi2 : α))) ≤ (Gen.projections.ob_tran.TOL (α := α) : α) then
      throw (Gen.engine.CreateError.IllegalValue "o_lat_c")
    let lamp := lamc + ((Gen.projections.ob_tran.atan2_small (α := α)) (-(Num.cos alpha)) ((-(Num.sin alpha)) * (Num.sin phic)))
    let t'4 ← (Gen.projections.ob_tran.asin_clamped (α := α)) (Rs.clampF ((Num.cos phic) * (Num.sin alpha)) (-1.0 : α) (1.0 : α))
    let pole := t'4
    return (lamp, pole)
  if (Gen.engine.Params.flag (α := α) params "o_lat_p") = true then
    let t'5 ← Gen.engine.Params.radians (α := α) params "o_lon_p"
    let lamp := t'5.getD (0.0 : α)
    let t'6 ← Gen.engine.Params.radians (α := α) params "o_lat_p"
    let pole := t'6.getD (0.0 : α)
    return (lamp, pole)
  let t'7 ← Gen.engine.Params.radians (α := α) params "o_lon_1"
  let lam1 := t'7.getD (0.0 : α)
  let t'8 ← Gen.engine.Params.radians (α := α) params "o_lat_1"
  let phi1 := t'8.getD (0.0 : α)
  let t'9 ← Gen.engine.Params.radians (α := α) params "o_lon_2"
  let lam2 := t'9.getD (0.0 : α)
  let t'10 ← Gen.engine.Params.radians (α := α) params "o_lat_2"
  let phi2 := t'10.getD (0.0 : α)
  if (Num.abs phi1) > ((Rs.fracPi2 : α) - (Gen.projections.ob_tran.TOL (α := α) : α)) then
    throw (Gen.engine.CreateError.IllegalValue "o_lat_1")
  if (Num.abs phi2) > ((Rs.fracPi2 : α) - (Gen.projections.ob_tran.TOL (α := α) : α)) then
    throw (Gen.engine.CreateError.IllegalValue "o_lat_2")
  if ((Num.abs (phi1 - phi2)) < (Gen.projections.ob_tran.TOL (α := α) : α)) ∨ ((Num.abs phi1) < (Gen.projections.ob_tran.TOL (α := α) : α)) then
    throw (Gen.engine.CreateError.IllegalValue "o_lat_1")
  let lamp := Num.atan2 ((((Num.cos phi1) * (Num.sin phi2)) * (Num.cos lam1)) - (((Num.sin phi1) * (Num.cos phi2)) * (Num.cos lam2))) ((((Num.sin phi1) * (Num.cos phi2)) * (Num.sin lam2)) - (((Num.cos phi1) * (Num.sin phi2)) * (Num.sin lam1)))
  let pole := Num.atan ((-(Num.cos (lamp - lam1))) / (Num.tan phi1))
  return (lamp, pole)

end ProjModel

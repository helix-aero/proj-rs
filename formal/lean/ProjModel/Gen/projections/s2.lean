-- Written by formal/extract from src/projections/s2.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.angle
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.s2.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "s2" then (some #["UVtoST"]) else none

def Gen.projections.s2.EPS_LAT {α : Type} [Num α] : α :=
  (1.0e-12 : α)

inductive Gen.projections.s2.Uv where
  | Linear
  | Quadratic
  | Tangent
  | None
deriving Inhabited, Repr, DecidableEq
def Gen.projections.s2.Uv.toIdx : Gen.projections.s2.Uv → Int
  | .Linear => 0
  | .Quadratic => 1
  | .Tangent => 2
  | .None => 3

structure Gen.projections.s2.S2 (α : Type) where
  frame : (Gen.engine.Frame α)
  face : Int
  uv : Gen.projections.s2.Uv
deriving Inhabited

def Gen.projections.s2.S2.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) : (α × α) :=
  (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth, Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth)

def Gen.projections.s2.geocentric_latitude {α : Type} [Num α] (phi : α) (one_es : α) : α :=
  (let limit := (Rs.fracPi2 : α) - (1.0e-9 : α); if ((Num.abs phi) > limit) ∨ (Num.eq one_es (1.0 : α)) then phi else (Num.atan ((Num.tan phi) / one_es)))

def Gen.projections.s2.S2.prepare {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) (lon : α) (lat : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lon := lon
  let mut lat := lat
  if (¬ ((Num.isFinite lon) = true)) ∨ (¬ ((Num.isFinite lat) = true)) then
    throw Gen.engine.TransformError.NonFinite
  if (Num.abs lat) > (Rs.fracPi2 : α) then
    if lat > (0.0 : α) then
      if (lat - (Rs.fracPi2 : α)) > (Gen.projections.s2.EPS_LAT (α := α) : α) then
        throw Gen.engine.TransformError.InvalidCoord
      lat := (Rs.fracPi2 : α)
    else
      if (lat - (Rs.fracPi2 : α)) < (-(Gen.projections.s2.EPS_LAT (α := α) : α)) then
        throw Gen.engine.TransformError.InvalidCoord
      else
        lat := -(Rs.fracPi2 : α)
  if self.frame.geoc = true then
    lat := (Gen.projections.s2.geocentric_latitude (α := α)) lat (Gen.ellipsoid.Ellipsoid.one_es (α := α) self.frame.earth)
  if ¬ (self.frame.over = true) then
    lon := (Gen.angle.adjlon (α := α)) lon
  return (lon, lat)

def Gen.projections.s2.S2.sphere_latitude {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) (phi : α) : α :=
  if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth) (0.0 : α) then phi else (let ratio := (Gen.ellipsoid.Ellipsoid.b (α := α) self.frame.earth) / (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth); Num.atan ((ratio * ratio) * (Num.tan phi)))

def Gen.projections.s2.uv_to_st {α : Type} [Num α] (u : α) (uv : Gen.projections.s2.Uv) : α :=
  match uv with | Gen.projections.s2.Uv.Linear => (0.5 : α) * (u + (1.0 : α)) | Gen.projections.s2.Uv.Quadratic => (if u ≥ (0.0 : α) then ((0.5 : α) * (Num.sqrt ((1.0 : α) + ((3.0 : α) * u)))) else ((1.0 : α) - ((0.5 : α) * (Num.sqrt ((1.0 : α) - ((3.0 : α) * u)))))) | Gen.projections.s2.Uv.Tangent => ((2.0 : α) * (Rs.frac1Pi : α)) * ((Num.atan u) + (Rs.fracPi4 : α)) | Gen.projections.s2.Uv.None => u

def Gen.projections.s2.xyz_to_face_uv {α : Type} [Num α] (face : Int) (x : α) (y : α) (z : α) : (α × α) :=
  match face with | 0 => (y / x, z / x) | 1 => ((-x) / y, z / y) | 2 => ((-x) / z, (-y) / z) | 3 => (z / x, y / x) | 4 => (z / y, (-x) / y) | _ => ((-y) / z, (-x) / z)

def Gen.projections.s2.S2.forward {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let t'1 ← Gen.projections.s2.S2.prepare (α := α) self coord.x coord.y
  let (lon, lat) := t'1
  let lat'2 := Gen.projections.s2.S2.sphere_latitude (α := α) self lat
  let (u, v) := (Gen.projections.s2.xyz_to_face_uv (α := α)) self.face ((Num.cos lat'2) * (Num.cos lon)) ((Num.cos lat'2) * (Num.sin lon)) (Num.sin lat'2)
  let s := (Gen.projections.s2.uv_to_st (α := α)) u self.uv
  let t := (Gen.projections.s2.uv_to_st (α := α)) v self.uv
  return ({ x := self.frame.fr_meter * (s + self.frame.x0), y := self.frame.fr_meter * (t + self.frame.y0), z := self.frame.vfr_meter * (coord.z + self.frame.z0), t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.s2.S2.geodetic_latitude {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) (phi : α) : α := Id.run do
  if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) self.frame.earth) (0.0 : α) then
    return phi
  let negative := decide (phi < (0.0 : α))
  let tanphi := Num.tan phi
  let ratio := (Gen.ellipsoid.Ellipsoid.b (α := α) self.frame.earth) / (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth)
  let xa := (Gen.ellipsoid.Ellipsoid.b (α := α) self.frame.earth) / (Num.sqrt ((tanphi * tanphi) + (ratio * ratio)))
  let mut phi'1 := Num.atan ((Num.sqrt (((Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth) * (Gen.ellipsoid.Ellipsoid.a' (α := α) self.frame.earth)) - (xa * xa))) / (ratio * xa))
  if negative = true then
    phi'1 := -phi'1
  return phi'1

def Gen.projections.s2.S2.input_kind {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Angular

def Gen.projections.s2.face_uv_to_xyz {α : Type} [Num α] (face : Int) (u : α) (v : α) : (α × α × α) :=
  (let major := (1.0 : α) / (Num.sqrt (((1.0 : α) + (u * u)) + (v * v))); let minor_u := u * major; let minor_v := v * major; match face with | 0 => (major, minor_u, minor_v) | 1 => (-minor_u, major, minor_v) | 2 => (-minor_u, -minor_v, major) | 3 => (-major, -minor_v, -minor_u) | 4 => (minor_v, -major, -minor_u) | _ => (minor_v, minor_u, -major))

def Gen.projections.s2.TAN_EPS {α : Type} [Num α] : α :=
  (1.0 : α) / (Num.ofInt (Rs.shl (1 : Int) (53 : Int)) : α)

def Gen.projections.s2.st_to_uv {α : Type} [Num α] (s : α) (uv : Gen.projections.s2.Uv) : α :=
  match uv with | Gen.projections.s2.Uv.Linear => ((2.0 : α) * s) - (1.0 : α) | Gen.projections.s2.Uv.Quadratic => (if s ≥ (0.5 : α) then (((((4.0 : α) * s) * s) - (1.0 : α)) / (3.0 : α)) else (((1.0 : α) - (((4.0 : α) * ((1.0 : α) - s)) * ((1.0 : α) - s))) / (3.0 : α))) | Gen.projections.s2.Uv.Tangent => (let s'1 := Num.tan (((Rs.fracPi2 : α) * s) - (Rs.fracPi4 : α)); s'1 + ((Gen.projections.s2.TAN_EPS (α := α) : α) * s'1)) | Gen.projections.s2.Uv.None => s

def Gen.projections.s2.S2.inverse {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if ((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := coord.z, t := coord.t } : (Gen.engine.Coord α))
  let s := (self.frame.to_meter * coord.x) - self.frame.x0
  let t := (self.frame.to_meter * coord.y) - self.frame.y0
  let (x, y, z) := (Gen.projections.s2.face_uv_to_xyz (α := α)) self.face ((Gen.projections.s2.st_to_uv (α := α)) s self.uv) ((Gen.projections.s2.st_to_uv (α := α)) t self.uv)
  let phi := Gen.projections.s2.S2.geodetic_latitude (α := α) self ((Num.acos (-z)) - (Rs.fracPi2 : α))
  return ({ x := Num.atan2 y x, y := phi, z := (self.frame.vto_meter * coord.z) - self.frame.z0, t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.s2.S2.lam0 {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) : α :=
  self.frame.lam0

def Gen.projections.s2.S2.output_kind {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Projected

def Gen.projections.s2.S2.toStep {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) : (Gen.engine.Step α) where
  forward := Gen.projections.s2.S2.forward (α := α) self
  inverse := Gen.projections.s2.S2.inverse (α := α) self
  input_kind := Gen.projections.s2.S2.input_kind (α := α) self
  output_kind := Gen.projections.s2.S2.output_kind (α := α) self

def Gen.projections.s2.S2.unit_forward {α : Type} [Num α] (self : (Gen.projections.s2.S2 α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let lat := Gen.projections.s2.S2.sphere_latitude (α := α) self phi; let (u, v) := (Gen.projections.s2.xyz_to_face_uv (α := α)) self.face ((Num.cos lat) * (Num.cos lam)) ((Num.cos lat) * (Num.sin lam)) (Num.sin lat); .ok ((Gen.projections.s2.uv_to_st (α := α)) u self.uv, (Gen.projections.s2.uv_to_st (α := α)) v self.uv))

def Gen.projections.s2.face_from_origin {α : Type} [Num α] (phi0 : α) (lam0 : α) : Int :=
  (let polar := (Rs.fracPi2 : α) - (Rs.fracPi8 : α); if phi0 ≥ polar then (2 : Int) else (if phi0 ≤ (-polar) then (5 : Int) else (if (Num.abs lam0) ≤ (Rs.fracPi4 : α) then (0 : Int) else (if (Num.abs lam0) ≤ ((Rs.fracPi2 : α) + (Rs.fracPi4 : α)) then (if lam0 > (0.0 : α) then (1 : Int) else (4 : Int)) else (3 : Int)))))

def Gen.projections.s2.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "s2" then
    return none
  let mut t'1 : Gen.projections.s2.Uv := default
  match Gen.engine.Params.text (α := α) params "UVtoST" with
  | .none | .some "quadratic" =>
    t'1 := Gen.projections.s2.Uv.Quadratic
  | .some "linear" =>
    t'1 := Gen.projections.s2.Uv.Linear
  | .some "tangent" =>
    t'1 := Gen.projections.s2.Uv.Tangent
  | .some "none" =>
    t'1 := Gen.projections.s2.Uv.None
  | .some _ =>
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for s2 parameter: should be linear, quadratic, tangent, or none.")
  let uv := t'1
  return some (Gen.projections.s2.S2.toStep (α := α) ({ face := (Gen.projections.s2.face_from_origin (α := α)) frame.phi0 frame.lam0, frame := frame, uv := uv } : (Gen.projections.s2.S2 α)))

end ProjModel

-- Written by formal/extract from src/projections/topocentric.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.errno

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.topocentric.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "topocentric" then (some #["X_0", "Y_0", "Z_0", "h_0"]) else none

structure Gen.projections.topocentric.Topo (α : Type) where
  x0 : α
  y0 : α
  z0 : α
  sinphi : α
  cosphi : α
  sinlam : α
  coslam : α
deriving Inhabited

def Gen.projections.topocentric.Topo.distance_ellipsoid {α : Type} [Num α] (self : (Gen.projections.topocentric.Topo α)) : (α × α) :=
  ((1.0 : α), (0.0 : α))

def Gen.projections.topocentric.Topo.forward {α : Type} [Num α] (self : (Gen.projections.topocentric.Topo α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if (((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true)) ∨ ((Num.isNan coord.z) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := (Num.nan : α), t := coord.t } : (Gen.engine.Coord α))
  let dx := coord.x - self.x0
  let dy := coord.y - self.y0
  let dz := coord.z - self.z0
  return ({ x := ((-dx) * self.sinlam) + (dy * self.coslam), y := ((((-dx) * self.sinphi) * self.coslam) - ((dy * self.sinphi) * self.sinlam)) + (dz * self.cosphi), z := (((dx * self.cosphi) * self.coslam) + ((dy * self.cosphi) * self.sinlam)) + (dz * self.sinphi), t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.topocentric.Topo.input_kind {α : Type} [Num α] (self : (Gen.projections.topocentric.Topo α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

def Gen.projections.topocentric.Topo.inverse {α : Type} [Num α] (self : (Gen.projections.topocentric.Topo α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  if (((Num.isNan coord.x) = true) ∨ ((Num.isNan coord.y) = true)) ∨ ((Num.isNan coord.z) = true) then
    return ({ x := (Num.nan : α), y := (Num.nan : α), z := (Num.nan : α), t := coord.t } : (Gen.engine.Coord α))
  let (x, y, z) := (coord.x, coord.y, coord.z)
  return ({ x := ((self.x0 - (x * self.sinlam)) - ((y * self.sinphi) * self.coslam)) + ((z * self.cosphi) * self.coslam), y := ((self.y0 + (x * self.coslam)) - ((y * self.sinphi) * self.sinlam)) + ((z * self.cosphi) * self.sinlam), z := (self.z0 + (y * self.cosphi)) + (z * self.sinphi), t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.topocentric.Topo.output_kind {α : Type} [Num α] (self : (Gen.projections.topocentric.Topo α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Cartesian

def Gen.projections.topocentric.Topo.toStep {α : Type} [Num α] (self : (Gen.projections.topocentric.Topo α)) : (Gen.engine.Step α) where
  forward := Gen.projections.topocentric.Topo.forward (α := α) self
  inverse := Gen.projections.topocentric.Topo.inverse (α := α) self
  input_kind := Gen.projections.topocentric.Topo.input_kind (α := α) self
  output_kind := Gen.projections.topocentric.Topo.output_kind (α := α) self

def Gen.projections.topocentric.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "topocentric" then
    return none
  let has_x := Gen.engine.Params.flag (α := α) params "X_0"
  let has_y := Gen.engine.Params.flag (α := α) params "Y_0"
  let has_z := Gen.engine.Params.flag (α := α) params "Z_0"
  let has_lon := Gen.engine.Params.flag (α := α) params "lon_0"
  let has_lat := Gen.engine.Params.flag (α := α) params "lat_0"
  let has_h := Gen.engine.Params.flag (α := α) params "h_0"
  if (¬ (has_x = true)) ∧ (¬ (has_lon = true)) then
    throw ((Gen.engine.CreateError.missing (α := α)) "missing X_0 or lon_0")
  if (((has_x = true) ∨ (has_y = true)) ∨ (has_z = true)) ∧ (((has_lon = true) ∨ (has_lat = true)) ∨ (has_h = true)) then
    throw ((Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_MUTUALLY_EXCLUSIVE_ARGS (α := α) : Int) "(X_0,Y_0,Z_0) and (lon_0,lat_0,h_0) are mutually exclusive")
  if (has_x = true) ∧ ((¬ (has_y = true)) ∨ (¬ (has_z = true))) then
    throw ((Gen.engine.CreateError.missing (α := α)) "missing Y_0 and/or Z_0")
  if (has_lon = true) ∧ (¬ (has_lat = true)) then
    throw ((Gen.engine.CreateError.missing (α := α)) "missing lat_0")
  let mut t'1 : (α × α × α × α × α) := default
  if has_x = true then
    let t'2 ← Gen.engine.Params.number (α := α) params "X_0"
    let x0 := t'2.getD (0.0 : α)
    let t'3 ← Gen.engine.Params.number (α := α) params "Y_0"
    let y0 := t'3.getD (0.0 : α)
    let t'4 ← Gen.engine.Params.number (α := α) params "Z_0"
    let z0 := t'4.getD (0.0 : α)
    let (lam, phi, _) := (Gen.engine.cartesian_to_geodetic (α := α)) frame.earth x0 y0 z0
    t'1 := (x0, y0, z0, lam, phi)
  else
    let t'5 ← Gen.engine.Params.number (α := α) params "h_0"
    let height := t'5.getD (0.0 : α)
    let (x0, y0, z0) := (Gen.engine.geodetic_to_cartesian (α := α)) frame.earth frame.lam0 frame.phi0 height
    t'1 := (x0, y0, z0, frame.lam0, frame.phi0)
  let (x0, y0, z0, lam, phi) := t'1
  return some (Gen.projections.topocentric.Topo.toStep (α := α) ({ x0 := x0, y0 := y0, z0 := z0, sinphi := Num.sin phi, cosphi := Num.cos phi, sinlam := Num.sin lam, coslam := Num.cos lam } : (Gen.projections.topocentric.Topo α)))

end ProjModel

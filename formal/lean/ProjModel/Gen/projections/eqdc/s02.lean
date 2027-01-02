-- Written by formal/extract from src/projections/eqdc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.eqdc.s00
import ProjModel.Gen.projections.eqdc.s01
import ProjModel.Gen.projections.globe.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.eqdc.Eqdc.inverse {α : Type} [Num α] (self : (Gen.projections.eqdc.Eqdc α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  y := self.rho0 - y
  let mut rho := Num.hypot x y
  if Num.eq rho (0.0 : α) then
    let phi := if self.n > (0.0 : α) then (Rs.fracPi2 : α) else (-(Rs.fracPi2 : α))
    return ((0.0 : α), phi)
  if self.n < (0.0 : α) then
    rho := -rho
    x := -x
    y := -y
  let mut phi := self.c - rho
  match self.meridian with
  | some meridian =>
    phi := Gen.projmath.Meridian.inverse (α := α) meridian phi
  | _ =>
    pure ()
  (Gen.projections.globe.on_globe (α := α)) ((Num.atan2 x y) / self.n) phi

@[nospecialize] def Gen.projections.eqdc.Eqdc.toKernel {α : Type} [Num α] (self : (Gen.projections.eqdc.Eqdc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.eqdc.Eqdc.forward (α := α) self, inverse := Gen.projections.eqdc.Eqdc.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.eqdc.build {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_1"
  let phi1 := t'1.getD (0.0 : α)
  let t'2 ← Gen.engine.Params.radians (α := α) params "lat_2"
  let phi2 := t'2.getD (0.0 : α)
  if (Num.abs phi1) > (Rs.fracPi2 : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_1: |lat_1| should be <= 90°")
  if (Num.abs phi2) > (Rs.fracPi2 : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_2: |lat_2| should be <= 90°")
  if (Num.abs (phi1 + phi2)) < (Gen.projections.eqdc.EPS10 (α := α) : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_1 and lat_2: |lat_1 + lat_2| should be > 0")
  let secant := decide ((Num.abs (phi1 - phi2)) ≥ (Gen.projections.eqdc.EPS10 (α := α) : α))
  let mut n := Num.sin phi1
  let cosphi := Num.cos phi1
  let ellips := decide ((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) > (0.0 : α))
  let mut t'3 : (α × α × (Option (Gen.projmath.Meridian α))) := default
  if ellips = true then
    let meridian := (Gen.projmath.Meridian.new (α := α)) (Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth)
    let m1 := (Gen.projmath.msfn (α := α)) (Num.sin phi1) cosphi (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth)
    let ml1 := Gen.projmath.Meridian.forward (α := α) meridian phi1
    if secant = true then
      let m2 := (Gen.projmath.msfn (α := α)) (Num.sin phi2) (Num.cos phi2) (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth)
      let ml2 := Gen.projmath.Meridian.forward (α := α) meridian phi2
      if Num.eq ml1 ml2 then
        throw ((Gen.engine.CreateError.illegal (α := α)) "Eccentricity too close to 1")
      n := (m1 - m2) / (ml2 - ml1)
      if Num.eq n (0.0 : α) then
        throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for eccentricity")
    let c := ml1 + (m1 / n)
    let rho0 := c - (Gen.projmath.Meridian.forward (α := α) meridian frame.phi0)
    t'3 := (c, rho0, some meridian)
  else
    if secant = true then
      n := (cosphi - (Num.cos phi2)) / (phi2 - phi1)
    if Num.eq n (0.0 : α) then
      throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_1 and lat_2: lat_1 + lat_2 should be > 0")
    let c := phi1 + (cosphi / n)
    t'3 := (c, c - frame.phi0, none)
  let (c, rho0, meridian) := t'3
  return (Gen.engine.classic_step (α := α)) frame (Gen.projections.eqdc.Eqdc.toKernel (α := α) ({ n := n, rho0 := rho0, c := c, meridian := meridian } : (Gen.projections.eqdc.Eqdc α)))

end ProjModel

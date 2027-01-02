-- Written by formal/extract from src/projections/aea.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.aea.s00
import ProjModel.Gen.projections.aea.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.aea.Aea.toKernel {α : Type} [Num α] (self : (Gen.projections.aea.Aea α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.aea.Aea.forward (α := α) self, inverse := Gen.projections.aea.Aea.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.aea.build {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) (leac : Bool) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let mut t'1 : (α × α) := default
  if leac = true then
    let t'2 ← Gen.engine.Params.radians (α := α) params "lat_1"
    let phi2 := t'2.getD (0.0 : α)
    let mut t'3 : α := default
    let t'4 ← Gen.engine.Params.switch (α := α) params "south"
    if t'4 = true then
      t'3 := -(Rs.fracPi2 : α)
    else
      t'3 := (Rs.fracPi2 : α)
    let phi1 := t'3
    t'1 := (phi1, phi2)
  else
    let t'5 ← Gen.engine.Params.radians (α := α) params "lat_1"
    let phi1 := t'5.getD (0.0 : α)
    let t'6 ← Gen.engine.Params.radians (α := α) params "lat_2"
    let phi2 := t'6.getD (0.0 : α)
    t'1 := (phi1, phi2)
  let (phi1, phi2) := t'1
  if (Num.abs phi1) > (Rs.fracPi2 : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_1: |lat_1| should be <= 90°")
  if (Num.abs phi2) > (Rs.fracPi2 : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_2: |lat_2| should be <= 90°")
  if (Num.abs (phi1 + phi2)) < (Gen.projections.aea.EPS10 (α := α) : α) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for lat_1 and lat_2: |lat_1 + lat_2| should be > 0")
  let earth := frame.earth
  let mut cone_n := Num.sin phi1
  let sinphi := Num.sin phi1
  let cosphi := Num.cos phi1
  let secant := decide ((Num.abs (phi1 - phi2)) ≥ (Gen.projections.aea.EPS10 (α := α) : α))
  let ellips := decide ((Gen.ellipsoid.Ellipsoid.es' (α := α) earth) > (0.0 : α))
  let mut t'7 : (α × α × α × α × α × α) := default
  if ellips = true then
    let m1 := (Gen.projmath.msfn (α := α)) sinphi cosphi (Gen.ellipsoid.Ellipsoid.es' (α := α) earth)
    let ml1 := (Gen.projmath.authalic_q (α := α)) sinphi (Gen.ellipsoid.Ellipsoid.e' (α := α) earth) (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth)
    if secant = true then
      let sin2 := Num.sin phi2
      let cos2 := Num.cos phi2
      let m2 := (Gen.projmath.msfn (α := α)) sin2 cos2 (Gen.ellipsoid.Ellipsoid.es' (α := α) earth)
      let ml2 := (Gen.projmath.authalic_q (α := α)) sin2 (Gen.ellipsoid.Ellipsoid.e' (α := α) earth) (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth)
      if Num.eq ml2 ml1 then
        throw (Gen.engine.CreateError.IllegalValue "lat_2")
      cone_n := ((m1 * m1) - (m2 * m2)) / (ml2 - ml1)
      if Num.eq cone_n (0.0 : α) then
        throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for eccentricity")
    let ec := (1.0 : α) - ((((0.5 : α) * (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth)) * (Num.ln (((1.0 : α) - (Gen.ellipsoid.Ellipsoid.e' (α := α) earth)) / ((1.0 : α) + (Gen.ellipsoid.Ellipsoid.e' (α := α) earth))))) / (Gen.ellipsoid.Ellipsoid.e' (α := α) earth))
    let c := (m1 * m1) + (cone_n * ml1)
    let dd := (1.0 : α) / cone_n
    let rho_arg := c - (cone_n * ((Gen.projmath.authalic_q (α := α)) (Num.sin frame.phi0) (Gen.ellipsoid.Ellipsoid.e' (α := α) earth) (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth)))
    if rho_arg < (0.0 : α) then
      throw (Gen.engine.CreateError.IllegalValue "lat_0")
    let rho0 := dd * (Num.sqrt rho_arg)
    t'7 := ((0.0 : α), c, dd, rho0, ec, (Gen.projmath.authalic_q (α := α)) (1.0 : α) (Gen.ellipsoid.Ellipsoid.e' (α := α) earth) (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth))
  else
    if secant = true then
      cone_n := (0.5 : α) * (cone_n + (Num.sin phi2))
    if Num.eq cone_n (0.0 : α) then
      throw (Gen.engine.CreateError.IllegalValue "lat_1")
    let n2 := cone_n + cone_n
    let c := (cosphi * cosphi) + (n2 * sinphi)
    let dd := (1.0 : α) / cone_n
    let rho_arg := c - (n2 * (Num.sin frame.phi0))
    if rho_arg < (0.0 : α) then
      throw (Gen.engine.CreateError.IllegalValue "lat_0")
    let rho0 := dd * (Num.sqrt rho_arg)
    t'7 := (n2, c, dd, rho0, (0.0 : α), (0.0 : α))
  let (n2, c, dd, rho0, ec, qp) := t'7
  return (Gen.engine.classic_step (α := α)) frame (Gen.projections.aea.Aea.toKernel (α := α) ({ ellips := ellips, cone_n := cone_n, n2 := n2, c := c, dd := dd, rho0 := rho0, ec := ec, qp := qp, e := Gen.ellipsoid.Ellipsoid.e' (α := α) earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth, one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) earth, third_n := Gen.ellipsoid.Ellipsoid.n' (α := α) earth } : (Gen.projections.aea.Aea α)))

end ProjModel

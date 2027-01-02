-- Written by formal/extract from src/projections/imw_p.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.globe.s01
import ProjModel.Gen.projections.imw_p.s00
import ProjModel.Gen.projections.imw_p.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.imw_p.Imw.inverse {α : Type} [Num α] (self : (Gen.projections.imw_p.Imw α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut phi := self.phi2
  let mut lam := x / (Num.cos phi)
  let mut yc : α := default
  let mut tx : α := default
  let mut ty : α := default
  let mut i := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    let located := Gen.projections.imw_p.Imw.locate (α := α) self lam phi
    tx := located.1
    ty := located.2.1
    yc := located.2.2
    let denom := ty - yc
    if (¬ Num.eq denom (0.0 : α)) ∨ ((Num.abs (ty - y)) > (Gen.projections.imw_p.TOL (α := α) : α)) then
      if Num.eq denom (0.0 : α) then
        throw Gen.engine.TransformError.OutsideDomain
      phi := (((phi - self.phi1) * (y - yc)) / denom) + self.phi1
    if (¬ Num.eq tx (0.0 : α)) ∧ ((Num.abs (tx - x)) > (Gen.projections.imw_p.TOL (α := α) : α)) then
      lam := (lam * x) / tx
    i := i + (1 : Int)
    if (i ≥ (1000 : Int)) ∨ (((Num.abs (tx - x)) ≤ (Gen.projections.imw_p.TOL (α := α) : α)) ∧ ((Num.abs (ty - y)) ≤ (Gen.projections.imw_p.TOL (α := α) : α))) then
      break
  if i = (1000 : Int) then
    throw Gen.engine.TransformError.OutsideDomain
  else
    (Gen.projections.globe.on_globe (α := α)) lam phi

@[nospecialize] def Gen.projections.imw_p.Imw.toKernel {α : Type} [Num α] (self : (Gen.projections.imw_p.Imw α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.imw_p.Imw.forward (α := α) self, inverse := Gen.projections.imw_p.Imw.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.imw_p.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "imw_p" then
    return none
  if (¬ ((Gen.engine.Params.flag (α := α) params "lat_1") = true)) ∨ (¬ ((Gen.engine.Params.flag (α := α) params "lat_2") = true)) then
    throw (Gen.engine.CreateError.IllegalValue "lat_1")
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_1"
  let mut phi1 := t'1.getD (0.0 : α)
  let t'2 ← Gen.engine.Params.radians (α := α) params "lat_2"
  let mut phi2 := t'2.getD (0.0 : α)
  let del := (0.5 : α) * (phi2 - phi1)
  let sig := (0.5 : α) * (phi2 + phi1)
  if ((Num.abs del) < (Gen.projections.imw_p.EPS (α := α) : α)) ∨ ((Num.abs sig) < (Gen.projections.imw_p.EPS (α := α) : α)) then
    throw (Gen.engine.CreateError.IllegalValue "lat_1")
  if phi2 < phi1 then
    let t'3 := phi1
    phi1 := phi2
    phi2 := t'3
  let mut t'4 : α := default
  if (Gen.engine.Params.flag (α := α) params "lon_1") = true then
    let t'5 ← Gen.engine.Params.radians (α := α) params "lon_1"
    t'4 := t'5.getD (0.0 : α)
  else
    let degrees := Rs.toDegrees (Num.abs sig)
    let width := if degrees ≤ (60.0 : α) then (2.0 : α) else (if degrees ≤ (76.0 : α) then (4.0 : α) else (8.0 : α))
    t'4 := Rs.toRadians width
  let lam1 := t'4
  let es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth
  let (mode, x1, y1, sin1, r1) := if ¬ Num.eq phi1 (0.0 : α) then (let (x, y, sine, radius) := (Gen.projections.imw_p.standard_parallel (α := α)) es phi1 lam1; (Gen.projections.imw_p.Mode.NeitherZero, x, y, sine, radius)) else (Gen.projections.imw_p.Mode.Phi1Zero, lam1, (0.0 : α), (0.0 : α), (0.0 : α))
  let (mode'6, x2, t2, sin2, r2) := if ¬ Num.eq phi2 (0.0 : α) then (let (x, y, sine, radius) := (Gen.projections.imw_p.standard_parallel (α := α)) es phi2 lam1; (mode, x, y, sine, radius)) else (Gen.projections.imw_p.Mode.Phi2Zero, lam1, (0.0 : α), (0.0 : α), (0.0 : α))
  let meridian := (Gen.projmath.Meridian.new (α := α)) (Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth)
  let m1 := Gen.projmath.Meridian.forward (α := α) meridian phi1
  let m2 := Gen.projmath.Meridian.forward (α := α) meridian phi2
  let dt := m2 - m1
  let ds := x2 - x1
  let y2 := (Num.sqrt ((dt * dt) - (ds * ds))) + y1
  let inv := (1.0 : α) / dt
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.imw_p.Imw.toKernel (α := α) ({ p_coeff := ((m2 * y1) - (m1 * y2)) * inv, pp := ((m2 * x1) - (m1 * x2)) * inv, q_coeff := (y2 - y1) * inv, qp := (x2 - x1) * inv, r1 := r1, r2 := r2, sin1 := sin1, sin2 := sin2, c2 := y2 - t2, phi1 := phi1, phi2 := phi2, mode := mode'6, es := es, meridian := meridian } : (Gen.projections.imw_p.Imw α))))

end ProjModel

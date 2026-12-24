-- Written by formal/extract from src/projections/imw_p.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.imw_p.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "imw_p" then (some #["lat_1", "lat_2", "lon_1"]) else none

def Gen.projections.imw_p.EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

inductive Gen.projections.imw_p.Mode where
  | NeitherZero
  | Phi1Zero
  | Phi2Zero
deriving Inhabited, Repr, DecidableEq
def Gen.projections.imw_p.Mode.toIdx : Gen.projections.imw_p.Mode → Int
  | .NeitherZero => 0
  | .Phi1Zero => 1
  | .Phi2Zero => 2

structure Gen.projections.imw_p.Imw (α : Type) where
  p_coeff : α
  pp : α
  q_coeff : α
  qp : α
  r1 : α
  r2 : α
  sin1 : α
  sin2 : α
  c2 : α
  phi1 : α
  phi2 : α
  mode : Gen.projections.imw_p.Mode
  es : α
  meridian : (Gen.projmath.Meridian α)
deriving Inhabited

def Gen.projections.imw_p.Imw.locate {α : Type} [Num α] (self : (Gen.projections.imw_p.Imw α)) (lam : α) (phi : α) (yc_in : α) : (α × α × α) := Id.run do
  if Num.eq phi (0.0 : α) then
    return (lam, (0.0 : α), yc_in)
  let sine := Num.sin phi
  let distance := Gen.projmath.Meridian.forward (α := α) self.meridian phi
  let xa := self.pp + (self.qp * distance)
  let ya := self.p_coeff + (self.q_coeff * distance)
  let radius := (1.0 : α) / ((Num.tan phi) * (Num.sqrt ((1.0 : α) - ((self.es * sine) * sine))))
  let mut c := Num.sqrt ((radius * radius) - (xa * xa))
  if phi < (0.0 : α) then
    c := -c
  c := c + (ya - radius)
  let (xb, yb) := if self.mode = Gen.projections.imw_p.Mode.Phi2Zero then (lam, self.c2) else (let t := lam * self.sin2; (self.r2 * (Num.sin t), self.c2 + (self.r2 * ((1.0 : α) - (Num.cos t)))))
  let (xc, yc) := if self.mode = Gen.projections.imw_p.Mode.Phi1Zero then (lam, (0.0 : α)) else (let t := lam * self.sin1; (self.r1 * (Num.sin t), self.r1 * ((1.0 : α) - (Num.cos t))))
  let slope := (xb - xc) / (yb - yc)
  let intercept := xc + (slope * ((c + radius) - yc))
  let mut x := slope * (Num.sqrt (((radius * radius) * ((1.0 : α) + (slope * slope))) - (intercept * intercept)))
  if phi > (0.0 : α) then
    x := -x
  x := (intercept + x) / ((1.0 : α) + (slope * slope))
  let mut y := Num.sqrt ((radius * radius) - (x * x))
  if phi > (0.0 : α) then
    y := -y
  y := y + (c + radius)
  return (x, y, yc)

def Gen.projections.imw_p.Imw.forward {α : Type} [Num α] (self : (Gen.projections.imw_p.Imw α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let (x, y, _) := Gen.projections.imw_p.Imw.locate (α := α) self lam phi (0.0 : α); .ok (x, y))

def Gen.projections.imw_p.TOL {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def Gen.projections.imw_p.Imw.inverse {α : Type} [Num α] (self : (Gen.projections.imw_p.Imw α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut phi := self.phi2
  let mut lam := x / (Num.cos phi)
  let mut yc := (0.0 : α)
  let mut tx : α := default
  let mut ty : α := default
  let mut i := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    let located := Gen.projections.imw_p.Imw.locate (α := α) self lam phi yc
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
    return (lam, phi)

def Gen.projections.imw_p.standard_parallel {α : Type} [Num α] (es : α) (phi : α) (lam1 : α) : (α × α × α × α) :=
  (let sine := Num.sin phi; let radius := (1.0 : α) / ((Num.tan phi) * (Num.sqrt ((1.0 : α) - ((es * sine) * sine)))); let angle := lam1 * sine; let y := radius * ((1.0 : α) - (Num.cos angle)); let x := radius * (Num.sin angle); (x, y, sine, radius))

def Gen.projections.imw_p.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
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
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.imw_p.Imw.forward (α := α) ({ p_coeff := ((m2 * y1) - (m1 * y2)) * inv, pp := ((m2 * x1) - (m1 * x2)) * inv, q_coeff := (y2 - y1) * inv, qp := (x2 - x1) * inv, r1 := r1, r2 := r2, sin1 := sin1, sin2 := sin2, c2 := y2 - t2, phi1 := phi1, phi2 := phi2, mode := mode'6, es := es, meridian := meridian } : (Gen.projections.imw_p.Imw α))) (Gen.projections.imw_p.Imw.inverse (α := α) ({ p_coeff := ((m2 * y1) - (m1 * y2)) * inv, pp := ((m2 * x1) - (m1 * x2)) * inv, q_coeff := (y2 - y1) * inv, qp := (x2 - x1) * inv, r1 := r1, r2 := r2, sin1 := sin1, sin2 := sin2, c2 := y2 - t2, phi1 := phi1, phi2 := phi2, mode := mode'6, es := es, meridian := meridian } : (Gen.projections.imw_p.Imw α))))

end ProjModel

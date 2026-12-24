-- Written by formal/extract from src/projections/imw_p.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.engine
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.imw_p

def extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "imw_p" then (some #["lat_1", "lat_2", "lon_1"]) else none

def EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

inductive Mode where
  | NeitherZero
  | Phi1Zero
  | Phi2Zero
deriving Inhabited, Repr, DecidableEq
def Mode.toIdx : Mode → Int
  | .NeitherZero => 0
  | .Phi1Zero => 1
  | .Phi2Zero => 2

structure Imw (α : Type) where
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

def Imw.locate {α : Type} [Num α] (self : (Gen.projections.imw_p.Imw α)) (lam : α) (phi : α) (yc_in : α) : (α × α × α) := Id.run do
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

def Imw.forward {α : Type} [Num α] (self : (Gen.projections.imw_p.Imw α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let (x, y, _) := Gen.projections.imw_p.Imw.locate (α := α) self lam phi (0.0 : α); .ok (x, y))

def TOL {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def Imw.inverse {α : Type} [Num α] (self : (Gen.projections.imw_p.Imw α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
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

def standard_parallel {α : Type} [Num α] (es : α) (phi : α) (lam1 : α) : (α × α × α × α) :=
  (let sine := Num.sin phi; let radius := (1.0 : α) / ((Num.tan phi) * (Num.sqrt ((1.0 : α) - ((es * sine) * sine)))); let angle := lam1 * sine; let y := radius * ((1.0 : α) - (Num.cos angle)); let x := radius * (Num.sin angle); (x, y, sine, radius))

end Gen.projections.imw_p

end ProjModel

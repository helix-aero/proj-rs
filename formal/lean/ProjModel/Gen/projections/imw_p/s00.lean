-- Written by formal/extract from src/projections/imw_p.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.imw_p.EPS {α : Type} [Num α] : α :=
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

@[nospecialize] def Gen.projections.imw_p.FLAT {α : Type} [Num α] : α :=
  (1.0e-5 : α)

@[nospecialize] def Gen.projections.imw_p.Imw.locate {α : Type} [Num α] (self : (Gen.projections.imw_p.Imw α)) (lam : α) (phi : α) : (α × α × α) := Id.run do
  let sine := Num.sin phi
  let distance := Gen.projmath.Meridian.forward (α := α) self.meridian phi
  let xa := self.pp + (self.qp * distance)
  let ya := self.p_coeff + (self.q_coeff * distance)
  let radius := (1.0 : α) / ((Num.tan phi) * (Num.sqrt ((1.0 : α) - ((self.es * sine) * sine))))
  let (xb, yb) := if self.mode = Gen.projections.imw_p.Mode.Phi2Zero then (lam, self.c2) else (let t := lam * self.sin2; (self.r2 * (Num.sin t), self.c2 + (self.r2 * ((1.0 : α) - (Num.cos t)))))
  let (xc, yc) := if self.mode = Gen.projections.imw_p.Mode.Phi1Zero then (lam, (0.0 : α)) else (let t := lam * self.sin1; (self.r1 * (Num.sin t), self.r1 * ((1.0 : α) - (Num.cos t))))
  let slope := (xb - xc) / (yb - yc)
  if (Num.abs phi) < (Gen.projections.imw_p.FLAT (α := α) : α) then
    let curvature := (Num.tan phi) * (Num.sqrt ((1.0 : α) - ((self.es * sine) * sine)))
    let straight := xc + (slope * (ya - yc))
    let y := ya + (((0.5 : α) * curvature) * ((straight * straight) - (xa * xa)))
    return (xc + (slope * (y - yc)), y, yc)
  let mut c := Num.sqrt ((radius * radius) - (xa * xa))
  if phi < (0.0 : α) then
    c := -c
  c := c + (ya - radius)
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

@[nospecialize] def Gen.projections.imw_p.TOL {α : Type} [Num α] : α :=
  (1.0e-10 : α)

@[nospecialize] def Gen.projections.imw_p.standard_parallel {α : Type} [Num α] (es : α) (phi : α) (lam1 : α) : (α × α × α × α) :=
  (let sine := Num.sin phi; let radius := (1.0 : α) / ((Num.tan phi) * (Num.sqrt ((1.0 : α) - ((es * sine) * sine)))); let angle := lam1 * sine; let y := radius * ((1.0 : α) - (Num.cos angle)); let x := radius * (Num.sin angle); (x, y, sine, radius))

@[nospecialize] def Gen.projections.imw_p.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "imw_p" then (some #["lat_1", "lat_2", "lon_1"]) else none

end ProjModel

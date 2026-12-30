-- Written by formal/extract from src/projections/more.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.more.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.more.NatEarth2.forward {α : Type} [Num α] (self : Gen.projections.more.NatEarth2) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let A0 : α := (0.84719 : α); let A1 : α := (-0.13063 : α); let A2 : α := (-0.04515 : α); let A3 : α := (0.05494 : α); let A4 : α := (-0.02326 : α); let A5 : α := (0.00331 : α); let B0 : α := (1.01183 : α); let B1 : α := (-0.02625 : α); let B2 : α := (0.01926 : α); let B3 : α := (-0.00396 : α); let phi2 := phi * phi; let phi4 := phi2 * phi2; let phi6 := phi2 * phi4; .ok (lam * ((A0 + (A1 * phi2)) + ((phi6 * phi6) * (((A2 + (A3 * phi2)) + (A4 * phi4)) + (A5 * phi6)))), phi * (B0 + ((phi4 * phi4) * ((B1 + (B2 * phi2)) + (B3 * phi4))))))

@[nospecialize] def Gen.projections.more.NatEarth2.inverse {α : Type} [Num α] (self : Gen.projections.more.NatEarth2) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut y := y
  let A0 : α := (0.84719 : α)
  let A1 : α := (-0.13063 : α)
  let A2 : α := (-0.04515 : α)
  let A3 : α := (0.05494 : α)
  let A4 : α := (-0.02326 : α)
  let A5 : α := (0.00331 : α)
  let B0 : α := (1.01183 : α)
  let B1 : α := (-0.02625 : α)
  let B2 : α := (0.01926 : α)
  let B3 : α := (-0.00396 : α)
  let C1 : α := (9.0 : α) * B1
  let C2 : α := (11.0 : α) * B2
  let C3 : α := (13.0 : α) * B3
  let max_y := ((0.84719 : α) * (0.535117535153096 : α)) * (Num.pi : α)
  y := Rs.clampF y (-max_y) max_y
  let mut yc := y
  let mut guard := (100 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (guard ≠ (0 : Int)) then break
    let y2 := yc * yc
    let y4 := y2 * y2
    let f := (yc * (B0 + ((y4 * y4) * ((B1 + (B2 * y2)) + (B3 * y4))))) - y
    let slope := B0 + ((y4 * y4) * ((C1 + (C2 * y2)) + (C3 * y4)))
    let tol := f / slope
    yc := yc - tol
    if (Num.abs tol) < (1.0e-11 : α) then
      break
    guard := guard - (1 : Int)
  if guard = (0 : Int) then
    throw Gen.engine.TransformError.OutsideDomain
  let y2 := yc * yc
  let y4 := y2 * y2
  let y6 := y2 * y4
  let lam := x / ((A0 + (A1 * y2)) + ((y6 * y6) * (((A2 + (A3 * y2)) + (A4 * y4)) + (A5 * y6))))
  return (lam, yc)

@[nospecialize] def Gen.projections.more.NatEarth2.toKernel {α : Type} [Num α] (self : Gen.projections.more.NatEarth2) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.NatEarth2.forward (α := α) self, inverse := Gen.projections.more.NatEarth2.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.more.NatEarth.forward {α : Type} [Num α] (self : Gen.projections.more.NatEarth) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let A0 : α := (0.8707 : α); let A1 : α := (-0.131979 : α); let A2 : α := (-0.013791 : α); let A3 : α := (0.003971 : α); let A4 : α := (-0.001529 : α); let B0 : α := (1.007226 : α); let B1 : α := (0.015085 : α); let B2 : α := (-0.044475 : α); let B3 : α := (0.028874 : α); let B4 : α := (-0.005916 : α); let phi2 := phi * phi; let phi4 := phi2 * phi2; .ok (lam * (A0 + (phi2 * (A1 + (phi2 * (A2 + ((phi4 * phi2) * (A3 + (phi2 * A4)))))))), phi * (B0 + (phi2 * (B1 + (phi4 * ((B2 + (B3 * phi2)) + (B4 * phi4))))))))

@[nospecialize] def Gen.projections.more.NatEarth.inverse {α : Type} [Num α] (self : Gen.projections.more.NatEarth) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut y := y
  let A0 : α := (0.8707 : α)
  let A1 : α := (-0.131979 : α)
  let A2 : α := (-0.013791 : α)
  let A3 : α := (0.003971 : α)
  let A4 : α := (-0.001529 : α)
  let B0 : α := (1.007226 : α)
  let B1 : α := (0.015085 : α)
  let B2 : α := (-0.044475 : α)
  let B3 : α := (0.028874 : α)
  let B4 : α := (-0.005916 : α)
  let C1 : α := (3.0 : α) * B1
  let C2 : α := (7.0 : α) * B2
  let C3 : α := (9.0 : α) * B3
  let C4 : α := (11.0 : α) * B4
  let max_y := ((0.8707 : α) * (0.52 : α)) * (Num.pi : α)
  y := Rs.clampF y (-max_y) max_y
  let mut yc := y
  let mut guard := (100 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (guard ≠ (0 : Int)) then break
    let y2 := yc * yc
    let y4 := y2 * y2
    let f := (yc * (B0 + (y2 * (B1 + (y4 * ((B2 + (B3 * y2)) + (B4 * y4))))))) - y
    let slope := B0 + (y2 * (C1 + (y4 * ((C2 + (C3 * y2)) + (C4 * y4)))))
    let tol := f / slope
    yc := yc - tol
    if (Num.abs tol) < (1.0e-11 : α) then
      break
    guard := guard - (1 : Int)
  if guard = (0 : Int) then
    throw Gen.engine.TransformError.OutsideDomain
  let y2 := yc * yc
  let lam := x / (A0 + (y2 * (A1 + (y2 * (A2 + (((y2 * y2) * y2) * (A3 + (y2 * A4))))))))
  return (lam, yc)

@[nospecialize] def Gen.projections.more.NatEarth.toKernel {α : Type} [Num α] (self : Gen.projections.more.NatEarth) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.NatEarth.forward (α := α) self, inverse := Gen.projections.more.NatEarth.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.more.Nicol.forward {α : Type} [Num α] (self : Gen.projections.more.Nicol) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let EPS : α := (1.0e-10 : α)
  let pole := decide ((Num.abs ((Num.abs phi) - (Rs.fracPi2 : α))) < EPS)
  if ((Num.abs lam) > ((Rs.fracPi2 : α) + EPS)) ∧ (¬ (pole = true)) then
    throw Gen.engine.TransformError.OutsideDomain
  if (Num.abs lam) < EPS then
    return ((0.0 : α), phi)
  if (Num.abs phi) < EPS then
    return (lam, (0.0 : α))
  if (Num.abs ((Num.abs lam) - (Rs.fracPi2 : α))) < EPS then
    return (lam * (Num.cos phi), (Rs.fracPi2 : α) * (Num.sin phi))
  if pole = true then
    return ((0.0 : α), phi)
  let tb := ((Rs.fracPi2 : α) / lam) - (lam / (Rs.fracPi2 : α))
  let c := phi / (Rs.fracPi2 : α)
  let sp := Num.sin phi
  let d := ((1.0 : α) - (c * c)) / (sp - c)
  let mut r2 := tb / d
  r2 := r2 * r2
  let m := (((tb * sp) / d) - ((0.5 : α) * tb)) / ((1.0 : α) + r2)
  let n := ((sp / r2) + ((0.5 : α) * d)) / ((1.0 : α) + ((1.0 : α) / r2))
  let mut x := Num.sqrt ((m * m) + ((Num.powi (Num.cos phi) (2 : Int)) / ((1.0 : α) + r2)))
  x := (Rs.fracPi2 : α) * (m + (if lam < (0.0 : α) then (-x) else x))
  let mut y := Num.sqrt ((n * n) - (((((sp * sp) / r2) + (d * sp)) - (1.0 : α)) / ((1.0 : α) + ((1.0 : α) / r2))))
  y := (Rs.fracPi2 : α) * (n + (if phi < (0.0 : α) then y else (-y)))
  return (x, y)

@[nospecialize] def Gen.projections.more.Nicol.inverse {α : Type} [Num α] (self : Gen.projections.more.Nicol) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .error Gen.engine.TransformError.NoInverse

@[nospecialize] def Gen.projections.more.Nicol.toKernel {α : Type} [Num α] (self : Gen.projections.more.Nicol) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.Nicol.forward (α := α) self, inverse := Gen.projections.more.Nicol.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.more.Poly.forward {α : Type} [Num α] (self : (Gen.projections.more.Poly α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  match self.meridian with
  | some meridian =>
    if (Num.abs phi) ≤ (1.0e-10 : α) then
      return (lam, -self.ml0)
    let sp := Num.sin phi
    let cp := Num.cos phi
    let ms := if (Num.abs cp) > (1.0e-10 : α) then (((Gen.projmath.msfn (α := α)) sp cp self.es) / sp) else (0.0 : α)
    let lam'2 := lam * sp
    return (ms * (Num.sin lam'2), ((Gen.projmath.Meridian.forward (α := α) meridian phi) - self.ml0) + (ms * ((1.0 : α) - (Num.cos lam'2))))
  | _ =>
    if (Num.abs phi) ≤ (1.0e-10 : α) then
      return (lam, self.ml0)
    else
      let cot := (1.0 : α) / (Num.tan phi)
      let e := lam * (Num.sin phi)
      return ((Num.sin e) * cot, (phi - self.phi0) + (cot * ((1.0 : α) - (Num.cos e))))

@[nospecialize] def Gen.projections.more.Poly.inverse {α : Type} [Num α] (self : (Gen.projections.more.Poly α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  match self.meridian with
  | some meridian =>
    let y'2 := y + self.ml0
    if (Num.abs y'2) ≤ (1.0e-10 : α) then
      return (x, (0.0 : α))
    let r := (y'2 * y'2) + (x * x)
    let mut phi := y'2
    let mut guard := (20 : Int)
    for _ in [0:Rs.loopFuel] do
      if ¬ (guard ≠ (0 : Int)) then break
      let sp := Num.sin phi
      let cp := Num.cos phi
      let s2ph := sp * cp
      if (Num.abs cp) < (1.0e-12 : α) then
        throw Gen.engine.TransformError.OutsideDomain
      let mut mlp := Num.sqrt ((1.0 : α) - ((self.es * sp) * sp))
      let c := (sp * mlp) / cp
      let ml := Gen.projmath.Meridian.forward (α := α) meridian phi
      let mlb := (ml * ml) + r
      mlp := self.one_es / ((mlp * mlp) * mlp)
      let d_phi := (((ml + ml) + (c * mlb)) - (((2.0 : α) * y'2) * ((c * ml) + (1.0 : α)))) / ((((((self.es * s2ph) * (mlb - (((2.0 : α) * y'2) * ml))) / c) + (((2.0 : α) * (y'2 - ml)) * ((c * mlp) - ((1.0 : α) / s2ph)))) - mlp) - mlp)
      phi := phi + d_phi
      if (Num.abs d_phi) ≤ (1.0e-12 : α) then
        break
      guard := guard - (1 : Int)
    if guard = (0 : Int) then
      throw Gen.engine.TransformError.OutsideDomain
    if (Num.abs phi) > (Rs.fracPi2 : α) then
      throw Gen.engine.TransformError.OutsideDomain
    let c := Num.sin phi
    let inverse_radius := (Num.tan phi) * (Num.sqrt ((1.0 : α) - ((self.es * c) * c)))
    let turn := Num.atan2 (x * inverse_radius) ((1.0 : α) - ((y'2 - (Gen.projmath.Meridian.forward (α := α) meridian phi)) * inverse_radius))
    return (turn / c, phi)
  | _ =>
    let y'4 := self.phi0 + y
    if (Num.abs y'4) ≤ (1.0e-10 : α) then
      return (x, (0.0 : α))
    let b := (x * x) + (y'4 * y'4)
    let mut phi := y'4
    let mut guard := (10 : Int)
    for _ in [0:Rs.loopFuel] do
      let tp := Num.tan phi
      let dphi := (((y'4 * ((phi * tp) + (1.0 : α))) - phi) - (((0.5 : α) * ((phi * phi) + b)) * tp)) / (((phi - y'4) / tp) - (1.0 : α))
      phi := phi - dphi
      if (Num.abs dphi) ≤ (1.0e-10 : α) then
        break
      guard := guard - (1 : Int)
      if guard = (0 : Int) then
        throw Gen.engine.TransformError.OutsideDomain
    if (Num.abs phi) > (Rs.fracPi2 : α) then
      throw Gen.engine.TransformError.OutsideDomain
    let turn := Num.atan2 (x * (Num.tan phi)) ((1.0 : α) - ((y'4 - phi) * (Num.tan phi)))
    return (turn / (Num.sin phi), phi)

@[nospecialize] def Gen.projections.more.Poly.toKernel {α : Type} [Num α] (self : (Gen.projections.more.Poly α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.Poly.forward (α := α) self, inverse := Gen.projections.more.Poly.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.more.Rpoly.forward {α : Type} [Num α] (self : (Gen.projections.more.Rpoly α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let fa := if self.mode = true then ((Num.tan (lam * self.fxb)) * self.fxa) else ((0.5 : α) * lam)
  if (Num.abs phi) < (1.0e-9 : α) then
    return (fa + fa, -self.phi0)
  let cot := (1.0 : α) / (Num.tan phi)
  let fa'1 := (2.0 : α) * (Num.atan (fa * (Num.sin phi)))
  return ((Num.sin fa'1) * cot, (phi - self.phi0) + (((1.0 : α) - (Num.cos fa'1)) * cot))

@[nospecialize] def Gen.projections.more.Rpoly.inverse {α : Type} [Num α] (self : (Gen.projections.more.Rpoly α)) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .error Gen.engine.TransformError.NoInverse

@[nospecialize] def Gen.projections.more.Rpoly.toKernel {α : Type} [Num α] (self : (Gen.projections.more.Rpoly α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.Rpoly.forward (α := α) self, inverse := Gen.projections.more.Rpoly.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.more.Urm5.forward {α : Type} [Num α] (self : (Gen.projections.more.Urm5 α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) (self.n * (Num.sin phi)))
  let phi'2 := t'1
  let t := phi'2 * phi'2
  return ((self.m * lam) * (Num.cos phi'2), (phi'2 * ((1.0 : α) + (t * self.q3))) * self.rmn)

@[nospecialize] def Gen.projections.more.Urm5.inverse {α : Type} [Num α] (self : (Gen.projections.more.Urm5 α)) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .error Gen.engine.TransformError.NoInverse

@[nospecialize] def Gen.projections.more.Urm5.toKernel {α : Type} [Num α] (self : (Gen.projections.more.Urm5 α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.Urm5.forward (α := α) self, inverse := Gen.projections.more.Urm5.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.more.Vandg23.forward {α : Type} [Num α] (self : Gen.projections.more.Vandg23) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let two_d_pi := (2.0 : α) / (Num.pi : α)
  let bt := Num.abs (two_d_pi * phi)
  let mut ct := (1.0 : α) - (bt * bt)
  ct := if ct < (0.0 : α) then (0.0 : α) else (Num.sqrt ct)
  if (Num.abs lam) < (1.0e-10 : α) then
    let y := ((Num.pi : α) * (if phi < (0.0 : α) then (-bt) else bt)) / ((1.0 : α) + ct)
    return ((0.0 : α), y)
  let at' := (0.5 : α) * (Num.abs (((Num.pi : α) / lam) - (lam / (Num.pi : α))))
  let (x, y) := if self.third = true then (let x1 := bt / ((1.0 : α) + ct); ((Num.pi : α) * ((Num.sqrt (((at' * at') + (1.0 : α)) - (x1 * x1))) - at'), (Num.pi : α) * x1)) else (let x1 := ((ct * (Num.sqrt ((1.0 : α) + (at' * at')))) - ((at' * ct) * ct)) / ((1.0 : α) + (((at' * at') * bt) * bt)); ((Num.pi : α) * x1, (Num.pi : α) * (Num.sqrt (((1.0 : α) - (x1 * (x1 + ((2.0 : α) * at')))) + (1.0e-10 : α)))))
  let mut x := x
  let mut y := y
  if lam < (0.0 : α) then
    x := -x
  if phi < (0.0 : α) then
    y := -y
  return (x, y)

@[nospecialize] def Gen.projections.more.Vandg23.inverse {α : Type} [Num α] (self : Gen.projections.more.Vandg23) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .error Gen.engine.TransformError.NoInverse

@[nospecialize] def Gen.projections.more.Vandg23.toKernel {α : Type} [Num α] (self : Gen.projections.more.Vandg23) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.Vandg23.forward (α := α) self, inverse := Gen.projections.more.Vandg23.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.more.Vandg4.forward {α : Type} [Num α] (self : Gen.projections.more.Vandg4) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let two_d_pi := (2.0 : α) / (Num.pi : α)
  if (Num.abs phi) < (1.0e-10 : α) then
    return (lam, (0.0 : α))
  if ((Num.abs lam) < (1.0e-10 : α)) ∨ ((Num.abs ((Num.abs phi) - (Rs.fracPi2 : α))) < (1.0e-10 : α)) then
    return ((0.0 : α), phi)
  let bt := Num.abs (two_d_pi * phi)
  let bt2 := bt * bt
  let ct := ((0.5 : α) * ((bt * ((8.0 : α) - (bt * ((2.0 : α) + bt2)))) - (5.0 : α))) / (bt2 * (bt - (1.0 : α)))
  let ct2 := ct * ct
  let mut dt := two_d_pi * lam
  dt := dt + ((1.0 : α) / dt)
  dt := Num.sqrt ((dt * dt) - (4.0 : α))
  if ((Num.abs lam) - (Rs.fracPi2 : α)) < (0.0 : α) then
    dt := -dt
  let dt2 := dt * dt
  let mut x1 := bt + ct
  x1 := x1 * x1
  let t := bt + ((3.0 : α) * ct)
  let ft := (x1 * ((bt2 + (ct2 * dt2)) - (1.0 : α))) + (((1.0 : α) - bt2) * ((bt2 * ((t * t) + ((4.0 : α) * ct2))) + (ct2 * ((((12.0 : α) * bt) * ct) + ((4.0 : α) * ct2)))))
  x1 := ((dt * ((x1 + ct2) - (1.0 : α))) + ((2.0 : α) * (Num.sqrt ft))) / (((4.0 : α) * x1) + dt2)
  let mut x := (Rs.fracPi2 : α) * x1
  let mut y := (Rs.fracPi2 : α) * (Num.sqrt (((1.0 : α) + (dt * (Num.abs x1))) - (x1 * x1)))
  if lam < (0.0 : α) then
    x := -x
  if phi < (0.0 : α) then
    y := -y
  return (x, y)

@[nospecialize] def Gen.projections.more.Vandg4.inverse {α : Type} [Num α] (self : Gen.projections.more.Vandg4) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .error Gen.engine.TransformError.NoInverse

@[nospecialize] def Gen.projections.more.Vandg4.toKernel {α : Type} [Num α] (self : Gen.projections.more.Vandg4) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.Vandg4.forward (α := α) self, inverse := Gen.projections.more.Vandg4.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.more.Vandg.forward {α : Type} [Num α] (self : Gen.projections.more.Vandg) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut p2 := Num.abs (phi / (Rs.fracPi2 : α))
  if (p2 - (Gen.projections.more.VANDG_TOL (α := α) : α)) > (1.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let mut sign := (1.0 : α)
  if (self.over = true) ∧ ((Num.abs lam) > (Num.pi : α)) then
    sign := (-1.0 : α)
  if p2 > (1.0 : α) then
    p2 := (1.0 : α)
  if (Num.abs phi) ≤ (Gen.projections.more.VANDG_TOL (α := α) : α) then
    return (lam, (0.0 : α))
  if ((Num.abs lam) ≤ (Gen.projections.more.VANDG_TOL (α := α) : α)) ∨ ((Num.abs (p2 - (1.0 : α))) < (Gen.projections.more.VANDG_TOL (α := α) : α)) then
    let mut y := (Num.pi : α) * (Num.tan ((0.5 : α) * (Num.asin p2)))
    if phi < (0.0 : α) then
      y := -y
    return ((0.0 : α), y)
  let al := ((0.5 : α) * sign) * (Num.abs (((Num.pi : α) / lam) - (lam / (Num.pi : α))))
  let al2 := al * al
  let mut g := Num.sqrt ((1.0 : α) - (p2 * p2))
  g := g / ((p2 + g) - (1.0 : α))
  let g2 := g * g
  p2 := g * (((2.0 : α) / p2) - (1.0 : α))
  p2 := p2 * p2
  let mut x := g - p2
  g := p2 + al2
  x := ((Num.pi : α) * (Num.abs ((al * x) + (Num.sqrt (((al2 * x) * x) - (g * (g2 - p2))))))) / g
  if lam < (0.0 : α) then
    x := -x
  let mut y := Num.abs (x / (Num.pi : α))
  y := (1.0 : α) - (y * (y + ((2.0 : α) * al)))
  if y < (-(Gen.projections.more.VANDG_TOL (α := α) : α)) then
    throw Gen.engine.TransformError.OutsideDomain
  y := if y < (0.0 : α) then (0.0 : α) else ((Num.sqrt y) * (if phi < (0.0 : α) then (-(Num.pi : α)) else (Num.pi : α)))
  return (x, y)

@[nospecialize] def Gen.projections.more.Vandg.inverse {α : Type} [Num α] (self : Gen.projections.more.Vandg) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let x2 := x * x
  let ay := Num.abs y
  if ay < (Gen.projections.more.VANDG_TOL (α := α) : α) then
    let t := (x2 * x2) + ((Gen.projections.more.VANDG_TPISQ (α := α) : α) * (x2 + (Gen.projections.more.VANDG_HPISQ (α := α) : α)))
    let lam := if (Num.abs x) ≤ (Gen.projections.more.VANDG_TOL (α := α) : α) then (0.0 : α) else (((0.5 : α) * ((x2 - (Gen.projections.more.VANDG_PISQ (α := α) : α)) + (Num.sqrt t))) / x)
    return (lam, (0.0 : α))
  let y2 := y * y
  let r := x2 + y2
  let r2 := r * r
  let c1 := ((-(Num.pi : α)) * ay) * (r + (Gen.projections.more.VANDG_PISQ (α := α) : α))
  let c3 := r2 + (((2.0 : α) * (Num.pi : α)) * ((ay * r) + ((Num.pi : α) * (y2 + ((Num.pi : α) * (ay + (Rs.fracPi2 : α)))))))
  let c2 := c1 + ((Gen.projections.more.VANDG_PISQ (α := α) : α) * (r - ((3.0 : α) * y2)))
  let c0 := (Num.pi : α) * ay
  let c2'1 := c2 / c3
  let al := (c1 / c3) - (((Gen.projections.more.VANDG_THIRD (α := α) : α) * c2'1) * c2'1)
  let m := (2.0 : α) * (Num.sqrt ((-(Gen.projections.more.VANDG_THIRD (α := α) : α)) * al))
  let mut d := ((((Gen.projections.more.VANDG_C2_27 (α := α) : α) * c2'1) * c2'1) * c2'1) + (((c0 * c0) - (((Gen.projections.more.VANDG_THIRD (α := α) : α) * c2'1) * c1)) / c3)
  let al_m := al * m
  if (Num.abs al_m) < (1.0e-16 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  d := ((3.0 : α) * d) / al_m
  let t := Num.abs d
  if (t - (Gen.projections.more.VANDG_TOL (α := α) : α)) > (1.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  d := if t > (1.0 : α) then (if d > (0.0 : α) then (0.0 : α) else (Num.pi : α)) else (Num.acos d)
  if r > (Gen.projections.more.VANDG_PISQ (α := α) : α) then
    d := ((2.0 : α) * (Num.pi : α)) - d
  let mut phi := (Num.pi : α) * ((m * (Num.cos ((d * (Gen.projections.more.VANDG_THIRD (α := α) : α)) + (Gen.projections.more.VANDG_PI4_3 (α := α) : α)))) - ((Gen.projections.more.VANDG_THIRD (α := α) : α) * c2'1))
  if y < (0.0 : α) then
    phi := -phi
  let t'2 := r2 + ((Gen.projections.more.VANDG_TPISQ (α := α) : α) * ((x2 - y2) + (Gen.projections.more.VANDG_HPISQ (α := α) : α)))
  let lam := if (Num.abs x) ≤ (Gen.projections.more.VANDG_TOL (α := α) : α) then (0.0 : α) else (((0.5 : α) * ((r - (Gen.projections.more.VANDG_PISQ (α := α) : α)) + (if t'2 ≤ (0.0 : α) then (0.0 : α) else (Num.sqrt t'2)))) / x)
  return (lam, phi)

@[nospecialize] def Gen.projections.more.Vandg.toKernel {α : Type} [Num α] (self : Gen.projections.more.Vandg) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.Vandg.forward (α := α) self, inverse := Gen.projections.more.Vandg.inverse (α := α) self }
  base

end ProjModel

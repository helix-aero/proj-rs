-- Written by formal/extract from src/projections/sphere2.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.sphere2.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.sphere2.Moll.forward {α : Type} [Num α] (self : (Gen.projections.sphere2.Moll α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let k := self.c_p * (Num.sin phi)
  let mut phi'1 := phi
  let mut guard := (30 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (guard ≠ (0 : Int)) then break
    let v := ((phi'1 + (Num.sin phi'1)) - k) / ((1.0 : α) + (Num.cos phi'1))
    phi'1 := phi'1 - v
    if (Num.abs v) < (1.0e-7 : α) then
      break
    guard := guard - (1 : Int)
  if guard = (0 : Int) then
    phi'1 := if phi'1 < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)
  else
    phi'1 := phi'1 * (0.5 : α)
  return ((self.c_x * lam) * (Num.cos phi'1), self.c_y * (Num.sin phi'1))

@[nospecialize] def Gen.projections.sphere2.mollweide_forward {α : Type} [Num α] (lam : α) (phi : α) : (α × α) :=
  (let p := (Rs.fracPi2 : α); let p2 := p + p; let sp := Num.sin p; let r := Num.sqrt ((((2.0 : α) * (Num.pi : α)) * sp) / (p2 + (Num.sin p2))); let kernel := ({ c_x := ((2.0 : α) * r) / (Num.pi : α), c_y := r / sp, c_p := p2 + (Num.sin p2) } : (Gen.projections.sphere2.Moll α)); (Gen.projections.sphere2.Moll.forward (α := α) kernel lam phi).toOption.getD ((Num.nan : α), (Num.nan : α)))

@[nospecialize] def Gen.projections.sphere2.asin_or {α : Type} [Num α] (value : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) value)

@[nospecialize] def Gen.projections.sphere2.Moll.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Moll α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← (Gen.projections.sphere2.asin_or (α := α)) (y / self.c_y)
  let mut phi := t'1
  let t'2 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.half_turn (α := α)) (x / (self.c_x * (Num.cos phi))))
  let lam := t'2
  phi := phi + phi
  let t'3 ← (Gen.projections.sphere2.asin_or (α := α)) ((phi + (Num.sin phi)) / self.c_p)
  return (lam, t'3)

@[nospecialize] def Gen.projections.sphere2.mollweide_inverse {α : Type} [Num α] (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let p := (Rs.fracPi2 : α); let p2 := p + p; let sp := Num.sin p; let r := Num.sqrt ((((2.0 : α) * (Num.pi : α)) * sp) / (p2 + (Num.sin p2))); let kernel := ({ c_x := ((2.0 : α) * r) / (Num.pi : α), c_y := r / sp, c_p := p2 + (Num.sin p2) } : (Gen.projections.sphere2.Moll α)); Gen.projections.sphere2.Moll.inverse (α := α) kernel x y)

@[nospecialize] def Gen.projections.sphere2.Bacon.forward {α : Type} [Num α] (self : Gen.projections.sphere2.Bacon) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let HLFPI2 : α := (2.46740110027233965467 : α)
  let EPS : α := (1.0e-10 : α)
  let y := if self.bacn = true then ((Rs.fracPi2 : α) * (Num.sin phi)) else phi
  let ax := Num.abs lam
  let mut x := if ax ≥ EPS then (if (self.ortl = true) ∧ (ax ≥ (Rs.fracPi2 : α)) then (((Num.sqrt ((HLFPI2 - (phi * phi)) + EPS)) + ax) - (Rs.fracPi2 : α)) else (let f := (0.5 : α) * ((HLFPI2 / ax) + ax); (ax - f) + (Num.sqrt ((f * f) - (y * y))))) else (0.0 : α)
  if lam < (0.0 : α) then
    x := -x
  return (x, y)

@[nospecialize] def Gen.projections.sphere2.Bacon.inverse {α : Type} [Num α] (self : Gen.projections.sphere2.Bacon) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .error Gen.engine.TransformError.NoInverse

@[nospecialize] def Gen.projections.sphere2.Bacon.toKernel {α : Type} [Num α] (self : Gen.projections.sphere2.Bacon) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Bacon.forward (α := α) self, inverse := Gen.projections.sphere2.Bacon.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.Gins8.forward {α : Type} [Num α] (self : Gen.projections.sphere2.Gins8) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let CL : α := (0.000952426 : α)
  let CP : α := (0.162388 : α)
  let C12 : α := (0.08333333333333333 : α)
  let t := phi * phi
  let mut x := lam * ((1.0 : α) - (CP * t))
  let lam2 := lam * lam
  x := x * ((0.87 : α) - ((CL * lam2) * lam2))
  return (x, phi * ((1.0 : α) + (t * C12)))

@[nospecialize] def Gen.projections.sphere2.Gins8.inverse {α : Type} [Num α] (self : Gen.projections.sphere2.Gins8) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .error Gen.engine.TransformError.NoInverse

@[nospecialize] def Gen.projections.sphere2.Gins8.toKernel {α : Type} [Num α] (self : Gen.projections.sphere2.Gins8) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Gins8.forward (α := α) self, inverse := Gen.projections.sphere2.Gins8.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.GnSinu.forward {α : Type} [Num α] (self : (Gen.projections.sphere2.GnSinu α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  match self.kind with
  | Gen.projections.sphere2.GnKind.Sphere m n c_x c_y =>
    let mut phi'2 := phi
    if Num.eq m (0.0 : α) then
      if ¬ Num.eq n (1.0 : α) then
        let t'3 ← (Gen.projections.sphere2.asin_or (α := α)) (n * (Num.sin phi'2))
        phi'2 := t'3
    else
      let k := n * (Num.sin phi'2)
      let mut guard := (8 : Int)
      for _ in [0:Rs.loopFuel] do
        if ¬ (guard ≠ (0 : Int)) then break
        let v := (((m * phi'2) + (Num.sin phi'2)) - k) / (m + (Num.cos phi'2))
        phi'2 := phi'2 - v
        if (Num.abs v) < (1.0e-7 : α) then
          break
        guard := guard - (1 : Int)
      if guard = (0 : Int) then
        throw Gen.engine.TransformError.OutsideDomain
    return ((c_x * lam) * (m + (Num.cos phi'2)), c_y * phi'2)
  | Gen.projections.sphere2.GnKind.Ellipsoid es meridian =>
    let s := Num.sin phi
    return ((lam * (Num.cos phi)) / (Num.sqrt ((1.0 : α) - ((es * s) * s))), Gen.projmath.Meridian.forward (α := α) meridian phi)

@[nospecialize] def Gen.projections.sphere2.GnSinu.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.GnSinu α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  match self.kind with
  | Gen.projections.sphere2.GnKind.Sphere m n c_x c_y =>
    let y'2 := y / c_y
    let mut t'3 : α := default
    if ¬ Num.eq m (0.0 : α) then
      let t'4 ← (Gen.projections.sphere2.asin_or (α := α)) (((m * y'2) + (Num.sin y'2)) / n)
      t'3 := t'4
    else
      if ¬ Num.eq n (1.0 : α) then
        let t'5 ← (Gen.projections.sphere2.asin_or (α := α)) ((Num.sin y'2) / n)
        t'3 := t'5
      else
        t'3 := y'2
    let phi := t'3
    return (x / (c_x * (m + (Num.cos y'2))), phi)
  | Gen.projections.sphere2.GnKind.Ellipsoid es meridian =>
    let phi := Gen.projmath.Meridian.inverse (α := α) meridian y
    let magnitude := Num.abs phi
    let mut t'7 : α := default
    if magnitude < (Rs.fracPi2 : α) then
      let s := Num.sin phi
      t'7 := (x * (Num.sqrt ((1.0 : α) - ((es * s) * s)))) / (Num.cos phi)
    else
      if (magnitude - (1.0e-10 : α)) < (Rs.fracPi2 : α) then
        t'7 := (0.0 : α)
      else
        throw Gen.engine.TransformError.OutsideDomain
    let lam := t'7
    return (lam, phi)

@[nospecialize] def Gen.projections.sphere2.GnSinu.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.GnSinu α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.GnSinu.forward (α := α) self, inverse := Gen.projections.sphere2.GnSinu.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.Goode.forward {α : Type} [Num α] (self : (Gen.projections.sphere2.Goode α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  if (Num.abs phi) ≤ (Gen.projections.sphere2.GOODE_LIM (α := α) : α) then
    Gen.projections.sphere2.GnSinu.forward (α := α) self.sinu lam phi
  else
    let t'1 ← Gen.projections.sphere2.Moll.forward (α := α) self.moll lam phi
    let (x, y) := t'1
    let mut y := y
    y := y - (if phi ≥ (0.0 : α) then (Gen.projections.sphere2.GOODE_Y (α := α) : α) else (-(Gen.projections.sphere2.GOODE_Y (α := α) : α)))
    return (x, y)

@[nospecialize] def Gen.projections.sphere2.Goode.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Goode α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  if (Num.abs y) ≤ (Gen.projections.sphere2.GOODE_LIM (α := α) : α) then (Gen.projections.sphere2.GnSinu.inverse (α := α) self.sinu x y) else (let y'1 := y + (if y ≥ (0.0 : α) then (Gen.projections.sphere2.GOODE_Y (α := α) : α) else (-(Gen.projections.sphere2.GOODE_Y (α := α) : α))); Gen.projections.sphere2.Moll.inverse (α := α) self.moll x y'1)

@[nospecialize] def Gen.projections.sphere2.Goode.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Goode α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Goode.forward (α := α) self, inverse := Gen.projections.sphere2.Goode.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.Hammer.forward {α : Type} [Num α] (self : (Gen.projections.sphere2.Hammer α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lam := lam
  let cosphi := Num.cos phi
  lam := lam * self.w
  let denom := (1.0 : α) + (cosphi * (Num.cos lam))
  if Num.eq denom (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let d := Num.sqrt ((2.0 : α) / denom)
  return (((self.m * d) * cosphi) * (Num.sin lam), (self.rm * d) * (Num.sin phi))

@[nospecialize] def Gen.projections.sphere2.Hammer.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Hammer α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let x'1 := x / self.m
  let y'2 := y / self.rm
  let z := Num.sqrt (((1.0 : α) - (((0.25 : α) * x'1) * x'1)) - (((0.25 : α) * y'2) * y'2))
  if (Num.isNan z) = true then
    throw Gen.engine.TransformError.OutsideDomain
  let t'3 ← (Gen.projections.sphere2.asin_or (α := α)) (z * y'2)
  let phi := t'3
  let (sine, cosine) := (x'1 * z, (((2.0 : α) * z) * z) - (1.0 : α))
  if (Num.hypot sine cosine) < (1.0e-10 : α) then
    return ((0.0 : α), phi)
  let t'4 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.half_turn (α := α)) ((Num.atan2 sine cosine) / self.w))
  let lam := t'4
  return (lam, phi)

@[nospecialize] def Gen.projections.sphere2.Hammer.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Hammer α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Hammer.forward (α := α) self, inverse := Gen.projections.sphere2.Hammer.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.Hatano.forward {α : Type} [Num α] (self : Gen.projections.sphere2.Hatano) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let CN : α := (2.67595 : α)
  let CSZ : α := (2.43763 : α)
  let FYCN : α := (1.75859 : α)
  let FYCS : α := (1.93052 : α)
  let FXC : α := (0.85 : α)
  let c := (Num.sin phi) * (if phi < (0.0 : α) then CSZ else CN)
  let mut phi'1 := phi
  let mut guard := (20 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (guard ≠ (0 : Int)) then break
    let th1 := ((phi'1 + (Num.sin phi'1)) - c) / ((1.0 : α) + (Num.cos phi'1))
    phi'1 := phi'1 - th1
    if (Num.abs th1) < (1.0e-7 : α) then
      break
    guard := guard - (1 : Int)
  if guard = (0 : Int) then
    throw Gen.engine.TransformError.OutsideDomain
  phi'1 := phi'1 * (0.5 : α)
  return ((FXC * lam) * (Num.cos phi'1), (Num.sin phi'1) * (if phi'1 < (0.0 : α) then FYCS else FYCN))

@[nospecialize] def Gen.projections.sphere2.Hatano.inverse {α : Type} [Num α] (self : Gen.projections.sphere2.Hatano) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let RCN : α := (0.37369906014686373063 : α)
  let RCS : α := (0.41023453108141924738 : α)
  let RYCN : α := (0.56863737426006061674 : α)
  let RYCS : α := (0.51799515156538134803 : α)
  let RXC : α := (1.17647058823529411764 : α)
  let ONETOL : α := (1.000001 : α)
  let mut th := y * (if y < (0.0 : α) then RYCS else RYCN)
  if (Num.abs th) > (1.0 : α) then
    if (Num.abs th) > ONETOL then
      throw Gen.engine.TransformError.OutsideDomain
    th := if th > (0.0 : α) then (Rs.fracPi2 : α) else (-(Rs.fracPi2 : α))
  else
    th := Num.asin th
  let lam := (RXC * x) / (Num.cos th)
  th := th + th
  let mut phi := (th + (Num.sin th)) * (if y < (0.0 : α) then RCS else RCN)
  if (Num.abs phi) > (1.0 : α) then
    if (Num.abs phi) > ONETOL then
      throw Gen.engine.TransformError.OutsideDomain
    phi := if phi > (0.0 : α) then (Rs.fracPi2 : α) else (-(Rs.fracPi2 : α))
  else
    phi := Num.asin phi
  return (lam, phi)

@[nospecialize] def Gen.projections.sphere2.Hatano.toKernel {α : Type} [Num α] (self : Gen.projections.sphere2.Hatano) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Hatano.forward (α := α) self, inverse := Gen.projections.sphere2.Hatano.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.Loxim.forward {α : Type} [Num α] (self : (Gen.projections.sphere2.Loxim α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let y := phi - self.phi1; let x := if (Num.abs y) < (Gen.projections.sphere2.LOXIM_EPS (α := α) : α) then (lam * self.cosphi1) else (let t := (Rs.fracPi4 : α) + ((0.5 : α) * phi); if ((Num.abs t) < (Gen.projections.sphere2.LOXIM_EPS (α := α) : α)) ∨ ((Num.abs ((Num.abs t) - (Rs.fracPi2 : α))) < (Gen.projections.sphere2.LOXIM_EPS (α := α) : α)) then (0.0 : α) else ((lam * y) / (Num.ln ((Num.tan t) / self.tanphi1)))); .ok (x, y))

@[nospecialize] def Gen.projections.sphere2.Loxim.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Loxim α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let phi := y + self.phi1; let lam := if (Num.abs y) < (Gen.projections.sphere2.LOXIM_EPS (α := α) : α) then (x / self.cosphi1) else (let t := (Rs.fracPi4 : α) + ((0.5 : α) * phi); if ((Num.abs t) < (Gen.projections.sphere2.LOXIM_EPS (α := α) : α)) ∨ ((Num.abs ((Num.abs t) - (Rs.fracPi2 : α))) < (Gen.projections.sphere2.LOXIM_EPS (α := α) : α)) then (0.0 : α) else ((x * (Num.ln ((Num.tan t) / self.tanphi1))) / y)); .ok (lam, phi))

@[nospecialize] def Gen.projections.sphere2.Loxim.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Loxim α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Loxim.forward (α := α) self, inverse := Gen.projections.sphere2.Loxim.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.MbtFps.forward {α : Type} [Num α] (self : Gen.projections.sphere2.MbtFps) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let C1 : α := (0.45503 : α)
  let C2 : α := (1.36509 : α)
  let C3 : α := (1.41546 : α)
  let C_X : α := (0.22248 : α)
  let C_Y : α := (1.44492 : α)
  let C1_2 : α := (0.33333333333333333333333333 : α)
  let k := C3 * (Num.sin phi)
  let mut phi'1 := phi
  let mut guard := (10 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (guard ≠ (0 : Int)) then break
    let t := phi'1 / C2
    let v := (((C1 * (Num.sin t)) + (Num.sin phi'1)) - k) / ((C1_2 * (Num.cos t)) + (Num.cos phi'1))
    phi'1 := phi'1 - v
    if (Num.abs v) < (1.0e-7 : α) then
      break
    guard := guard - (1 : Int)
  if guard = (0 : Int) then
    throw Gen.engine.TransformError.OutsideDomain
  let t := phi'1 / C2
  return ((C_X * lam) * ((1.0 : α) + (((3.0 : α) * (Num.cos phi'1)) / (Num.cos t))), C_Y * (Num.sin t))

@[nospecialize] def Gen.projections.sphere2.MbtFps.inverse {α : Type} [Num α] (self : Gen.projections.sphere2.MbtFps) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let C1 : α := (0.45503 : α)
  let C2 : α := (1.36509 : α)
  let C3 : α := (1.41546 : α)
  let C_X : α := (0.22248 : α)
  let C_Y : α := (1.44492 : α)
  let t'1 ← (Gen.projections.sphere2.asin_or (α := α)) (y / C_Y)
  let t := t'1
  let mut phi := C2 * t
  let lam := x / (C_X * ((1.0 : α) + (((3.0 : α) * (Num.cos phi)) / (Num.cos t))))
  let t'2 ← (Gen.projections.sphere2.asin_or (α := α)) (((C1 * (Num.sin t)) + (Num.sin phi)) / C3)
  phi := t'2
  return (lam, phi)

@[nospecialize] def Gen.projections.sphere2.MbtFps.toKernel {α : Type} [Num α] (self : Gen.projections.sphere2.MbtFps) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.MbtFps.forward (α := α) self, inverse := Gen.projections.sphere2.MbtFps.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.Mbtfpp.forward {α : Type} [Num α] (self : Gen.projections.sphere2.Mbtfpp) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let CSY : α := (0.95257934441568037152 : α); let FXC : α := (0.92582009977255146156 : α); let FYC : α := (3.40168025708304504493 : α); let phi'1 := Num.asin (CSY * (Num.sin phi)); .ok ((FXC * lam) * (((2.0 : α) * (Num.cos (((2.0 : α) / (3.0 : α)) * phi'1))) - (1.0 : α)), FYC * (Num.sin (phi'1 / (3.0 : α)))))

@[nospecialize] def Gen.projections.sphere2.clamp_asin {α : Type} [Num α] (value : α) (tol : α) : (Except Gen.engine.TransformError α) :=
  (let magnitude := Num.abs value; if magnitude ≥ (1.0 : α) then (if magnitude > tol then (.error Gen.engine.TransformError.OutsideDomain) else (.ok (if value < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)))) else (.ok (Num.asin value)))

@[nospecialize] def Gen.projections.sphere2.Mbtfpp.inverse {α : Type} [Num α] (self : Gen.projections.sphere2.Mbtfpp) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let CSY : α := (0.95257934441568037152 : α)
  let FXC : α := (0.92582009977255146156 : α)
  let FYC : α := (3.40168025708304504493 : α)
  let ONEEPS : α := (1.0000001 : α)
  let mut phi := y / FYC
  let t'1 ← (Gen.projections.sphere2.clamp_asin (α := α)) phi ONEEPS
  phi := t'1
  phi := phi * (3.0 : α)
  let lam := x / (FXC * (((2.0 : α) * (Num.cos (((2.0 : α) / (3.0 : α)) * phi))) - (1.0 : α)))
  phi := (Num.sin phi) / CSY
  let t'2 ← (Gen.projections.sphere2.clamp_asin (α := α)) phi ONEEPS
  return (lam, t'2)

@[nospecialize] def Gen.projections.sphere2.Mbtfpp.toKernel {α : Type} [Num α] (self : Gen.projections.sphere2.Mbtfpp) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Mbtfpp.forward (α := α) self, inverse := Gen.projections.sphere2.Mbtfpp.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.Mbtfpq.forward {α : Type} [Num α] (self : Gen.projections.sphere2.Mbtfpq) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let C : α := (1.70710678118654752440 : α)
  let FYC : α := (1.87475828462269495505 : α)
  let FXC : α := (0.31245971410378249250 : α)
  let c := C * (Num.sin phi)
  let mut phi'1 := phi
  let mut guard := (20 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (guard ≠ (0 : Int)) then break
    let th1 := (((Num.sin ((0.5 : α) * phi'1)) + (Num.sin phi'1)) - c) / (((0.5 : α) * (Num.cos ((0.5 : α) * phi'1))) + (Num.cos phi'1))
    phi'1 := phi'1 - th1
    if (Num.abs th1) < (1.0e-7 : α) then
      break
    guard := guard - (1 : Int)
  return ((FXC * lam) * ((1.0 : α) + (((2.0 : α) * (Num.cos phi'1)) / (Num.cos ((0.5 : α) * phi'1)))), FYC * (Num.sin ((0.5 : α) * phi'1)))

@[nospecialize] def Gen.projections.sphere2.Mbtfpq.inverse {α : Type} [Num α] (self : Gen.projections.sphere2.Mbtfpq) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let RC : α := (0.58578643762690495119 : α)
  let RYC : α := (0.53340209679417701685 : α)
  let RXC : α := (3.20041258076506210122 : α)
  let ONETOL : α := (1.000001 : α)
  let mut phi := RYC * y
  let mut t'1 : α := default
  if (Num.abs phi) > (1.0 : α) then
    if (Num.abs phi) > ONETOL then
      throw Gen.engine.TransformError.OutsideDomain
    else
      if phi < (0.0 : α) then
        phi := -(Num.pi : α)
        t'1 := (-1.0 : α)
      else
        phi := (Num.pi : α)
        t'1 := (1.0 : α)
  else
    let t := phi
    phi := (2.0 : α) * (Num.asin phi)
    t'1 := t
  let t := t'1
  let lam := (RXC * x) / ((1.0 : α) + (((2.0 : α) * (Num.cos phi)) / (Num.cos ((0.5 : α) * phi))))
  phi := RC * (t + (Num.sin phi))
  if (Num.abs phi) > (1.0 : α) then
    if (Num.abs phi) > ONETOL then
      throw Gen.engine.TransformError.OutsideDomain
    phi := if phi < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)
  else
    phi := Num.asin phi
  return (lam, phi)

@[nospecialize] def Gen.projections.sphere2.Mbtfpq.toKernel {α : Type} [Num α] (self : Gen.projections.sphere2.Mbtfpq) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Mbtfpq.forward (α := α) self, inverse := Gen.projections.sphere2.Mbtfpq.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.Moll.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Moll α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Moll.forward (α := α) self, inverse := Gen.projections.sphere2.Moll.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.NellH.forward {α : Type} [Num α] (self : Gen.projections.sphere2.NellH) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok (((0.5 : α) * lam) * ((1.0 : α) + (Num.cos phi)), (2.0 : α) * (phi - (Num.tan ((0.5 : α) * phi))))

@[nospecialize] def Gen.projections.sphere2.NellH.inverse {α : Type} [Num α] (self : Gen.projections.sphere2.NellH) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let p := (0.5 : α) * y
  let mut phi := (0.0 : α)
  let mut guard := (9 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (guard ≠ (0 : Int)) then break
    let c := Num.cos ((0.5 : α) * phi)
    let v := ((phi - (Num.tan (phi / (2.0 : α)))) - p) / ((1.0 : α) - ((0.5 : α) / (c * c)))
    phi := phi - v
    if (Num.abs v) < (1.0e-7 : α) then
      break
    guard := guard - (1 : Int)
  let mut t'1 : α := default
  if guard = (0 : Int) then
    phi := if p < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)
    t'1 := (2.0 : α) * x
  else
    t'1 := ((2.0 : α) * x) / ((1.0 : α) + (Num.cos phi))
  let lam := t'1
  return (lam, phi)

@[nospecialize] def Gen.projections.sphere2.NellH.toKernel {α : Type} [Num α] (self : Gen.projections.sphere2.NellH) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.NellH.forward (α := α) self, inverse := Gen.projections.sphere2.NellH.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.Putp3.forward {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp3 α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok (((Gen.projections.sphere2.PUTP3_C (α := α) : α) * lam) * ((1.0 : α) - ((self.a * phi) * phi)), (Gen.projections.sphere2.PUTP3_C (α := α) : α) * phi)

@[nospecialize] def Gen.projections.sphere2.Putp3.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp3 α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let phi := y / (Gen.projections.sphere2.PUTP3_C (α := α) : α); .ok (x / ((Gen.projections.sphere2.PUTP3_C (α := α) : α) * ((1.0 : α) - ((self.a * phi) * phi))), phi))

@[nospecialize] def Gen.projections.sphere2.Putp3.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp3 α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Putp3.forward (α := α) self, inverse := Gen.projections.sphere2.Putp3.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.Putp4.forward {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp4 α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← (Gen.projections.sphere2.asin_or (α := α)) ((Gen.projections.sphere2.PUTP4_SINE (α := α) : α) * (Num.sin phi))
  let mut phi'2 := t'1
  let mut x := (self.c_x * lam) * (Num.cos phi'2)
  phi'2 := phi'2 / (3.0 : α)
  x := x / (Num.cos phi'2)
  return (x, self.c_y * (Num.sin phi'2))

@[nospecialize] def Gen.projections.sphere2.Putp4.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp4 α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← (Gen.projections.sphere2.asin_or (α := α)) (y / self.c_y)
  let mut phi := t'1
  let mut lam := (x * (Num.cos phi)) / self.c_x
  phi := phi * (3.0 : α)
  lam := lam / (Num.cos phi)
  let t'2 ← (Gen.projections.sphere2.asin_or (α := α)) ((Num.sin phi) / (Gen.projections.sphere2.PUTP4_SINE (α := α) : α))
  return (lam, t'2)

@[nospecialize] def Gen.projections.sphere2.Putp4.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp4 α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Putp4.forward (α := α) self, inverse := Gen.projections.sphere2.Putp4.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.Putp5.forward {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp5 α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok (((Gen.projections.sphere2.PUTP5_C (α := α) : α) * lam) * (self.a - (self.b * (Num.sqrt ((1.0 : α) + (((Gen.projections.sphere2.PUTP5_D (α := α) : α) * phi) * phi))))), (Gen.projections.sphere2.PUTP5_C (α := α) : α) * phi)

@[nospecialize] def Gen.projections.sphere2.Putp5.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp5 α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let phi := y / (Gen.projections.sphere2.PUTP5_C (α := α) : α); .ok (x / ((Gen.projections.sphere2.PUTP5_C (α := α) : α) * (self.a - (self.b * (Num.sqrt ((1.0 : α) + (((Gen.projections.sphere2.PUTP5_D (α := α) : α) * phi) * phi)))))), phi))

@[nospecialize] def Gen.projections.sphere2.Putp5.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp5 α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Putp5.forward (α := α) self, inverse := Gen.projections.sphere2.Putp5.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.Putp6.forward {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp6 α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let p := self.b * (Num.sin phi)
  let mut phi'1 := phi * (1.10265779 : α)
  let mut guard := (10 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (guard ≠ (0 : Int)) then break
    let r := Num.sqrt ((1.0 : α) + (phi'1 * phi'1))
    let v := ((((self.a - r) * phi'1) - (Num.ln (phi'1 + r))) - p) / (self.a - ((2.0 : α) * r))
    phi'1 := phi'1 - v
    if (Num.abs v) < (1.0e-10 : α) then
      break
    guard := guard - (1 : Int)
  let mut t'2 : α := default
  if guard = (0 : Int) then
    phi'1 := if p < (0.0 : α) then (-(Gen.projections.sphere2.PUTP6_POLE (α := α) : α)) else (Gen.projections.sphere2.PUTP6_POLE (α := α) : α)
    t'2 := (2.0 : α)
  else
    t'2 := Num.sqrt ((1.0 : α) + (phi'1 * phi'1))
  let root := t'2
  return ((self.c_x * lam) * (self.d - root), self.c_y * phi'1)

@[nospecialize] def Gen.projections.sphere2.Putp6.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp6 α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let phi := y / self.c_y
  let r := Num.sqrt ((1.0 : α) + (phi * phi))
  let lam := x / (self.c_x * (self.d - r))
  let t'1 ← (Gen.projections.sphere2.asin_or (α := α)) ((((self.a - r) * phi) - (Num.ln (phi + r))) / self.b)
  return (lam, t'1)

@[nospecialize] def Gen.projections.sphere2.Putp6.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp6 α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Putp6.forward (α := α) self, inverse := Gen.projections.sphere2.Putp6.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.Times.forward {α : Type} [Num α] (self : Gen.projections.sphere2.Times) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let t := Num.tan (phi / (2.0 : α)); let s2 := Num.powi (Num.sin ((Rs.fracPi4 : α) * t)) (2 : Int); .ok (lam * ((0.74482 : α) - ((0.34588 : α) * s2)), (1.70711 : α) * t))

@[nospecialize] def Gen.projections.sphere2.Times.inverse {α : Type} [Num α] (self : Gen.projections.sphere2.Times) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let t := y / (1.70711 : α); let s2 := Num.powi (Num.sin ((Rs.fracPi4 : α) * t)) (2 : Int); .ok (x / ((0.74482 : α) - ((0.34588 : α) * s2)), (2.0 : α) * (Num.atan t)))

@[nospecialize] def Gen.projections.sphere2.Times.toKernel {α : Type} [Num α] (self : Gen.projections.sphere2.Times) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Times.forward (α := α) self, inverse := Gen.projections.sphere2.Times.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.Tobmerc.forward {α : Type} [Num α] (self : (Gen.projections.sphere2.Tobmerc α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  if (Num.abs phi) ≥ (Rs.fracPi2 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let cosphi := Num.cos phi
  return (((self.k0 * lam) * cosphi) * cosphi, self.k0 * (Num.asinh (Num.tan phi)))

@[nospecialize] def Gen.projections.sphere2.Tobmerc.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Tobmerc α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let phi := Num.atan (Num.sinh (y / self.k0)); let cosphi := Num.cos phi; .ok ((x / self.k0) / (cosphi * cosphi), phi))

@[nospecialize] def Gen.projections.sphere2.Tobmerc.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Tobmerc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Tobmerc.forward (α := α) self, inverse := Gen.projections.sphere2.Tobmerc.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.Urmfps.forward {α : Type} [Num α] (self : (Gen.projections.sphere2.Urmfps α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← (Gen.projections.sphere2.asin_or (α := α)) (self.n * (Num.sin phi))
  let phi'2 := t'1
  return (((Gen.projections.sphere2.URMFPS_CX (α := α) : α) * lam) * (Num.cos phi'2), self.c_y * phi'2)

@[nospecialize] def Gen.projections.sphere2.Urmfps.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Urmfps α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let y'1 := y / self.c_y
  let t'2 ← (Gen.projections.sphere2.asin_or (α := α)) ((Num.sin y'1) / self.n)
  return (x / ((Gen.projections.sphere2.URMFPS_CX (α := α) : α) * (Num.cos y'1)), t'2)

@[nospecialize] def Gen.projections.sphere2.Urmfps.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Urmfps α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Urmfps.forward (α := α) self, inverse := Gen.projections.sphere2.Urmfps.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.sphere2.Wink2.forward {α : Type} [Num α] (self : (Gen.projections.sphere2.Wink2 α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok ((Gen.projections.sphere2.wink2_xy (α := α)) self.cosphi1 lam phi)

@[nospecialize] def Gen.projections.sphere2.Sts.forward {α : Type} [Num α] (self : (Gen.projections.sphere2.Sts α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut phi := phi
  let mut x := (self.c_x * lam) * (Num.cos phi)
  let mut y := self.c_y
  phi := phi * self.c_p
  let c := Num.cos phi
  if self.tan_mode = true then
    x := x * (c * c)
    y := y * (Num.tan phi)
  else
    x := x / c
    y := y * (Num.sin phi)
  return (x, y)

@[nospecialize] def Gen.projections.sphere2.Sts.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Sts α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut y := y
  y := y / self.c_y
  let mut t'1 : α := default
  if self.tan_mode = true then
    t'1 := Num.atan y
  else
    let t'2 ← (Gen.projections.sphere2.asin_or (α := α)) y
    t'1 := t'2
  let mut phi := t'1
  let c := Num.cos phi
  phi := phi / self.c_p
  let mut lam := x / (self.c_x * (Num.cos phi))
  if self.tan_mode = true then
    lam := lam / (c * c)
  else
    lam := lam * c
  return (lam, phi)

@[nospecialize] def Gen.projections.sphere2.Sts.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Sts α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Sts.forward (α := α) self, inverse := Gen.projections.sphere2.Sts.inverse (α := α) self }
  base

end ProjModel

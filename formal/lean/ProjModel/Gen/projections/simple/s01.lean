-- Written by formal/extract from src/projections/simple.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.simple.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.simple.Cc.forward {α : Type} [Num α] (self : Gen.projections.simple.Cc) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  if (Num.abs ((Num.abs phi) - (Rs.fracPi2 : α))) ≤ (Gen.projections.simple.EPS10 (α := α) : α) then
    throw Gen.engine.TransformError.OutsideDomain
  return (lam, Num.tan phi)

@[nospecialize] def Gen.projections.simple.Cc.inverse {α : Type} [Num α] (self : Gen.projections.simple.Cc) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok (x, Num.atan y)

@[nospecialize] def Gen.projections.simple.Cc.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Cc) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Cc.forward (α := α) self, inverse := Gen.projections.simple.Cc.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.Collg.forward {α : Type} [Num α] (self : Gen.projections.simple.Collg) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let FXC : α := (1.12837916709551257390 : α)
  let FYC : α := (1.77245385090551602729 : α)
  let mut width := (1.0 : α) - (Num.sin phi)
  width := if width ≤ (0.0 : α) then (0.0 : α) else (Num.sqrt width)
  return ((FXC * lam) * width, FYC * ((1.0 : α) - width))

@[nospecialize] def Gen.projections.simple.Collg.inverse {α : Type} [Num α] (self : Gen.projections.simple.Collg) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let FXC : α := (1.12837916709551257390 : α)
  let FYC : α := (1.77245385090551602729 : α)
  let mut sine := (y / FYC) - (1.0 : α)
  sine := (1.0 : α) - (sine * sine)
  let mut t'1 : α := default
  if (Num.abs sine) < (1.0 : α) then
    t'1 := Num.asin sine
  else
    if (Num.abs sine) > (Gen.projections.simple.ONEEPS (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    else
      if sine < (0.0 : α) then
        t'1 := -(Rs.fracPi2 : α)
      else
        t'1 := (Rs.fracPi2 : α)
  let phi := t'1
  let remain := (1.0 : α) - (Num.sin phi)
  let lam := if remain ≤ (0.0 : α) then (0.0 : α) else (x / (FXC * (Num.sqrt remain)))
  return (lam, phi)

@[nospecialize] def Gen.projections.simple.Collg.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Collg) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Collg.forward (α := α) self, inverse := Gen.projections.simple.Collg.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.Comill.forward {α : Type} [Num α] (self : Gen.projections.simple.Comill) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let K1 : α := (0.9902 : α); let K2 : α := (0.1604 : α); let K3 : α := (-0.03054 : α); let lat_sq := phi * phi; .ok (lam, phi * (K1 + (lat_sq * (K2 + (K3 * lat_sq))))))

@[nospecialize] def Gen.projections.simple.Comill.inverse {α : Type} [Num α] (self : Gen.projections.simple.Comill) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let K1 : α := (0.9902 : α)
  let K2 : α := (0.1604 : α)
  let K3 : α := (-0.03054 : α)
  let C1 : α := K1
  let C2 : α := (3.0 : α) * K2
  let C3 : α := (5.0 : α) * K3
  let MAX_Y : α := (0.6000207669862655 : α) * (Num.pi : α)
  let y'1 := Rs.clampF y (-MAX_Y) MAX_Y
  let mut yc := y'1
  let mut converged := false
  for _ in Rs.rangeI (0 : Int) (100 : Int) do
    let y2 := yc * yc
    let f := (yc * (K1 + (y2 * (K2 + (K3 * y2))))) - y'1
    let slope := C1 + (y2 * (C2 + (C3 * y2)))
    let step := f / slope
    yc := yc - step
    if (Num.abs step) < (1.0e-11 : α) then
      converged := true
      break
  if ¬ (converged = true) then
    throw Gen.engine.TransformError.OutsideDomain
  return (x, yc)

@[nospecialize] def Gen.projections.simple.Comill.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Comill) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Comill.forward (α := α) self, inverse := Gen.projections.simple.Comill.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.Crast.forward {α : Type} [Num α] (self : Gen.projections.simple.Crast) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let XM : α := (0.97720502380583984317 : α); let YM : α := (3.06998012383946546542 : α); let THIRD : α := (0.333333333333333333 : α); let reduced := phi * THIRD; .ok ((XM * lam) * (((2.0 : α) * (Num.cos (reduced + reduced))) - (1.0 : α)), YM * (Num.sin reduced)))

@[nospecialize] def Gen.projections.simple.Crast.inverse {α : Type} [Num α] (self : Gen.projections.simple.Crast) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let RXM : α := (1.02332670794648848847 : α); let RYM : α := (0.32573500793527994772 : α); let THIRD : α := (0.333333333333333333 : α); let phi := (3.0 : α) * (Num.asin (y * RYM)); .ok ((x * RXM) / (((2.0 : α) * (Num.cos ((phi + phi) * THIRD))) - (1.0 : α)), phi))

@[nospecialize] def Gen.projections.simple.Crast.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Crast) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Crast.forward (α := α) self, inverse := Gen.projections.simple.Crast.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.Eck1.forward {α : Type} [Num α] (self : Gen.projections.simple.Eck1) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let FC : α := (0.92131773192356127802 : α); let RP : α := (0.31830988618379067154 : α); .ok ((FC * lam) * ((1.0 : α) - (RP * (Num.abs phi))), FC * phi))

@[nospecialize] def Gen.projections.simple.Eck1.inverse {α : Type} [Num α] (self : Gen.projections.simple.Eck1) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let FC : α := (0.92131773192356127802 : α); let RP : α := (0.31830988618379067154 : α); let phi := y / FC; .ok (x / (FC * ((1.0 : α) - (RP * (Num.abs phi)))), phi))

@[nospecialize] def Gen.projections.simple.Eck1.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Eck1) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Eck1.forward (α := α) self, inverse := Gen.projections.simple.Eck1.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.Eck2.forward {α : Type} [Num α] (self : Gen.projections.simple.Eck2) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let FXC : α := (0.46065886596178063902 : α)
  let FYC : α := (1.44720250911653531871 : α)
  let width := Num.sqrt ((4.0 : α) - ((3.0 : α) * (Num.sin (Num.abs phi))))
  let mut y := FYC * ((2.0 : α) - width)
  if phi < (0.0 : α) then
    y := -y
  return ((FXC * lam) * width, y)

@[nospecialize] def Gen.projections.simple.Eck2.inverse {α : Type} [Num α] (self : Gen.projections.simple.Eck2) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let FXC : α := (0.46065886596178063902 : α)
  let FYC : α := (1.44720250911653531871 : α)
  let C13 : α := (0.33333333333333333333 : α)
  let width := (2.0 : α) - ((Num.abs y) / FYC)
  let lam := x / (FXC * width)
  let mut sine := ((4.0 : α) - (width * width)) * C13
  if (Num.abs sine) ≥ (1.0 : α) then
    if (Num.abs sine) > (Gen.projections.simple.ONEEPS (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    sine := if sine < (0.0 : α) then (-1.0 : α) else (1.0 : α)
  let mut phi := Num.asin sine
  if y < (0.0 : α) then
    phi := -phi
  return (lam, phi)

@[nospecialize] def Gen.projections.simple.Eck2.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Eck2) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Eck2.forward (α := α) self, inverse := Gen.projections.simple.Eck2.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.Eck4.forward {α : Type} [Num α] (self : Gen.projections.simple.Eck4) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let C_X : α := (0.42223820031577120149 : α)
  let C_Y : α := (1.32650042817700232218 : α)
  let C_P : α := (3.57079632679489661922 : α)
  let p := C_P * (Num.sin phi)
  let mut vv := phi * phi
  let mut theta := phi * ((0.895168 : α) + (vv * ((0.0218849 : α) + (vv * (0.00826809 : α)))))
  let mut converged := false
  for _ in Rs.rangeI (0 : Int) (6 : Int) do
    let c := Num.cos theta
    let s := Num.sin theta
    vv := ((theta + (s * (c + (2.0 : α)))) - p) / (((1.0 : α) + (c * (c + (2.0 : α)))) - (s * s))
    theta := theta - vv
    if (Num.abs vv) < (1.0e-7 : α) then
      converged := true
      break
  if converged = true then
    return ((C_X * lam) * ((1.0 : α) + (Num.cos theta)), C_Y * (Num.sin theta))
  else
    return (C_X * lam, if theta < (0.0 : α) then (-C_Y) else C_Y)

@[nospecialize] def Gen.projections.simple.asin_proj {α : Type} [Num α] (v : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) v)

@[nospecialize] def Gen.projections.simple.Eck4.inverse {α : Type} [Num α] (self : Gen.projections.simple.Eck4) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let C_X : α := (0.42223820031577120149 : α)
  let RC_Y : α := (0.75386330736002178205 : α)
  let RC_P : α := (0.28004957675577868795 : α)
  let sin_theta := y * RC_Y
  let near := (1.0 : α) - (Num.abs sin_theta)
  let mut t'1 : (α × α) := default
  if (decide ((0.0 : α) ≤ near) && decide (near ≤ (1.0e-12 : α))) = true then
    t'1 := (x / C_X, if sin_theta > (0.0 : α) then (Rs.fracPi2 : α) else (-(Rs.fracPi2 : α)))
  else
    let t'2 ← (Gen.projections.simple.asin_proj (α := α)) sin_theta
    let theta := t'2
    let cos_theta := Num.cos theta
    let sin_phi := (theta + (sin_theta * (cos_theta + (2.0 : α)))) * RC_P
    let t'3 ← (Gen.projections.simple.asin_proj (α := α)) sin_phi
    t'1 := (x / (C_X * ((1.0 : α) + cos_theta)), t'3)
  let (lam, phi) := t'1
  let mut lam := lam
  if ¬ (self.over = true) then
    let excess := (Num.abs lam) - (Num.pi : α)
    if excess > (0.0 : α) then
      if excess > (1.0e-10 : α) then
        throw Gen.engine.TransformError.OutsideDomain
      lam := if lam > (0.0 : α) then (Num.pi : α) else (-(Num.pi : α))
  return (lam, phi)

@[nospecialize] def Gen.projections.simple.Eck4.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Eck4) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Eck4.forward (α := α) self, inverse := Gen.projections.simple.Eck4.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.Eck5.forward {α : Type} [Num α] (self : Gen.projections.simple.Eck5) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let XF : α := (0.44101277172455148219 : α); let YF : α := (0.88202554344910296438 : α); .ok ((XF * ((1.0 : α) + (Num.cos phi))) * lam, YF * phi))

@[nospecialize] def Gen.projections.simple.Eck5.inverse {α : Type} [Num α] (self : Gen.projections.simple.Eck5) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let RXF : α := (2.26750802723822639137 : α); let RYF : α := (1.13375401361911319568 : α); let phi := RYF * y; .ok ((RXF * x) / ((1.0 : α) + (Num.cos phi)), phi))

@[nospecialize] def Gen.projections.simple.Eck5.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Eck5) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Eck5.forward (α := α) self, inverse := Gen.projections.simple.Eck5.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.EckFamily.forward {α : Type} [Num α] (self : (Gen.projections.simple.EckFamily α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok ((self.cx * lam) * (self.a + ((Gen.projmath.asqrt (α := α)) ((1.0 : α) - ((self.b * phi) * phi)))), self.cy * phi)

@[nospecialize] def Gen.projections.simple.EckFamily.inverse {α : Type} [Num α] (self : (Gen.projections.simple.EckFamily α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let phi := y / self.cy; let denom := self.cx * (self.a + ((Gen.projmath.asqrt (α := α)) ((1.0 : α) - ((self.b * phi) * phi)))); let lam := if Num.eq denom (0.0 : α) then (Num.infinity : α) else (x / denom); .ok (lam, phi))

@[nospecialize] def Gen.projections.simple.EckFamily.toKernel {α : Type} [Num α] (self : (Gen.projections.simple.EckFamily α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.EckFamily.forward (α := α) self, inverse := Gen.projections.simple.EckFamily.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.Fahey.forward {α : Type} [Num α] (self : Gen.projections.simple.Fahey) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let t := Num.tan ((0.5 : α) * phi); .ok (((0.819152 : α) * lam) * ((Gen.projmath.asqrt (α := α)) ((1.0 : α) - (t * t))), (1.819152 : α) * t))

@[nospecialize] def Gen.projections.simple.Fahey.inverse {α : Type} [Num α] (self : Gen.projections.simple.Fahey) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let TOL : α := (1.0e-6 : α); let t := y / (1.819152 : α); let phi := (2.0 : α) * (Num.atan t); let remain := (1.0 : α) - (t * t); let lam := if (Num.abs remain) < TOL then (0.0 : α) else (x / ((0.819152 : α) * (Num.sqrt remain))); .ok (lam, phi))

@[nospecialize] def Gen.projections.simple.Fahey.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Fahey) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Fahey.forward (α := α) self, inverse := Gen.projections.simple.Fahey.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.FoucS.forward {α : Type} [Num α] (self : (Gen.projections.simple.FoucS α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let t := Num.cos phi; .ok ((lam * t) / (self.n + (self.n1 * t)), (self.n * phi) + (self.n1 * (Num.sin phi))))

@[nospecialize] def Gen.projections.simple.FoucS.inverse {α : Type} [Num α] (self : (Gen.projections.simple.FoucS α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut t'1 : α := default
  if Num.eq self.n (0.0 : α) then
    let t'2 ← (Gen.projections.simple.asin_proj (α := α)) y
    t'1 := t'2
  else
    let mut phi := y
    let mut left := (10 : Int)
    let mut converged := false
    for _ in [0:Rs.loopFuel] do
      if ¬ (left > (0 : Int)) then break
      left := left - (1 : Int)
      let step := (((self.n * phi) + (self.n1 * (Num.sin phi))) - y) / (self.n + (self.n1 * (Num.cos phi)))
      phi := phi - step
      if (Num.abs step) < (1.0e-7 : α) then
        converged := true
        break
    if ¬ (converged = true) then
      if y < (0.0 : α) then
        t'1 := -(Rs.fracPi2 : α)
      else
        t'1 := (Rs.fracPi2 : α)
    else
      t'1 := phi
  let phi := t'1
  let v := Num.cos phi
  return ((x * (self.n + (self.n1 * v))) / v, phi)

@[nospecialize] def Gen.projections.simple.FoucS.toKernel {α : Type} [Num α] (self : (Gen.projections.simple.FoucS α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.FoucS.forward (α := α) self, inverse := Gen.projections.simple.FoucS.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.Gall.forward {α : Type} [Num α] (self : Gen.projections.simple.Gall) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let XF : α := (0.70710678118654752440 : α); let YF : α := (1.70710678118654752440 : α); .ok (XF * lam, YF * (Num.tan ((0.5 : α) * phi))))

@[nospecialize] def Gen.projections.simple.Gall.inverse {α : Type} [Num α] (self : Gen.projections.simple.Gall) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let RXF : α := (1.41421356237309504880 : α); let RYF : α := (0.58578643762690495119 : α); .ok (RXF * x, (2.0 : α) * (Num.atan (y * RYF))))

@[nospecialize] def Gen.projections.simple.Gall.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Gall) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Gall.forward (α := α) self, inverse := Gen.projections.simple.Gall.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.Mill.forward {α : Type} [Num α] (self : Gen.projections.simple.Mill) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok (lam, (Num.ln (Num.tan ((Rs.fracPi4 : α) + (phi * (0.4 : α))))) * (1.25 : α))

@[nospecialize] def Gen.projections.simple.Mill.inverse {α : Type} [Num α] (self : Gen.projections.simple.Mill) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok (x, (2.5 : α) * ((Num.atan (Num.exp ((0.8 : α) * y))) - (Rs.fracPi4 : α)))

@[nospecialize] def Gen.projections.simple.Mill.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Mill) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Mill.forward (α := α) self, inverse := Gen.projections.simple.Mill.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.Tcc.forward {α : Type} [Num α] (self : Gen.projections.simple.Tcc) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let b := (Num.cos phi) * (Num.sin lam)
  let bt := (1.0 : α) - (b * b)
  if bt < (Gen.projections.simple.EPS10 (α := α) : α) then
    throw Gen.engine.TransformError.OutsideDomain
  return (b / (Num.sqrt bt), Num.atan2 (Num.tan phi) (Num.cos lam))

@[nospecialize] def Gen.projections.simple.Tcc.inverse {α : Type} [Num α] (self : Gen.projections.simple.Tcc) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .error Gen.engine.TransformError.NoInverse

@[nospecialize] def Gen.projections.simple.Tcc.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Tcc) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Tcc.forward (α := α) self, inverse := Gen.projections.simple.Tcc.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.Tcea.forward {α : Type} [Num α] (self : (Gen.projections.simple.Tcea α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok (((Num.cos phi) * (Num.sin lam)) / self.k0, self.k0 * ((Num.atan2 (Num.tan phi) (Num.cos lam)) - self.phi0))

@[nospecialize] def Gen.projections.simple.Tcea.inverse {α : Type} [Num α] (self : (Gen.projections.simple.Tcea α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  y := (y / self.k0) + self.phi0
  x := x * self.k0
  let t := Num.sqrt ((1.0 : α) - (x * x))
  return (Num.atan2 x (t * (Num.cos y)), Num.asin (t * (Num.sin y)))

@[nospecialize] def Gen.projections.simple.Tcea.toKernel {α : Type} [Num α] (self : (Gen.projections.simple.Tcea α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Tcea.forward (α := α) self, inverse := Gen.projections.simple.Tcea.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.Wag2.forward {α : Type} [Num α] (self : Gen.projections.simple.Wag2) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let C_X : α := (0.92483 : α)
  let C_Y : α := (1.38725 : α)
  let C_P1 : α := (0.88022 : α)
  let C_P2 : α := (0.88550 : α)
  let t'1 ← (Gen.projections.simple.asin_proj (α := α)) (C_P1 * (Num.sin (C_P2 * phi)))
  let phi'2 := t'1
  return ((C_X * lam) * (Num.cos phi'2), C_Y * phi'2)

@[nospecialize] def Gen.projections.simple.Wag2.inverse {α : Type} [Num α] (self : Gen.projections.simple.Wag2) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let C_X : α := (0.92483 : α)
  let C_Y : α := (1.38725 : α)
  let C_P1 : α := (0.88022 : α)
  let C_P2 : α := (0.88550 : α)
  let phi := y / C_Y
  let lam := x / (C_X * (Num.cos phi))
  let t'1 ← (Gen.projections.simple.asin_proj (α := α)) ((Num.sin phi) / C_P1)
  return (lam, t'1 / C_P2)

@[nospecialize] def Gen.projections.simple.Wag2.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Wag2) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Wag2.forward (α := α) self, inverse := Gen.projections.simple.Wag2.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.Wag3.forward {α : Type} [Num α] (self : (Gen.projections.simple.Wag3 α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let TWOTHIRD : α := (0.6666666666666666666667 : α); .ok ((self.cx * lam) * (Num.cos (TWOTHIRD * phi)), phi))

@[nospecialize] def Gen.projections.simple.Wag3.inverse {α : Type} [Num α] (self : (Gen.projections.simple.Wag3 α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let TWOTHIRD : α := (0.6666666666666666666667 : α); .ok (x / (self.cx * (Num.cos (TWOTHIRD * y))), y))

@[nospecialize] def Gen.projections.simple.Wag3.toKernel {α : Type} [Num α] (self : (Gen.projections.simple.Wag3 α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Wag3.forward (α := α) self, inverse := Gen.projections.simple.Wag3.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.simple.Wink1.forward {α : Type} [Num α] (self : (Gen.projections.simple.Wink1 α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok (((0.5 : α) * lam) * (self.cosphi1 + (Num.cos phi)), phi)

@[nospecialize] def Gen.projections.simple.Wink1.inverse {α : Type} [Num α] (self : (Gen.projections.simple.Wink1 α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok (((2.0 : α) * x) / (self.cosphi1 + (Num.cos y)), y)

@[nospecialize] def Gen.projections.simple.Wink1.toKernel {α : Type} [Num α] (self : (Gen.projections.simple.Wink1 α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Wink1.forward (α := α) self, inverse := Gen.projections.simple.Wink1.inverse (α := α) self }
  base

end ProjModel

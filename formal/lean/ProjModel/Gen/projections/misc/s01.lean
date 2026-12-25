-- Written by formal/extract from src/projections/misc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.misc.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.misc.August.forward {α : Type} [Num α] (self : Gen.projections.misc.August) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lam := lam
  let M : α := (1.333333333333333 : α)
  let t := Num.tan ((0.5 : α) * phi)
  let c1 := Num.sqrt ((1.0 : α) - (t * t))
  lam := lam * (0.5 : α)
  let c := (1.0 : α) + (c1 * (Num.cos lam))
  let x1 := ((Num.sin lam) * c1) / c
  let y1 := t / c
  let x12 := x1 * x1
  let y12 := y1 * y1
  return ((M * x1) * (((3.0 : α) + x12) - ((3.0 : α) * y12)), (M * y1) * (((3.0 : α) + ((3.0 : α) * x12)) - y12))

@[nospecialize] def Gen.projections.misc.no_inverse {α : Type} [Num α] : (Except Gen.engine.TransformError (α × α)) :=
  .error Gen.engine.TransformError.NoInverse

@[nospecialize] def Gen.projections.misc.August.inverse {α : Type} [Num α] (self : Gen.projections.misc.August) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  Gen.projections.misc.no_inverse (α := α)

@[nospecialize] def Gen.projections.misc.August.toKernel {α : Type} [Num α] (self : Gen.projections.misc.August) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.misc.August.forward (α := α) self, inverse := Gen.projections.misc.August.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.misc.Boggs.forward {α : Type} [Num α] (self : Gen.projections.misc.Boggs) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let EPS : α := (1.0e-7 : α)
  let FXC : α := (2.00276 : α)
  let FXC2 : α := (1.11072 : α)
  let FYC : α := (0.49931 : α)
  let mut theta := phi
  let mut t'1 : α := default
  if (Num.abs ((Num.abs phi) - (Rs.fracPi2 : α))) < EPS then
    t'1 := (0.0 : α)
  else
    let c := (Num.sin theta) * (Num.pi : α)
    for _ in Rs.rangeI (0 : Int) (20 : Int) do
      let step := ((theta + (Num.sin theta)) - c) / ((1.0 : α) + (Num.cos theta))
      theta := theta - step
      if (Num.abs step) < EPS then
        break
    theta := theta * (0.5 : α)
    t'1 := (FXC * lam) / (((1.0 : α) / (Num.cos phi)) + (FXC2 / (Num.cos theta)))
  let x := t'1
  return (x, FYC * (phi + ((Rs.sqrt2 : α) * (Num.sin theta))))

@[nospecialize] def Gen.projections.misc.Boggs.inverse {α : Type} [Num α] (self : Gen.projections.misc.Boggs) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  Gen.projections.misc.no_inverse (α := α)

@[nospecialize] def Gen.projections.misc.Boggs.toKernel {α : Type} [Num α] (self : Gen.projections.misc.Boggs) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.misc.Boggs.forward (α := α) self, inverse := Gen.projections.misc.Boggs.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.misc.Denoy.forward {α : Type} [Num α] (self : Gen.projections.misc.Denoy) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let C0 : α := (0.95 : α); let C1 : α := (-0.08333333333333333333 : α); let C3 : α := (0.00166666666666666666 : α); let D1 : α := (0.9 : α); let D5 : α := (0.03 : α); let abs_lam := Num.abs lam; let factor := (C0 + (abs_lam * (C1 + ((abs_lam * abs_lam) * C3)))) * (phi * (D1 + ((((D5 * phi) * phi) * phi) * phi))); .ok (lam * (Num.cos factor), phi))

@[nospecialize] def Gen.projections.misc.Denoy.inverse {α : Type} [Num α] (self : Gen.projections.misc.Denoy) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  Gen.projections.misc.no_inverse (α := α)

@[nospecialize] def Gen.projections.misc.Denoy.toKernel {α : Type} [Num α] (self : Gen.projections.misc.Denoy) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.misc.Denoy.forward (α := α) self, inverse := Gen.projections.misc.Denoy.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.misc.Larr.forward {α : Type} [Num α] (self : Gen.projections.misc.Larr) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let SIXTH : α := (0.16666666666666666 : α); .ok (((0.5 : α) * lam) * ((1.0 : α) + (Num.sqrt (Num.cos phi))), phi / ((Num.cos ((0.5 : α) * phi)) * (Num.cos (SIXTH * lam)))))

@[nospecialize] def Gen.projections.misc.Larr.inverse {α : Type} [Num α] (self : Gen.projections.misc.Larr) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  Gen.projections.misc.no_inverse (α := α)

@[nospecialize] def Gen.projections.misc.Larr.toKernel {α : Type} [Num α] (self : Gen.projections.misc.Larr) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.misc.Larr.forward (α := α) self, inverse := Gen.projections.misc.Larr.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.misc.Lask.forward {α : Type} [Num α] (self : Gen.projections.misc.Lask) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let l2 := lam * lam; let p2 := phi * phi; let x := lam * ((0.975534 : α) + (p2 * (((-0.119161 : α) + (l2 * (-0.0143059 : α))) + (p2 * (-0.0547009 : α))))); let y := phi * (((1.00384 : α) + (l2 * (((0.0802894 : α) + (p2 * (-0.0285500 : α))) + (l2 * (0.000199025 : α))))) + (p2 * ((0.0998909 : α) + (p2 * (-0.0491032 : α))))); .ok (x, y))

@[nospecialize] def Gen.projections.misc.Lask.inverse {α : Type} [Num α] (self : Gen.projections.misc.Lask) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  Gen.projections.misc.no_inverse (α := α)

@[nospecialize] def Gen.projections.misc.Lask.toKernel {α : Type} [Num α] (self : Gen.projections.misc.Lask) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.misc.Lask.forward (α := α) self, inverse := Gen.projections.misc.Lask.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.misc.Nell.forward {α : Type} [Num α] (self : Gen.projections.misc.Nell) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut phi := phi
  let k := (2.0 : α) * (Num.sin phi)
  let p2 := phi * phi
  phi := phi * ((1.00371 : α) + (p2 * ((-0.0935382 : α) + (p2 * (-0.011412 : α)))))
  for _ in Rs.rangeI (0 : Int) (10 : Int) do
    let step := ((phi + (Num.sin phi)) - k) / ((1.0 : α) + (Num.cos phi))
    phi := phi - step
    if (Num.abs step) < (1.0e-7 : α) then
      break
  return (((0.5 : α) * lam) * ((1.0 : α) + (Num.cos phi)), phi)

@[nospecialize] def Gen.projections.misc.asin_or {α : Type} [Num α] (v : α) : (Except Gen.engine.TransformError α) :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) v)

@[nospecialize] def Gen.projections.misc.Nell.inverse {α : Type} [Num α] (self : Gen.projections.misc.Nell) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← (Gen.projections.misc.asin_or (α := α)) ((0.5 : α) * (y + (Num.sin y)))
  return (((2.0 : α) * x) / ((1.0 : α) + (Num.cos y)), t'1)

@[nospecialize] def Gen.projections.misc.Nell.toKernel {α : Type} [Num α] (self : Gen.projections.misc.Nell) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.misc.Nell.forward (α := α) self, inverse := Gen.projections.misc.Nell.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.misc.Putp2.forward {α : Type} [Num α] (self : Gen.projections.misc.Putp2) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut phi := phi
  let C_X : α := (1.89490 : α)
  let C_Y : α := (1.71848 : α)
  let C_P : α := (0.6141848493043784 : α)
  let PI_DIV_3 : α := (1.0471975511965977 : α)
  let p := C_P * (Num.sin phi)
  let p2 := phi * phi
  phi := phi * ((0.615709 : α) + (p2 * ((0.00909953 : α) + (p2 * (0.0046292 : α)))))
  let mut converged := false
  for _ in Rs.rangeI (0 : Int) (10 : Int) do
    let c := Num.cos phi
    let s := Num.sin phi
    let step := ((phi + (s * (c - (1.0 : α)))) - p) / (((1.0 : α) + (c * (c - (1.0 : α)))) - (s * s))
    phi := phi - step
    if (Num.abs step) < (1.0e-10 : α) then
      converged := true
      break
  if ¬ (converged = true) then
    phi := if phi < (0.0 : α) then (-PI_DIV_3) else PI_DIV_3
  return ((C_X * lam) * ((Num.cos phi) - (0.5 : α)), C_Y * (Num.sin phi))

@[nospecialize] def Gen.projections.misc.Putp2.inverse {α : Type} [Num α] (self : Gen.projections.misc.Putp2) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let C_X : α := (1.89490 : α)
  let C_Y : α := (1.71848 : α)
  let C_P : α := (0.6141848493043784 : α)
  let t'1 ← (Gen.projections.misc.asin_or (α := α)) (y / C_Y)
  let phi := t'1
  let c := Num.cos phi
  let lam := x / (C_X * (c - (0.5 : α)))
  let t'2 ← (Gen.projections.misc.asin_or (α := α)) ((phi + ((Num.sin phi) * (c - (1.0 : α)))) / C_P)
  return (lam, t'2)

@[nospecialize] def Gen.projections.misc.Putp2.toKernel {α : Type} [Num α] (self : Gen.projections.misc.Putp2) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.misc.Putp2.forward (α := α) self, inverse := Gen.projections.misc.Putp2.inverse (α := α) self }
  base

@[nospecialize] def Gen.projections.misc.Wag7.forward {α : Type} [Num α] (self : Gen.projections.misc.Wag7) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut lam := lam
  let mut y := (0.90630778703664996 : α) * (Num.sin phi)
  let theta := Num.asin y
  let ct := Num.cos theta
  lam := lam / (3.0 : α)
  let mut x := ((2.66723 : α) * ct) * (Num.sin lam)
  let d := (1.0 : α) / (Num.sqrt ((0.5 : α) * ((1.0 : α) + (ct * (Num.cos lam)))))
  y := y * ((1.24104 : α) * d)
  x := x * d
  return (x, y)

@[nospecialize] def Gen.projections.misc.Wag7.inverse {α : Type} [Num α] (self : Gen.projections.misc.Wag7) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  Gen.projections.misc.no_inverse (α := α)

@[nospecialize] def Gen.projections.misc.Wag7.toKernel {α : Type} [Num α] (self : Gen.projections.misc.Wag7) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.misc.Wag7.forward (α := α) self, inverse := Gen.projections.misc.Wag7.inverse (α := α) self }
  base

end ProjModel

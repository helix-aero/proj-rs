-- Written by formal/extract from src/projections/adams.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.adams.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.adams.adams_forward {α : Type} [Num α] (mode : Gen.projections.adams.Mode) (lam : α) (phi : α) : (Except Gen.engine.TransformError (Gen.projections.adams.Raw α)) := do
  let mut outside := false
  let mut t'1 : (α × α × Bool × Bool) := default
  match mode with
  | Gen.projections.adams.Mode.Hemi =>
    if ((Num.abs lam) - (Gen.projections.adams.TOL (α := α) : α)) > (Rs.fracPi2 : α) then
      throw Gen.engine.TransformError.OutsideDomain
    let sin_phi := Num.sin phi
    let mut a := (Num.cos phi) * (Num.sin lam)
    let negate_m := decide ((sin_phi + a) < (0.0 : α))
    let negate_n := decide ((sin_phi - a) < (0.0 : α))
    let (t'3, t'4) := Gen.projections.adams.take (α := α) ((Gen.projections.adams.aacos (α := α)) a) outside
    outside := t'4
    a := t'3
    t'1 := (a, (Rs.fracPi2 : α) - phi, negate_m, negate_n)
  | Gen.projections.adams.Mode.Ws1 =>
    let sp := Num.tan ((0.5 : α) * phi)
    let (t'6, t'7) := Gen.projections.adams.take (α := α) ((Gen.projections.adams.aasin (α := α)) sp) outside
    outside := t'7
    let mut b := (Num.cos t'6) * (Num.sin ((0.5 : α) * lam))
    let (t'8, t'9) := Gen.projections.adams.take (α := α) ((Gen.projections.adams.aacos (α := α)) ((b - sp) * (Gen.projections.adams.RSQRT2 (α := α) : α))) outside
    outside := t'9
    let a := t'8
    let (t'10, t'11) := Gen.projections.adams.take (α := α) ((Gen.projections.adams.aacos (α := α)) ((b + sp) * (Gen.projections.adams.RSQRT2 (α := α) : α))) outside
    outside := t'11
    b := t'10
    t'1 := (a, b, decide (lam < (0.0 : α)), decide (phi < (0.0 : α)))
  | Gen.projections.adams.Mode.Ws2 =>
    let spp := Num.tan ((0.5 : α) * phi)
    let (t'13, t'14) := Gen.projections.adams.take (α := α) ((Gen.projections.adams.aasin (α := α)) spp) outside
    outside := t'14
    let mut a := (Num.cos t'13) * (Num.sin ((0.5 : α) * lam))
    let negate_m := decide ((spp + a) < (0.0 : α))
    let negate_n := decide ((spp - a) < (0.0 : α))
    let (t'15, t'16) := Gen.projections.adams.take (α := α) ((Gen.projections.adams.aacos (α := α)) spp) outside
    outside := t'16
    let b := t'15
    let (t'17, t'18) := Gen.projections.adams.take (α := α) ((Gen.projections.adams.aacos (α := α)) a) outside
    outside := t'18
    a := t'17
    t'1 := (a, b, negate_m, negate_n)
  let (a, b, negate_m, negate_n) := t'1
  let (t'19, t'20) := Gen.projections.adams.take (α := α) ((Gen.projections.adams.aasin (α := α)) (Num.sqrt ((1.0 : α) + ((Gen.projections.adams.cpp_min (α := α)) (0.0 : α) (Num.cos (a + b)))))) outside
  outside := t'20
  let mut m := t'19
  if negate_m = true then
    m := -m
  let (t'21, t'22) := Gen.projections.adams.take (α := α) ((Gen.projections.adams.aasin (α := α)) (Num.sqrt (Num.abs ((1.0 : α) - ((Gen.projections.adams.cpp_max (α := α)) (0.0 : α) (Num.cos (a - b))))))) outside
  outside := t'22
  let mut n := t'21
  if negate_n = true then
    n := -n
  let mut x := (Gen.projections.adams.ell_int_5 (α := α)) m
  let mut y := (Gen.projections.adams.ell_int_5 (α := α)) n
  if (match mode with | Gen.projections.adams.Mode.Hemi | Gen.projections.adams.Mode.Ws2 => true | _ => false) = true then
    let temp := x
    x := (Gen.projections.adams.RSQRT2 (α := α) : α) * (x - y)
    y := (Gen.projections.adams.RSQRT2 (α := α) : α) * (temp + y)
  return ({ x := x, y := y, outside := outside } : (Gen.projections.adams.Raw α))

@[nospecialize] def Gen.projections.adams.Adams.forward {α : Type} [Num α] (self : Gen.projections.adams.Adams) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← (Gen.projections.adams.adams_forward (α := α)) self.mode lam phi
  let raw := t'1
  if raw.outside = true then
    throw Gen.engine.TransformError.OutsideDomain
  else
    return (raw.x, raw.y)

@[nospecialize] def Gen.projections.adams.ws2_inverse {α : Type} [Num α] (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut phi := ((Gen.projections.adams.cpp_max (α := α)) ((Gen.projections.adams.cpp_min (α := α)) (y / (Gen.projections.adams.WS2_PHI_SCALE (α := α) : α)) (1.0 : α)) (-1.0 : α)) * (Rs.fracPi2 : α)
  let mut lam := if (Num.abs phi) ≥ (Rs.fracPi2 : α) then (0.0 : α) else (((Gen.projections.adams.cpp_max (α := α)) ((Gen.projections.adams.cpp_min (α := α)) ((x / (Gen.projections.adams.WS2_LAM_SCALE (α := α) : α)) / (Num.cos phi)) (1.0 : α)) (-1.0 : α)) * (Num.pi : α))
  let mut poisoned := false
  let mut dlam_x := (0.0 : α)
  let mut dlam_y := (0.0 : α)
  let mut dphi_x := (0.0 : α)
  let mut dphi_y := (0.0 : α)
  for iteration in Rs.rangeI (0 : Int) (15 : Int) do
    let t'1 ← (Gen.projections.adams.adams_forward (α := α)) Gen.projections.adams.Mode.Ws2 lam phi
    let approx := t'1
    poisoned := poisoned || approx.outside
    let dx := approx.x - x
    let dy := approx.y - y
    if ((Num.abs dx) < (Gen.projections.adams.INV_TOL (α := α) : α)) ∧ ((Num.abs dy) < (Gen.projections.adams.INV_TOL (α := α) : α)) then
      if poisoned = true then
        throw Gen.engine.TransformError.OutsideDomain
      else
        return (lam, phi)
    if ((iteration = (0 : Int)) ∨ ((Num.abs dx) > (1.0e-6 : α))) ∨ ((Num.abs dy) > (1.0e-6 : α)) then
      let step_lam := if lam > (0.0 : α) then (-1.0e-6 : α) else (1.0e-6 : α)
      let t'2 ← (Gen.projections.adams.adams_forward (α := α)) Gen.projections.adams.Mode.Ws2 (lam + step_lam) phi
      let at_lam := t'2
      poisoned := poisoned || at_lam.outside
      let dx_lam := (at_lam.x - approx.x) / step_lam
      let dy_lam := (at_lam.y - approx.y) / step_lam
      let step_phi := if phi > (0.0 : α) then (-1.0e-6 : α) else (1.0e-6 : α)
      let t'3 ← (Gen.projections.adams.adams_forward (α := α)) Gen.projections.adams.Mode.Ws2 lam (phi + step_phi)
      let at_phi := t'3
      poisoned := poisoned || at_phi.outside
      let dx_phi := (at_phi.x - approx.x) / step_phi
      let dy_phi := (at_phi.y - approx.y) / step_phi
      let det := (dx_lam * dy_phi) - (dx_phi * dy_lam)
      if ¬ Num.eq det (0.0 : α) then
        dlam_x := dy_phi / det
        dlam_y := (-dx_phi) / det
        dphi_x := (-dy_lam) / det
        dphi_y := dx_lam / det
    lam := lam - ((Gen.projections.adams.cpp_max (α := α)) ((Gen.projections.adams.cpp_min (α := α)) ((dx * dlam_x) + (dy * dlam_y)) (0.3 : α)) (-0.3 : α))
    if lam < (-(Num.pi : α)) then
      lam := -(Num.pi : α)
    else
      if lam > (Num.pi : α) then
        lam := (Num.pi : α)
    phi := phi - ((Gen.projections.adams.cpp_max (α := α)) ((Gen.projections.adams.cpp_min (α := α)) ((dx * dphi_x) + (dy * dphi_y)) (0.3 : α)) (-0.3 : α))
    if phi < (-(Rs.fracPi2 : α)) then
      phi := -(Rs.fracPi2 : α)
    else
      if phi > (Rs.fracPi2 : α) then
        phi := (Rs.fracPi2 : α)
  throw Gen.engine.TransformError.OutsideDomain

@[nospecialize] def Gen.projections.adams.Adams.inverse {α : Type} [Num α] (self : Gen.projections.adams.Adams) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  if self.mode = Gen.projections.adams.Mode.Ws2 then ((Gen.projections.adams.ws2_inverse (α := α)) x y) else (.error Gen.engine.TransformError.NoInverse)

@[nospecialize] def Gen.projections.adams.Adams.toKernel {α : Type} [Num α] (self : Gen.projections.adams.Adams) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.adams.Adams.forward (α := α) self, inverse := Gen.projections.adams.Adams.inverse (α := α) self }
  base

end ProjModel

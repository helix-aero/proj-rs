-- Written by formal/extract from src/projections/adams.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.adams.NO_KEYS {α : Type} [Num α] : (Array String) :=
  #[]

def Gen.projections.adams.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if (match name with | "adams_hemi" | "adams_ws1" | "adams_ws2" => true | _ => false) = true then (some (Gen.projections.adams.NO_KEYS (α := α) : (Array String))) else none

inductive Gen.projections.adams.Mode where
  | Hemi
  | Ws1
  | Ws2
deriving Inhabited, Repr, DecidableEq
def Gen.projections.adams.Mode.toIdx : Gen.projections.adams.Mode → Int
  | .Hemi => 0
  | .Ws1 => 1
  | .Ws2 => 2

structure Gen.projections.adams.Adams where
  mode : Gen.projections.adams.Mode
deriving Inhabited, Repr, DecidableEq

def Gen.projections.adams.RSQRT2 {α : Type} [Num α] : α :=
  (0.7071067811865475244008443620 : α)

structure Gen.projections.adams.Raw (α : Type) where
  x : α
  y : α
  outside : Bool
deriving Inhabited

def Gen.projections.adams.TOL {α : Type} [Num α] : α :=
  (1.0e-9 : α)

structure Gen.projections.adams.Clamped (α : Type) where
  value : α
  outside : Bool
deriving Inhabited

def Gen.projections.adams.ONE_TOL {α : Type} [Num α] : α :=
  (1.00000000000001 : α)

def Gen.projections.adams.aacos {α : Type} [Num α] (v : α) : (Gen.projections.adams.Clamped α) :=
  (let magnitude := Num.abs v; if magnitude ≥ (1.0 : α) then ({ value := if v < (0.0 : α) then (Num.pi : α) else (0.0 : α), outside := decide (magnitude > (Gen.projections.adams.ONE_TOL (α := α) : α)) } : (Gen.projections.adams.Clamped α)) else ({ value := Num.acos v, outside := false } : (Gen.projections.adams.Clamped α)))

def Gen.projections.adams.aasin {α : Type} [Num α] (v : α) : (Gen.projections.adams.Clamped α) :=
  (let magnitude := Num.abs v; if magnitude ≥ (1.0 : α) then ({ value := if v < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α), outside := decide (magnitude > (Gen.projections.adams.ONE_TOL (α := α) : α)) } : (Gen.projections.adams.Clamped α)) else ({ value := Num.asin v, outside := false } : (Gen.projections.adams.Clamped α)))

def Gen.projections.adams.cpp_max {α : Type} [Num α] (a : α) (b : α) : α :=
  if a < b then b else a

def Gen.projections.adams.cpp_min {α : Type} [Num α] (a : α) (b : α) : α :=
  if b < a then b else a

def Gen.projections.adams.ELL_C {α : Type} [Num α] : (Array α) :=
  #[(-8.58691003636495e-7 : α), (2.02692115653689e-7 : α), (3.12960480765314e-5 : α), (5.30394739921063e-5 : α), (-0.0012804644680613 : α), (-0.00575574836830288 : α), (0.0914203033408211 : α)]

def Gen.projections.adams.ELL_C0 {α : Type} [Num α] : α :=
  (2.19174570831038 : α)

def Gen.projections.adams.M_2_PI {α : Type} [Num α] : α :=
  (0.63661977236758134308 : α)

def Gen.projections.adams.ell_int_5 {α : Type} [Num α] (phi : α) : α := Id.run do
  let mut y := phi * (Gen.projections.adams.M_2_PI (α := α) : α)
  y := (((2.0 : α) * y) * y) - (1.0 : α)
  let y2 := (2.0 : α) * y
  let mut d1 := (0.0 : α)
  let mut d2 := (0.0 : α)
  for coefficient in (Gen.projections.adams.ELL_C (α := α) : (Array α)) do
    let temp := d1
    d1 := ((y2 * d1) - d2) + coefficient
    d2 := temp
  return phi * (((y * d1) - d2) + ((0.5 : α) * (Gen.projections.adams.ELL_C0 (α := α) : α)))

def Gen.projections.adams.take {α : Type} [Num α] (angle : (Gen.projections.adams.Clamped α)) (outside : Bool) : (α × Bool) := Id.run do
  let mut outside := outside
  outside := outside || angle.outside
  return (angle.value, outside)

def Gen.projections.adams.adams_forward {α : Type} [Num α] (mode : Gen.projections.adams.Mode) (lam : α) (phi : α) : (Except Gen.engine.TransformError (Gen.projections.adams.Raw α)) := do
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

def Gen.projections.adams.Adams.forward {α : Type} [Num α] (self : Gen.projections.adams.Adams) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← (Gen.projections.adams.adams_forward (α := α)) self.mode lam phi
  let raw := t'1
  if raw.outside = true then
    throw Gen.engine.TransformError.OutsideDomain
  else
    return (raw.x, raw.y)

def Gen.projections.adams.INV_TOL {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def Gen.projections.adams.WS2_LAM_SCALE {α : Type} [Num α] : α :=
  (2.62205760 : α)

def Gen.projections.adams.WS2_PHI_SCALE {α : Type} [Num α] : α :=
  (2.62181347 : α)

def Gen.projections.adams.ws2_inverse {α : Type} [Num α] (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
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

def Gen.projections.adams.Adams.inverse {α : Type} [Num α] (self : Gen.projections.adams.Adams) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  if self.mode = Gen.projections.adams.Mode.Ws2 then ((Gen.projections.adams.ws2_inverse (α := α)) x y) else (.error Gen.engine.TransformError.NoInverse)

def Gen.projections.adams.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : Gen.projections.adams.Mode := default
  match name with
  | "adams_hemi" =>
    t'1 := Gen.projections.adams.Mode.Hemi
  | "adams_ws1" =>
    t'1 := Gen.projections.adams.Mode.Ws1
  | "adams_ws2" =>
    t'1 := Gen.projections.adams.Mode.Ws2
  | _ =>
    return none
  let mode := t'1
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.adams.Adams.forward (α := α) ({ mode := mode } : Gen.projections.adams.Adams)) (Gen.projections.adams.Adams.inverse (α := α) ({ mode := mode } : Gen.projections.adams.Adams)))

end ProjModel

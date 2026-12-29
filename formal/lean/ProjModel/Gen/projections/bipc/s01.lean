-- Written by formal/extract from src/projections/bipc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.bipc.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.bipc.clamp_acos {α : Type} [Num α] (z : α) : (Except Gen.engine.TransformError α) := do
  let mut z := z
  if (Num.abs z) > (1.0 : α) then
    if (Num.abs z) > (Gen.projections.bipc.ONEEPS (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    z := Rs.clampF z (-1.0 : α) (1.0 : α)
  return Num.acos z

@[nospecialize] def Gen.projections.bipc.Bipc.forward {α : Type} [Num α] (self : Gen.projections.bipc.Bipc) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let cphi := Num.cos phi
  let sphi := Num.sin phi
  let mut cdlam := Num.cos ((Gen.projections.bipc.LAM_B (α := α) : α) - lam)
  let mut sdlam := Num.sin ((Gen.projections.bipc.LAM_B (α := α) : α) - lam)
  let pole := decide ((Num.abs ((Num.abs phi) - (Rs.fracPi2 : α))) < (Gen.projections.bipc.EPS (α := α) : α))
  let tphi := sphi / cphi
  let mut az := if pole = true then (if phi < (0.0 : α) then (Num.pi : α) else (0.0 : α)) else (Num.atan2 sdlam ((Gen.projections.bipc.C45 (α := α) : α) * (tphi - cdlam)))
  let tag := decide (az > (Gen.projections.bipc.AZ_BA (α := α) : α))
  let mut t'1 : (α × α × α) := default
  if tag = true then
    sdlam := lam + (Gen.projections.bipc.R110 (α := α) : α)
    cdlam := Num.cos sdlam
    sdlam := Num.sin sdlam
    let t'2 ← (Gen.projections.bipc.clamp_acos (α := α)) (((Gen.projections.bipc.S20 (α := α) : α) * sphi) + (((Gen.projections.bipc.C20 (α := α) : α) * cphi) * cdlam))
    let z := t'2
    if ¬ (pole = true) then
      az := Num.atan2 sdlam (((Gen.projections.bipc.C20 (α := α) : α) * tphi) - ((Gen.projections.bipc.S20 (α := α) : α) * cdlam))
    t'1 := (z, (Gen.projections.bipc.AZ_AB (α := α) : α), (Gen.projections.bipc.RHO_C (α := α) : α))
  else
    let t'3 ← (Gen.projections.bipc.clamp_acos (α := α)) ((Gen.projections.bipc.S45 (α := α) : α) * (sphi + (cphi * cdlam)))
    let z := t'3
    t'1 := (z, (Gen.projections.bipc.AZ_BA (α := α) : α), -(Gen.projections.bipc.RHO_C (α := α) : α))
  let (z, av, y) := t'1
  let mut y := y
  if z < (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let t_pow := Num.powf (Num.tan ((0.5 : α) * z)) (Gen.projections.bipc.N (α := α) : α)
  let mut r := (Gen.projections.bipc.F (α := α) : α) * t_pow
  let al := (0.5 : α) * ((Gen.projections.bipc.R104 (α := α) : α) - z)
  if al < (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  let t'4 ← (Gen.projections.bipc.clamp_acos (α := α)) ((t_pow + (Num.powf (Num.tan al) (Gen.projections.bipc.N (α := α) : α))) / (Gen.projections.bipc.T (α := α) : α))
  let al'5 := t'4
  let t := (Gen.projections.bipc.N (α := α) : α) * (av - az)
  if (Num.abs t) < al'5 then
    r := r / (Num.cos (al'5 + (if tag = true then t else (-t))))
  let mut x := r * (Num.sin t)
  y := y + ((if tag = true then (-r) else r) * (Num.cos t))
  if self.noskew = true then
    let saved := x
    x := ((-x) * (Gen.projections.bipc.C_AZC (α := α) : α)) - (y * (Gen.projections.bipc.S_AZC (α := α) : α))
    y := ((-y) * (Gen.projections.bipc.C_AZC (α := α) : α)) + (saved * (Gen.projections.bipc.S_AZC (α := α) : α))
  return (x, y)

@[nospecialize] def Gen.projections.bipc.Bipc.checked {α : Type} [Num α] (self : Gen.projections.bipc.Bipc) (place : (Except Gen.engine.TransformError (α × α))) (drawn : (α × α)) : (Except Gen.engine.TransformError (α × α)) := do
  let t'1 ← place
  let (lam, phi) := t'1
  let t'2 ← Gen.projections.bipc.Bipc.forward (α := α) self lam phi
  let (x, y) := t'2
  if (Num.hypot (x - drawn.1) (y - drawn.2)) ≤ (Gen.projections.bipc.SAME_POINT (α := α) : α) then
    return (lam, phi)
  else
    throw Gen.engine.TransformError.OutsideDomain

@[nospecialize] def Gen.projections.bipc.Cone.unroll {α : Type} [Num α] (self : Gen.projections.bipc.Cone) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut y := y
  let neg := match self with | Gen.projections.bipc.Cone.B => true | _ => false
  let mut t'1 : (α × α × α) := default
  if neg = true then
    y := (Gen.projections.bipc.RHO_C (α := α) : α) - y
    t'1 := ((Gen.projections.bipc.S20 (α := α) : α), (Gen.projections.bipc.C20 (α := α) : α), (Gen.projections.bipc.AZ_AB (α := α) : α))
  else
    y := y + (Gen.projections.bipc.RHO_C (α := α) : α)
    t'1 := ((Gen.projections.bipc.S45 (α := α) : α), (Gen.projections.bipc.C45 (α := α) : α), (Gen.projections.bipc.AZ_BA (α := α) : α))
  let (s, c, av) := t'1
  let rp := Num.hypot x y
  let mut az := Num.atan2 x y
  let faz := Num.abs az
  let mut r := rp
  let mut previous := rp
  let mut z := (0.0 : α)
  let mut guard := (50 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (guard ≠ (0 : Int)) then break
    z := (2.0 : α) * (Num.atan (Num.powf (r / (Gen.projections.bipc.F (α := α) : α)) ((1.0 : α) / (Gen.projections.bipc.N (α := α) : α))))
    let al := Num.acos (((Num.powf (Num.tan ((0.5 : α) * z)) (Gen.projections.bipc.N (α := α) : α)) + (Num.powf (Num.tan ((0.5 : α) * ((Gen.projections.bipc.R104 (α := α) : α) - z))) (Gen.projections.bipc.N (α := α) : α))) / (Gen.projections.bipc.T (α := α) : α))
    r := if faz < al then (rp * (Num.cos (al + (if neg = true then az else (-az))))) else rp
    if (Num.abs (previous - r)) < (Gen.projections.bipc.EPS (α := α) : α) then
      break
    previous := r
    guard := guard - (1 : Int)
  if guard = (0 : Int) then
    throw Gen.engine.TransformError.OutsideDomain
  az := av - (az / (Gen.projections.bipc.N (α := α) : α))
  let phi := Num.asin ((s * (Num.cos z)) + ((c * (Num.sin z)) * (Num.cos az)))
  let mut lam := Num.atan2 (Num.sin az) ((c / (Num.tan z)) - (s * (Num.cos az)))
  if neg = true then
    lam := lam - (Gen.projections.bipc.R110 (α := α) : α)
  else
    lam := (Gen.projections.bipc.LAM_B (α := α) : α) - lam
  return (lam, phi)

@[nospecialize] def Gen.projections.bipc.Bipc.inverse {α : Type} [Num α] (self : Gen.projections.bipc.Bipc) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  let drawn := (x, y)
  if self.noskew = true then
    let saved := x
    x := ((-x) * (Gen.projections.bipc.C_AZC (α := α) : α)) + (y * (Gen.projections.bipc.S_AZC (α := α) : α))
    y := ((-y) * (Gen.projections.bipc.C_AZC (α := α) : α)) - (saved * (Gen.projections.bipc.S_AZC (α := α) : α))
  let near := if x < (0.0 : α) then Gen.projections.bipc.Cone.B else Gen.projections.bipc.Cone.A
  match Gen.projections.bipc.Bipc.checked (α := α) self (Gen.projections.bipc.Cone.unroll (α := α) near x y) drawn with
  | .ok place =>
    return place
  | .error _ =>
    Gen.projections.bipc.Bipc.checked (α := α) self (Gen.projections.bipc.Cone.unroll (α := α) (Gen.projections.bipc.Cone.other (α := α) near) x y) drawn

@[nospecialize] def Gen.projections.bipc.Bipc.toKernel {α : Type} [Num α] (self : Gen.projections.bipc.Bipc) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.bipc.Bipc.forward (α := α) self, inverse := Gen.projections.bipc.Bipc.inverse (α := α) self }
  base

end ProjModel

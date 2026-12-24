-- Written by formal/extract from src/projections/bipc.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.bipc.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "bipc" then (some #["ns"]) else none

def Gen.projections.bipc.AZ_AB {α : Type} [Num α] : α :=
  (0.81650043674686363166 : α)

def Gen.projections.bipc.AZ_BA {α : Type} [Num α] : α :=
  (1.82261843856185925133 : α)

structure Gen.projections.bipc.Bipc where
  noskew : Bool
deriving Inhabited, Repr, DecidableEq

def Gen.projections.bipc.C20 {α : Type} [Num α] : α :=
  (0.93969262078590838411 : α)

def Gen.projections.bipc.C45 {α : Type} [Num α] : α :=
  (0.70710678118654752469 : α)

def Gen.projections.bipc.C_AZC {α : Type} [Num α] : α :=
  (0.69691523038678375519 : α)

def Gen.projections.bipc.EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def Gen.projections.bipc.F {α : Type} [Num α] : α :=
  (1.89724742567461030582 : α)

def Gen.projections.bipc.LAM_B {α : Type} [Num α] : α :=
  (-0.34894976726250681539 : α)

def Gen.projections.bipc.N {α : Type} [Num α] : α :=
  (0.63055844881274687180 : α)

def Gen.projections.bipc.R104 {α : Type} [Num α] : α :=
  (1.81514242207410275904 : α)

def Gen.projections.bipc.R110 {α : Type} [Num α] : α :=
  (1.91986217719376253360 : α)

def Gen.projections.bipc.RHO_C {α : Type} [Num α] : α :=
  (1.20709121521568721927 : α)

def Gen.projections.bipc.S20 {α : Type} [Num α] : α :=
  (-0.34202014332566873287 : α)

def Gen.projections.bipc.S45 {α : Type} [Num α] : α :=
  (0.70710678118654752410 : α)

def Gen.projections.bipc.S_AZC {α : Type} [Num α] : α :=
  (0.71715351331143607555 : α)

def Gen.projections.bipc.T {α : Type} [Num α] : α :=
  (1.27246578267089012270 : α)

def Gen.projections.bipc.ONEEPS {α : Type} [Num α] : α :=
  (1.000000001 : α)

def Gen.projections.bipc.clamp_acos {α : Type} [Num α] (z : α) : (Except Gen.engine.TransformError α) := do
  let mut z := z
  if (Num.abs z) > (1.0 : α) then
    if (Num.abs z) > (Gen.projections.bipc.ONEEPS (α := α) : α) then
      throw Gen.engine.TransformError.OutsideDomain
    z := if z < (0.0 : α) then (-1.0 : α) else (1.0 : α)
    return z
  else
    return Num.acos z

def Gen.projections.bipc.Bipc.forward {α : Type} [Num α] (self : Gen.projections.bipc.Bipc) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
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
  let t'4 ← (Gen.projections.bipc.clamp_acos (α := α)) ((t_pow + (Num.powf al (Gen.projections.bipc.N (α := α) : α))) / (Gen.projections.bipc.T (α := α) : α))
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

def Gen.projections.bipc.Bipc.inverse {α : Type} [Num α] (self : Gen.projections.bipc.Bipc) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  if self.noskew = true then
    let saved := x
    x := ((-x) * (Gen.projections.bipc.C_AZC (α := α) : α)) + (y * (Gen.projections.bipc.S_AZC (α := α) : α))
    y := ((-y) * (Gen.projections.bipc.C_AZC (α := α) : α)) - (saved * (Gen.projections.bipc.S_AZC (α := α) : α))
  let neg := decide (x < (0.0 : α))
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
  let mut guard := (10 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (guard ≠ (0 : Int)) then break
    z := (2.0 : α) * (Num.atan (Num.powf (r / (Gen.projections.bipc.F (α := α) : α)) ((1.0 : α) / (Gen.projections.bipc.N (α := α) : α))))
    let al := Num.acos (((Num.powf (Num.tan ((0.5 : α) * z)) (Gen.projections.bipc.N (α := α) : α)) + (Num.powf (Num.tan ((0.5 : α) * ((Gen.projections.bipc.R104 (α := α) : α) - z))) (Gen.projections.bipc.N (α := α) : α))) / (Gen.projections.bipc.T (α := α) : α))
    if faz < al then
      r := rp * (Num.cos (al + (if neg = true then az else (-az))))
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

def Gen.projections.bipc.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) :=
  if name = "bipc" then (.ok (some (Gen.engine.classic_step (α := α) frame (Gen.projections.bipc.Bipc.forward (α := α) ({ noskew := Gen.engine.Params.flag (α := α) params "ns" } : Gen.projections.bipc.Bipc)) (Gen.projections.bipc.Bipc.inverse (α := α) ({ noskew := Gen.engine.Params.flag (α := α) params "ns" } : Gen.projections.bipc.Bipc))))) else (.ok none)

end ProjModel

-- Written by formal/extract from src/projections/spilhaus.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.spilhaus.s00
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.spilhaus.domain_err {α : Type} [Num α] {T' : Type} [Inhabited T'] (result : (Except Unit T')) : (Except Gen.engine.TransformError T') :=
  Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) result

def Gen.projections.spilhaus.adams_ws2_forward {α : Type} [Num α] (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let spp := Num.tan ((0.5 : α) * phi)
  let t'1 ← ((Gen.projections.spilhaus.domain_err (α := α)) ((Gen.projmath.aasin (α := α)) spp) : (Except Gen.engine.TransformError α))
  let a_lin := (Num.cos t'1) * (Num.sin ((0.5 : α) * lam))
  let sm := decide ((spp + a_lin) < (0.0 : α))
  let sn := decide ((spp - a_lin) < (0.0 : α))
  let t'2 ← ((Gen.projections.spilhaus.domain_err (α := α)) ((Gen.projmath.aacos (α := α)) spp) : (Except Gen.engine.TransformError α))
  let b := t'2
  let t'3 ← ((Gen.projections.spilhaus.domain_err (α := α)) ((Gen.projmath.aacos (α := α)) a_lin) : (Except Gen.engine.TransformError α))
  let a := t'3
  let t'4 ← ((Gen.projections.spilhaus.domain_err (α := α)) ((Gen.projmath.aasin (α := α)) (Num.sqrt ((1.0 : α) + (Num.min (Num.cos (a + b)) (0.0 : α))))) : (Except Gen.engine.TransformError α))
  let mut m := t'4
  if sm = true then
    m := -m
  let t'5 ← ((Gen.projections.spilhaus.domain_err (α := α)) ((Gen.projmath.aasin (α := α)) (Num.sqrt (Num.abs ((1.0 : α) - (Num.max (Num.cos (a - b)) (0.0 : α)))))) : (Except Gen.engine.TransformError α))
  let mut n := t'5
  if sn = true then
    n := -n
  let x := (Gen.projections.spilhaus.ell_int_5 (α := α)) m
  let y := (Gen.projections.spilhaus.ell_int_5 (α := α)) n
  return ((Gen.projections.spilhaus.RSQRT2 (α := α) : α) * (x - y), (Gen.projections.spilhaus.RSQRT2 (α := α) : α) * (x + y))

def Gen.projections.spilhaus.Spilhaus.forward {α : Type} [Num α] (self : (Gen.projections.spilhaus.Spilhaus α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let lam'1 := Gen.projections.spilhaus.Spilhaus.reduced_lon (α := α) self lam
  let phi_c := (Gen.projections.spilhaus.conformal_lat (α := α)) phi self.e
  let cosphi_c := Num.cos phi_c
  let sinphi_c := Num.sin phi_c
  let coslam := Num.cos (lam'1 - self.lambda_0)
  let sinlam := Num.sin (lam'1 - self.lambda_0)
  let t'2 ← ((Gen.projections.spilhaus.domain_err (α := α)) ((Gen.projmath.aasin (α := α)) ((self.sinalpha * sinphi_c) - ((self.cosalpha * cosphi_c) * coslam))) : (Except Gen.engine.TransformError α))
  let phi_a := t'2
  let mut lam_a := self.beta + (Num.atan2 (cosphi_c * sinlam) (((self.sinalpha * cosphi_c) * coslam) + (self.cosalpha * sinphi_c)))
  for _ in [0:Rs.loopFuel] do
    if ¬ (lam_a > (Num.pi : α)) then break
    lam_a := lam_a - ((Num.pi : α) * (2.0 : α))
  for _ in [0:Rs.loopFuel] do
    if ¬ (lam_a < (-(Num.pi : α))) then break
    lam_a := lam_a + ((Num.pi : α) * (2.0 : α))
  let t'3 ← (Gen.projections.spilhaus.adams_ws2_forward (α := α)) lam_a phi_a
  let (xa, ya) := t'3
  let factor := self.conformal_distortion * self.k0
  let x := (-((xa * self.cosrot) + (ya * self.sinrot))) * factor
  let y := (-((xa * (-self.sinrot)) + (ya * self.cosrot))) * factor
  return (x, y)

def Gen.projections.spilhaus.conformal_lat_inverse {α : Type} [Num α] (chi : α) (e : α) : (Except Gen.engine.TransformError α) := do
  if Num.eq e (0.0 : α) then
    return chi
  let t'1 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.sinhpsi2tanphi (α := α)) (Num.tan chi) e)
  let tau := t'1
  return Num.atan tau

end ProjModel

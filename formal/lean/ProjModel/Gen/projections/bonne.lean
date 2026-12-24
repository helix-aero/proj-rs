-- Written by formal/extract from src/projections/bonne.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.bonne

def KEYS {α : Type} [Num α] : (Array String) :=
  #["lat_1"]

structure Bonne (α : Type) where
  phi1 : α
  am1 : α
  m1 : α
  es : α
  meridian : (Option (Gen.projmath.Meridian α))
deriving Inhabited

def EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def Bonne.forward {α : Type} [Num α] (self : (Gen.projections.bonne.Bonne α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let sinphi := Num.sin phi
  let cosphi := Num.cos phi
  let mut t'1 : (α × α) := default
  match self.meridian with
  | .some meridian =>
    let rh := (self.am1 + self.m1) - (Gen.projmath.Meridian.forward (α := α) meridian phi)
    let scale := Num.sqrt ((1.0 : α) - ((self.es * sinphi) * sinphi))
    t'1 := (rh, scale)
  | _ =>
    t'1 := ((self.am1 + self.phi1) - phi, (1.0 : α))
  let (rh, scale) := t'1
  if (Num.abs rh) ≤ (Gen.projections.bonne.EPS10 (α := α) : α) then
    return ((0.0 : α), (0.0 : α))
  let angle := if self.meridian.isSome = true then ((cosphi * lam) / (rh * scale)) else ((lam * cosphi) / rh)
  let y0 := if self.meridian.isSome = true then self.am1 else self.am1
  return (rh * (Num.sin angle), y0 - (rh * (Num.cos angle)))

def Bonne.inverse {α : Type} [Num α] (self : (Gen.projections.bonne.Bonne α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut y := y
  let origin := if self.meridian.isSome = true then self.am1 else self.am1
  y := origin - y
  let rh := Num.copysign (Num.hypot x y) self.phi1
  let mut t'1 : α := default
  match self.meridian with
  | .some meridian =>
    t'1 := Gen.projmath.Meridian.inverse (α := α) meridian ((self.am1 + self.m1) - rh)
  | _ =>
    t'1 := (self.am1 + self.phi1) - rh
  let phi := t'1
  let abs_phi := Num.abs phi
  if self.meridian.isSome = true then
    if abs_phi < (Rs.fracPi2 : α) then
      let sinphi := Num.sin phi
      let lm := (rh * (Num.sqrt ((1.0 : α) - ((self.es * sinphi) * sinphi)))) / (Num.cos phi)
      let lam := if self.phi1 > (0.0 : α) then (lm * (Num.atan2 x y)) else (lm * (Num.atan2 (-x) (-y)))
      return (lam, phi)
    if (abs_phi - (Rs.fracPi2 : α)) ≤ (Gen.projections.bonne.EPS10 (α := α) : α) then
      return ((0.0 : α), phi)
    throw Gen.engine.TransformError.OutsideDomain
  if abs_phi > (Rs.fracPi2 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  if ((Rs.fracPi2 : α) - abs_phi) ≤ (Gen.projections.bonne.EPS10 (α := α) : α) then
    return ((0.0 : α), phi)
  let lm := rh / (Num.cos phi)
  let lam := if self.phi1 > (0.0 : α) then (lm * (Num.atan2 x y)) else (lm * (Num.atan2 (-x) (-y)))
  return (lam, phi)

def build {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_1"
  let phi1 := t'1.getD (0.0 : α)
  if (Num.abs phi1) < (Gen.projections.bonne.EPS10 (α := α) : α) then
    throw (Gen.engine.CreateError.IllegalValue "lat_1")
  let (am1, m1, meridian) := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then (let cot := if ((Num.abs phi1) + (Gen.projections.bonne.EPS10 (α := α) : α)) ≥ (Rs.fracPi2 : α) then (0.0 : α) else ((1.0 : α) / (Num.tan phi1)); (cot, (0.0 : α), none)) else (let meridian := (Gen.projmath.Meridian.new (α := α)) (Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth); let sin1 := Num.sin phi1; let cos1 := Num.cos phi1; let m1 := Gen.projmath.Meridian.forward (α := α) meridian phi1; let am1 := cos1 / ((Num.sqrt ((1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) * sin1) * sin1))) * sin1); (am1, m1, some meridian))
  return Gen.engine.classic_step (α := α) frame (Gen.projections.bonne.Bonne.forward (α := α) ({ phi1 := phi1, am1 := am1, m1 := m1, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth, meridian := meridian } : (Gen.projections.bonne.Bonne α))) (Gen.projections.bonne.Bonne.inverse (α := α) ({ phi1 := phi1, am1 := am1, m1 := m1, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth, meridian := meridian } : (Gen.projections.bonne.Bonne α)))

end Gen.projections.bonne

end ProjModel

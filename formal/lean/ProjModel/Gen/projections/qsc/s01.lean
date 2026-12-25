-- Written by formal/extract from src/projections/qsc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.qsc.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.qsc.Qsc.forward {α : Type} [Num α] (self : (Gen.projections.qsc.Qsc α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let lat := if self.ellipsoidal = true then (Num.atan (self.one_minus_f_sq * (Num.tan phi))) else phi; let (phi_face, theta, area) := Gen.projections.qsc.Qsc.face_angles (α := α) self lat lam; let mu_area := Num.atan (((12.0 : α) / (Num.pi : α)) * ((theta + (Num.acos ((Num.sin theta) * (Num.cos (Rs.fracPi4 : α))))) - (Rs.fracPi2 : α))); let denom := (1.0 : α) - (Num.cos (Num.atan ((1.0 : α) / (Num.cos theta)))); let t := Num.sqrt ((((1.0 : α) - (Num.cos phi_face)) / ((Num.cos mu_area) * (Num.cos mu_area))) / denom); let mu := match area with | Gen.projections.qsc.Area.A0 => mu_area | Gen.projections.qsc.Area.A1 => mu_area + (Rs.fracPi2 : α) | Gen.projections.qsc.Area.A2 => mu_area + (Num.pi : α) | Gen.projections.qsc.Area.A3 => mu_area + (Gen.projections.qsc.PI_HALFPI (α := α) : α); .ok (t * (Num.cos mu), t * (Num.sin mu)))

@[nospecialize] def Gen.projections.qsc.Qsc.inverse {α : Type} [Num α] (self : (Gen.projections.qsc.Qsc α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let nu := Num.atan (Num.sqrt ((x * x) + (y * y)))
  let mut mu := Num.atan2 y x
  let mut t'1 : Gen.projections.qsc.Area := default
  if (x ≥ (0.0 : α)) ∧ (x ≥ (Num.abs y)) then
    t'1 := Gen.projections.qsc.Area.A0
  else
    if (y ≥ (0.0 : α)) ∧ (y ≥ (Num.abs x)) then
      mu := mu - (Rs.fracPi2 : α)
      t'1 := Gen.projections.qsc.Area.A1
    else
      if (x < (0.0 : α)) ∧ ((-x) ≥ (Num.abs y)) then
        mu := if mu < (0.0 : α) then (mu + (Num.pi : α)) else (mu - (Num.pi : α))
        t'1 := Gen.projections.qsc.Area.A2
      else
        mu := mu + (Rs.fracPi2 : α)
        t'1 := Gen.projections.qsc.Area.A3
  let area := t'1
  let t := ((Num.pi : α) / (12.0 : α)) * (Num.tan mu)
  let tantheta := (Num.sin t) / ((Num.cos t) - ((1.0 : α) / (Num.sqrt (2.0 : α))))
  let theta := Num.atan tantheta
  let cosmu := Num.cos mu
  let tannu := Num.tan nu
  let mut cosphi := (1.0 : α) - ((((cosmu * cosmu) * tannu) * tannu) * ((1.0 : α) - (Num.cos (Num.atan ((1.0 : α) / (Num.cos theta))))))
  cosphi := Rs.clampF cosphi (-1.0 : α) (1.0 : α)
  let (lam, phi) := Gen.projections.qsc.Qsc.invert_face (α := α) self cosphi theta area
  let mut phi := phi
  if self.ellipsoidal = true then
    let invert := decide (phi < (0.0 : α))
    let tanphi := Num.tan phi
    let xa := self.b / (Num.sqrt ((tanphi * tanphi) + self.one_minus_f_sq))
    phi := Num.atan ((Num.sqrt ((self.a * self.a) - (xa * xa))) / (self.one_minus_f * xa))
    if invert = true then
      phi := -phi
  return (lam, phi)

@[nospecialize] def Gen.projections.qsc.Qsc.toKernel {α : Type} [Num α] (self : (Gen.projections.qsc.Qsc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.qsc.Qsc.forward (α := α) self, inverse := Gen.projections.qsc.Qsc.inverse (α := α) self }
  base

end ProjModel

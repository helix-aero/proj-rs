-- Written by formal/extract from src/projections/airy.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.airy.KEYS {α : Type} [Num α] : (Array String) :=
  #["no_cut", "lat_b"]

def Gen.projections.airy.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "airy" then (some (Gen.projections.airy.KEYS (α := α) : (Array String))) else none

inductive Gen.projections.airy.Mode where
  | North
  | South
  | Equator
  | Oblique
deriving Inhabited, Repr, DecidableEq
def Gen.projections.airy.Mode.toIdx : Gen.projections.airy.Mode → Int
  | .North => 0
  | .South => 1
  | .Equator => 2
  | .Oblique => 3

structure Gen.projections.airy.Airy (α : Type) where
  mode : Gen.projections.airy.Mode
  sinph0 : α
  cosph0 : α
  p_halfpi : α
  cb : α
  no_cut : Bool
deriving Inhabited

def Gen.projections.airy.EPS {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def Gen.projections.airy.Airy.forward {α : Type} [Num α] (self : (Gen.projections.airy.Airy α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut phi := phi
  let sinlam := Num.sin lam
  let coslam := Num.cos lam
  match self.mode with
  | Gen.projections.airy.Mode.Equator | Gen.projections.airy.Mode.Oblique =>
    let sinphi := Num.sin phi
    let cosphi := Num.cos phi
    let mut cosz := cosphi * coslam
    if (match self.mode with | Gen.projections.airy.Mode.Oblique => true | _ => false) = true then
      cosz := (self.sinph0 * sinphi) + (self.cosph0 * cosz)
    if (¬ (self.no_cut = true)) ∧ (cosz < (-(Gen.projections.airy.EPS (α := α) : α))) then
      throw Gen.engine.TransformError.OutsideDomain
    let s := (1.0 : α) - cosz
    let mut t'2 : α := default
    if (Num.abs s) > (Gen.projections.airy.EPS (α := α) : α) then
      let t := (0.5 : α) * ((1.0 : α) + cosz)
      if Num.eq t (0.0 : α) then
        throw Gen.engine.TransformError.OutsideDomain
      t'2 := ((-(Num.ln t)) / s) - (self.cb / t)
    else
      t'2 := (0.5 : α) - self.cb
    let krho := t'2
    let y := if (match self.mode with | Gen.projections.airy.Mode.Oblique => true | _ => false) = true then (krho * ((self.cosph0 * sinphi) - ((self.sinph0 * cosphi) * coslam))) else (krho * sinphi)
    return ((krho * cosphi) * sinlam, y)
  | Gen.projections.airy.Mode.South | Gen.projections.airy.Mode.North =>
    phi := Num.abs (self.p_halfpi - phi)
    if (¬ (self.no_cut = true)) ∧ ((phi - (Gen.projections.airy.EPS (α := α) : α)) > (Rs.fracPi2 : α)) then
      throw Gen.engine.TransformError.OutsideDomain
    phi := phi * (0.5 : α)
    if phi > (Gen.projections.airy.EPS (α := α) : α) then
      let t := Num.tan phi
      let krho := (-2.0 : α) * (((Num.ln (Num.cos phi)) / t) + (t * self.cb))
      let y := if (match self.mode with | Gen.projections.airy.Mode.North => true | _ => false) = true then ((-krho) * coslam) else (krho * coslam)
      return (krho * sinlam, y)
    else
      return ((0.0 : α), (0.0 : α))

def Gen.projections.airy.Airy.inverse {α : Type} [Num α] (self : (Gen.projections.airy.Airy α)) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .error Gen.engine.TransformError.NoInverse

def Gen.projections.airy.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "airy" then
    return none
  let no_cut := Gen.engine.Params.flag (α := α) params "no_cut"
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_b"
  let beta := (0.5 : α) * ((Rs.fracPi2 : α) - (t'1.getD (0.0 : α)))
  let cb := if (Num.abs beta) < (Gen.projections.airy.EPS (α := α) : α) then (-0.5 : α) else (let cot := (1.0 : α) / (Num.tan beta); (cot * cot) * (Num.ln (Num.cos beta)))
  let (mode, p_halfpi, sinph0, cosph0) := if (Num.abs ((Num.abs frame.phi0) - (Rs.fracPi2 : α))) < (Gen.projections.airy.EPS (α := α) : α) then (if frame.phi0 < (0.0 : α) then (Gen.projections.airy.Mode.South, -(Rs.fracPi2 : α), (0.0 : α), (0.0 : α)) else (Gen.projections.airy.Mode.North, (Rs.fracPi2 : α), (0.0 : α), (0.0 : α))) else (if (Num.abs frame.phi0) < (Gen.projections.airy.EPS (α := α) : α) then (Gen.projections.airy.Mode.Equator, (0.0 : α), (0.0 : α), (0.0 : α)) else (Gen.projections.airy.Mode.Oblique, (0.0 : α), Num.sin frame.phi0, Num.cos frame.phi0))
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.airy.Airy.forward (α := α) ({ mode := mode, sinph0 := sinph0, cosph0 := cosph0, p_halfpi := p_halfpi, cb := cb, no_cut := no_cut } : (Gen.projections.airy.Airy α))) (Gen.projections.airy.Airy.inverse (α := α) ({ mode := mode, sinph0 := sinph0, cosph0 := cosph0, p_halfpi := p_halfpi, cb := cb, no_cut := no_cut } : (Gen.projections.airy.Airy α))))

end ProjModel

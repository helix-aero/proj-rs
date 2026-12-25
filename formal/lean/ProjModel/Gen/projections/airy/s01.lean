-- Written by formal/extract from src/projections/airy.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.airy.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.airy.Airy.forward {α : Type} [Num α] (self : (Gen.projections.airy.Airy α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) := do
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

@[nospecialize] def Gen.projections.airy.Airy.inverse {α : Type} [Num α] (self : (Gen.projections.airy.Airy α)) (u_x : α) (u_y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .error Gen.engine.TransformError.NoInverse

@[nospecialize] def Gen.projections.airy.Airy.toKernel {α : Type} [Num α] (self : (Gen.projections.airy.Airy α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.airy.Airy.forward (α := α) self, inverse := Gen.projections.airy.Airy.inverse (α := α) self }
  base

end ProjModel

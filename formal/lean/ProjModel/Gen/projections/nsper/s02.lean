-- Written by formal/extract from src/projections/nsper.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.nsper.s00
import ProjModel.Gen.projections.nsper.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.nsper.finish {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (height : α) (tilt : Bool) (cg : α) (sg : α) (cw : α) (sw : α) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let pn1 := height / (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth)
  if (pn1 ≤ (0.0 : α)) ∨ (pn1 > (1.0e10 : α)) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for h")
  let mode := if (Num.abs ((Num.abs frame.phi0) - (Rs.fracPi2 : α))) < (Gen.projections.nsper.EPS10 (α := α) : α) then (if frame.phi0 < (0.0 : α) then Gen.projections.nsper.Mode.South else Gen.projections.nsper.Mode.North) else (if (Num.abs frame.phi0) < (Gen.projections.nsper.EPS10 (α := α) : α) then Gen.projections.nsper.Mode.Equator else Gen.projections.nsper.Mode.Oblique)
  let (sinph0, cosph0) := if mode = Gen.projections.nsper.Mode.Oblique then (Num.sin frame.phi0, Num.cos frame.phi0) else ((0.0 : α), (0.0 : α))
  let p := (1.0 : α) + pn1
  return (Gen.engine.classic_step (α := α)) frame (Gen.projections.nsper.NsPer.toKernel (α := α) ({ mode := mode, sinph0 := sinph0, cosph0 := cosph0, phi0 := frame.phi0, p := p, rp := (1.0 : α) / p, pn1 := pn1, pfact := (p + (1.0 : α)) / pn1, h := (1.0 : α) / pn1, cg := cg, sg := sg, sw := sw, cw := cw, tilt := tilt } : (Gen.projections.nsper.NsPer α)))

@[nospecialize] def Gen.projections.nsper.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  match name with
  | "nsper" =>
    let t'2 ← Gen.engine.Params.number (α := α) params "h"
    let height := t'2.getD (0.0 : α)
    let t'3 ← (Gen.projections.nsper.finish (α := α)) frame height false (1.0 : α) (0.0 : α) (1.0 : α) (0.0 : α)
    return some t'3
  | "tpers" =>
    let t'5 ← Gen.engine.Params.number (α := α) params "h"
    let height := t'5.getD (0.0 : α)
    let t'6 ← Gen.engine.Params.radians (α := α) params "tilt"
    let omega := t'6.getD (0.0 : α)
    let t'7 ← Gen.engine.Params.radians (α := α) params "azi"
    let gamma := t'7.getD (0.0 : α)
    let t'8 ← (Gen.projections.nsper.finish (α := α)) frame height true (Num.cos gamma) (Num.sin gamma) (Num.cos omega) (Num.sin omega)
    return some t'8
  | _ =>
    return none

end ProjModel

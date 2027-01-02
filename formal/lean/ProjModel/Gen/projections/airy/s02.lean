-- Written by formal/extract from src/projections/airy.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.airy.s00
import ProjModel.Gen.projections.airy.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.airy.Airy.toKernel {α : Type} [Num α] (self : (Gen.projections.airy.Airy α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.airy.Airy.forward (α := α) self, inverse := Gen.projections.airy.Airy.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.airy.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "airy" then
    return none
  let t'1 ← Gen.engine.Params.switch (α := α) params "no_cut"
  let no_cut := t'1
  let t'2 ← Gen.engine.Params.radians (α := α) params "lat_b"
  let beta := (0.5 : α) * ((Rs.fracPi2 : α) - (t'2.getD (0.0 : α)))
  let cb := if (Num.abs beta) < (Gen.projections.airy.EPS (α := α) : α) then (-0.5 : α) else (let cot := (1.0 : α) / (Num.tan beta); (cot * cot) * (Num.ln (Num.cos beta)))
  let (mode, p_halfpi, sinph0, cosph0) := if (Num.abs ((Num.abs frame.phi0) - (Rs.fracPi2 : α))) < (Gen.projections.airy.EPS (α := α) : α) then (if frame.phi0 < (0.0 : α) then (Gen.projections.airy.Mode.South, -(Rs.fracPi2 : α), (0.0 : α), (0.0 : α)) else (Gen.projections.airy.Mode.North, (Rs.fracPi2 : α), (0.0 : α), (0.0 : α))) else (if (Num.abs frame.phi0) < (Gen.projections.airy.EPS (α := α) : α) then (Gen.projections.airy.Mode.Equator, (0.0 : α), (0.0 : α), (0.0 : α)) else (Gen.projections.airy.Mode.Oblique, (0.0 : α), Num.sin frame.phi0, Num.cos frame.phi0))
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.airy.Airy.toKernel (α := α) ({ mode := mode, sinph0 := sinph0, cosph0 := cosph0, p_halfpi := p_halfpi, cb := cb, no_cut := no_cut } : (Gen.projections.airy.Airy α))))

end ProjModel

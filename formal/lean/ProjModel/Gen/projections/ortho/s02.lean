-- Written by formal/extract from src/projections/ortho.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.ortho.s00
import ProjModel.Gen.projections.ortho.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.ortho.Ortho.toKernel {α : Type} [Num α] (self : (Gen.projections.ortho.Ortho α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.ortho.Ortho.forward (α := α) self, inverse := Gen.projections.ortho.Ortho.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.ortho.build {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let phi0 := frame.phi0
  let sinph0 := Num.sin phi0
  let cosph0 := Num.cos phi0
  let mode := if (Num.abs ((Num.abs phi0) - (Rs.fracPi2 : α))) ≤ (Gen.projections.ortho.EPS10 (α := α) : α) then (if phi0 < (0.0 : α) then Gen.projections.ortho.Mode.South else Gen.projections.ortho.Mode.North) else (if (Num.abs phi0) > (Gen.projections.ortho.EPS10 (α := α) : α) then Gen.projections.ortho.Mode.Oblique else Gen.projections.ortho.Mode.Equator)
  let ellips := decide ((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) > (0.0 : α))
  let nu0 := if ellips = true then ((1.0 : α) / (Num.sqrt ((1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) * sinph0) * sinph0)))) else (1.0 : α)
  let t'1 ← Gen.engine.Params.radians (α := α) params "alpha"
  let alpha := t'1.getD (0.0 : α)
  return (Gen.engine.classic_step (α := α)) frame (Gen.projections.ortho.Ortho.toKernel (α := α) ({ mode := mode, sinph0 := sinph0, cosph0 := cosph0, phi0 := phi0, k0 := frame.k0, sinalpha := Num.sin alpha, cosalpha := Num.cos alpha, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth, one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth, nu0 := nu0, y_shift := (((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) * nu0) * sinph0) * cosph0, y_scale := (1.0 : α) / (Num.sqrt ((1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) * cosph0) * cosph0))), ellips := ellips } : (Gen.projections.ortho.Ortho α)))

end ProjModel

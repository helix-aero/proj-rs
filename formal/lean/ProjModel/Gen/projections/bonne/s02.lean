-- Written by formal/extract from src/projections/bonne.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.bonne.s00
import ProjModel.Gen.projections.bonne.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.bonne.Bonne.toKernel {α : Type} [Num α] (self : (Gen.projections.bonne.Bonne α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.bonne.Bonne.forward (α := α) self, inverse := Gen.projections.bonne.Bonne.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.bonne.build {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_1"
  let phi1 := t'1.getD (0.0 : α)
  if (Num.abs phi1) < (Gen.projections.bonne.EPS10 (α := α) : α) then
    throw (Gen.engine.CreateError.IllegalValue "lat_1")
  let (am1, m1, meridian) := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then (let cot := if ((Num.abs phi1) + (Gen.projections.bonne.EPS10 (α := α) : α)) ≥ (Rs.fracPi2 : α) then (0.0 : α) else ((1.0 : α) / (Num.tan phi1)); (cot, (0.0 : α), none)) else (let meridian := (Gen.projmath.Meridian.new (α := α)) (Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth); let sin1 := Num.sin phi1; let cos1 := Num.cos phi1; let m1 := Gen.projmath.Meridian.forward (α := α) meridian phi1; let am1 := cos1 / ((Num.sqrt ((1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) * sin1) * sin1))) * sin1); (am1, m1, some meridian))
  return (Gen.engine.classic_step (α := α)) frame (Gen.projections.bonne.Bonne.toKernel (α := α) ({ phi1 := phi1, am1 := am1, m1 := m1, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth, meridian := meridian } : (Gen.projections.bonne.Bonne α)))

end ProjModel

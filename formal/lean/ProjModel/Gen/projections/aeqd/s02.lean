-- Written by formal/extract from src/projections/aeqd.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.geodesic.s00
import ProjModel.Gen.projections.aeqd.s00
import ProjModel.Gen.projections.aeqd.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.aeqd.Aeqd.toKernel {α : Type} [Num α] (self : (Gen.projections.aeqd.Aeqd α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.aeqd.Aeqd.forward (α := α) self, inverse := Gen.projections.aeqd.Aeqd.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.aeqd.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "aeqd" then
    return none
  let (mode, sinph0, cosph0) := if (Num.abs ((Num.abs frame.phi0) - (Rs.fracPi2 : α))) < (Gen.projections.aeqd.EPS10 (α := α) : α) then (if frame.phi0 < (0.0 : α) then (Gen.projections.aeqd.Mode.South, (-1.0 : α), (0.0 : α)) else (Gen.projections.aeqd.Mode.North, (1.0 : α), (0.0 : α))) else (if (Num.abs frame.phi0) < (Gen.projections.aeqd.EPS10 (α := α) : α) then (Gen.projections.aeqd.Mode.Equator, (0.0 : α), (1.0 : α)) else (Gen.projections.aeqd.Mode.Oblique, Num.sin frame.phi0, Num.cos frame.phi0))
  let t'1 ← Gen.engine.Params.switch (α := α) params "guam"
  let guam := t'1 && (decide (¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α)))
  let geodesic := if ((¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α)) ∧ (¬ (guam = true))) ∧ ((match mode with | Gen.projections.aeqd.Mode.Equator | Gen.projections.aeqd.Mode.Oblique => true | _ => false) = true) then (some ((Gen.geodesic.Geodesic.unit (α := α)) (Gen.ellipsoid.Ellipsoid.flattening (α := α) frame.earth))) else none
  let meridian := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then none else (some ((Gen.projmath.Meridian.new (α := α)) (Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth)))
  let m1 := (Option.map (fun (m : (Gen.projmath.Meridian α)) => Gen.projmath.Meridian.forward (α := α) m frame.phi0) meridian).getD (0.0 : α)
  let mp := match (meridian, mode) with | (some m, Gen.projections.aeqd.Mode.North) => Gen.projmath.Meridian.forward (α := α) m (Rs.fracPi2 : α) | (some m, Gen.projections.aeqd.Mode.South) => Gen.projmath.Meridian.forward (α := α) m (-(Rs.fracPi2 : α)) | _ => (0.0 : α)
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.aeqd.Aeqd.toKernel (α := α) ({ mode := mode, sinph0 := sinph0, cosph0 := cosph0, phi0 := frame.phi0, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth, e := Gen.ellipsoid.Ellipsoid.e' (α := α) frame.earth, mp := mp, m1 := m1, meridian := meridian, geodesic := geodesic, guam := guam } : (Gen.projections.aeqd.Aeqd α))))

end ProjModel

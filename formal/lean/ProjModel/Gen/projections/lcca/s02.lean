-- Written by formal/extract from src/projections/lcca.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.lcca.s00
import ProjModel.Gen.projections.lcca.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.lcca.Lcca.toKernel {α : Type} [Num α] (self : (Gen.projections.lcca.Lcca α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.lcca.Lcca.forward (α := α) self, inverse := Gen.projections.lcca.Lcca.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.lcca.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "lcca" then
    return none
  if Num.eq frame.phi0 (0.0 : α) then
    throw (Gen.engine.CreateError.IllegalValue "lat_0")
  let meridian := (Gen.projmath.Meridian.new (α := α)) (Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth)
  let cone := Num.sin frame.phi0
  let m0 := Gen.projmath.Meridian.forward (α := α) meridian frame.phi0
  let s2 := cone * cone
  let mut radius := (1.0 : α) / ((1.0 : α) - ((Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) * s2))
  let n0 := Num.sqrt radius
  radius := radius * ((Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth) * n0)
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.lcca.Lcca.toKernel (α := α) ({ meridian := meridian, r0 := n0 / (Num.tan frame.phi0), cone := cone, m0 := m0, c_coeff := (1.0 : α) / (((6.0 : α) * radius) * n0), k0 := frame.k0 } : (Gen.projections.lcca.Lcca α))))

end ProjModel

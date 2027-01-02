-- Written by formal/extract from src/projections/cass.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.cass.s00
import ProjModel.Gen.projections.cass.s01
import ProjModel.Gen.projections.generic_inverse.s01
import ProjModel.Gen.projections.globe.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.cass.Cass.inverse {α : Type} [Num α] (self : (Gen.projections.cass.Cass α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let some meridian := self.meridian
    | let dd := y + self.phi0
      let phi := Num.asin ((Num.sin dd) * (Num.cos x))
      let lam := Num.atan2 (Num.tan x) (Num.cos dd)
      return (lam, phi)
  let phi1 := Gen.projmath.Meridian.inverse (α := α) meridian (self.m0 + y)
  let tanphi1 := Num.tan phi1
  let t1 := tanphi1 * tanphi1
  let sinphi1 := Num.sin phi1
  let nu1_square := (1.0 : α) / ((1.0 : α) - ((self.es * sinphi1) * sinphi1))
  let nu1 := Num.sqrt nu1_square
  let rho1 := (nu1_square * ((1.0 : α) - self.es)) * nu1
  let d := x / nu1
  let d2 := d * d
  let phi := phi1 - ((((nu1 * tanphi1) / rho1) * d2) * ((0.5 : α) - ((((1.0 : α) + ((3.0 : α) * t1)) * d2) * (Gen.projections.cass.C3 (α := α) : α))))
  let lam := (d * ((1.0 : α) + ((t1 * d2) * ((-(Gen.projections.cass.C4 (α := α) : α)) + ((((1.0 : α) + ((3.0 : α) * t1)) * d2) * (Gen.projections.cass.C5 (α := α) : α)))))) / (Num.cos phi1)
  let t'4 ← (Gen.projections.generic_inverse.generic_inverse_2d (α := α)) x y lam phi (1.0e-12 : α) (fun (lam'2 : α) (phi'3 : α) => .ok (Gen.projections.cass.Cass.forward_ellipsoid (α := α) self lam'2 phi'3))
  let (lam'5, phi'6) := t'4
  (Gen.projections.globe.on_globe (α := α)) lam'5 phi'6

@[nospecialize] def Gen.projections.cass.Cass.toKernel {α : Type} [Num α] (self : (Gen.projections.cass.Cass α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.cass.Cass.forward (α := α) self, inverse := Gen.projections.cass.Cass.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.cass.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "cass" then
    return none
  let meridian := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then none else (let meridian := (Gen.projmath.Meridian.new (α := α)) (Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth); some meridian)
  let m0 := (Option.map (fun (meridian'1 : (Gen.projmath.Meridian α)) => Gen.projmath.Meridian.forward (α := α) meridian'1 frame.phi0) meridian).getD (0.0 : α)
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.cass.Cass.toKernel (α := α) ({ phi0 := frame.phi0, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth, m0 := m0, meridian := meridian, hyperbolic := Gen.engine.Params.flag (α := α) params "hyperbolic" } : (Gen.projections.cass.Cass α))))

end ProjModel

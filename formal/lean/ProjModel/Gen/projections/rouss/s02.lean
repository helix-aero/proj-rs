-- Written by formal/extract from src/projections/rouss.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.globe.s01
import ProjModel.Gen.projections.rouss.s00
import ProjModel.Gen.projections.rouss.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.rouss.Rouss.inverse {α : Type} [Num α] (self : (Gen.projections.rouss.Rouss α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let x'1 := x / self.k0
  let y'2 := y / self.k0
  let x2 := x'1 * x'1
  let y2 := y'2 * y'2
  let al := x'1 * ((((1.0 : α) - (self.c1 * y2)) + (x2 * ((((self.c2 + (self.c3 * y'2)) - (self.c4 * x2)) + (self.c5 * y2)) - ((self.c7 * x2) * y'2)))) + (y2 * ((self.c6 * y2) - ((self.c8 * x2) * y'2))))
  let s := (self.s0 + (y'2 * ((1.0 : α) + (y2 * ((-self.d2) + (self.d8 * y2)))))) + (x2 * (((-self.d1) + (y'2 * ((-self.d3) + (y'2 * ((-self.d5) + (y'2 * ((-self.d7) + (y'2 * self.d11)))))))) + (x2 * ((self.d4 + (y'2 * (self.d6 + (y'2 * self.d10)))) - (x2 * self.d9)))))
  let t'3 ← Gen.projections.rouss.Mdist.inverse (α := α) self.meridian s
  let phi := t'3
  let sin_phi := Num.sin phi
  let lam := (al * (Num.sqrt ((1.0 : α) - ((self.es * sin_phi) * sin_phi)))) / (Num.cos phi)
  (Gen.projections.globe.on_globe (α := α)) lam phi

@[nospecialize] def Gen.projections.rouss.Rouss.toKernel {α : Type} [Num α] (self : (Gen.projections.rouss.Rouss α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.rouss.Rouss.forward (α := α) self, inverse := Gen.projections.rouss.Rouss.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.rouss.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "rouss" then
    return none
  let es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth
  let meridian := (Gen.projections.rouss.Mdist.new (α := α)) es
  let sin0 := Num.sin frame.phi0
  let s0 := Gen.projections.rouss.Mdist.forward (α := α) meridian frame.phi0
  let es2 := (es * sin0) * sin0
  let t := (1.0 : α) - es2
  let n0 := (1.0 : α) / (Num.sqrt t)
  let r2 := (t * t) / (Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth)
  let r4 := r2 * r2
  let tan0 := Num.tan frame.phi0
  let t2 := tan0 * tan0
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.rouss.Rouss.toKernel (α := α) ({ s0 := s0, a1 := r2 / (4.0 : α), a2 := (r2 * ((((2.0 : α) * t2) - (1.0 : α)) - ((2.0 : α) * es2))) / (12.0 : α), a3 := ((r2 * tan0) * ((1.0 : α) + ((4.0 : α) * t2))) / ((12.0 : α) * n0), a4 := r4 / (24.0 : α), a5 := (r4 * ((-1.0 : α) + (t2 * ((11.0 : α) + ((12.0 : α) * t2))))) / (24.0 : α), a6 := (r4 * ((-2.0 : α) + (t2 * ((11.0 : α) - ((2.0 : α) * t2))))) / (240.0 : α), b1 := tan0 / ((2.0 : α) * n0), b2 := r2 / (12.0 : α), b3 := (r2 * (((1.0 : α) + ((2.0 : α) * t2)) - ((2.0 : α) * es2))) / (4.0 : α), b4 := ((r2 * tan0) * ((2.0 : α) - t2)) / ((24.0 : α) * n0), b5 := ((r2 * tan0) * ((5.0 : α) + ((4.0 : α) * t2))) / ((8.0 : α) * n0), b6 := (r4 * ((-2.0 : α) + (t2 * ((-5.0 : α) + ((6.0 : α) * t2))))) / (48.0 : α), b7 := (r4 * ((5.0 : α) + (t2 * ((19.0 : α) + ((12.0 : α) * t2))))) / (24.0 : α), b8 := r4 / (120.0 : α), c1 := r2 / (4.0 : α), c2 := (r2 * ((((2.0 : α) * t2) - (1.0 : α)) - ((2.0 : α) * es2))) / (12.0 : α), c3 := ((r2 * tan0) * ((1.0 : α) + t2)) / ((3.0 : α) * n0), c4 := (r4 * ((-3.0 : α) + (t2 * ((34.0 : α) + ((22.0 : α) * t2))))) / (240.0 : α), c5 := (r4 * ((4.0 : α) + (t2 * ((13.0 : α) + ((12.0 : α) * t2))))) / (24.0 : α), c6 := r4 / (16.0 : α), c7 := ((r4 * tan0) * ((11.0 : α) + (t2 * ((33.0 : α) + (t2 * (16.0 : α)))))) / ((48.0 : α) * n0), c8 := ((r4 * tan0) * ((1.0 : α) + (t2 * (4.0 : α)))) / ((36.0 : α) * n0), d1 := tan0 / ((2.0 : α) * n0), d2 := r2 / (12.0 : α), d3 := (r2 * ((((2.0 : α) * t2) + (1.0 : α)) - ((2.0 : α) * es2))) / (4.0 : α), d4 := ((r2 * tan0) * ((1.0 : α) + t2)) / ((8.0 : α) * n0), d5 := ((r2 * tan0) * ((1.0 : α) + (t2 * (2.0 : α)))) / ((4.0 : α) * n0), d6 := (r4 * ((1.0 : α) + (t2 * ((6.0 : α) + (t2 * (6.0 : α)))))) / (16.0 : α), d7 := ((r4 * t2) * ((3.0 : α) + (t2 * (4.0 : α)))) / (8.0 : α), d8 := r4 / (80.0 : α), d9 := ((r4 * tan0) * ((-21.0 : α) + (t2 * ((178.0 : α) - (t2 * (26.0 : α)))))) / (720.0 : α), d10 := ((r4 * tan0) * ((29.0 : α) + (t2 * ((86.0 : α) + (t2 * (48.0 : α)))))) / ((96.0 : α) * n0), d11 := ((r4 * tan0) * ((37.0 : α) + (t2 * (44.0 : α)))) / ((96.0 : α) * n0), es := es, k0 := frame.k0, meridian := meridian } : (Gen.projections.rouss.Rouss α))))

end ProjModel

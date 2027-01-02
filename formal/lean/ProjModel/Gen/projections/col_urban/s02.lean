-- Written by formal/extract from src/projections/col_urban.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.col_urban.s00
import ProjModel.Gen.projections.col_urban.s01
import ProjModel.Gen.projections.globe.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.col_urban.Urban.inverse {α : Type} [Num α] (self : (Gen.projections.col_urban.Urban α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let ratio := x / self.c_coeff; let phi := (self.phi0 + (y / self.d_coeff)) - ((self.b_coeff * ratio) * ratio); let sinphi := Num.sin phi; let lam := x / ((self.c_coeff * ((Gen.projections.col_urban.nu (α := α)) self.es sinphi)) * (Num.cos phi)); (Gen.projections.globe.on_globe (α := α)) lam phi)

@[nospecialize] def Gen.projections.col_urban.Urban.toKernel {α : Type} [Num α] (self : (Gen.projections.col_urban.Urban α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.col_urban.Urban.forward (α := α) self, inverse := Gen.projections.col_urban.Urban.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.col_urban.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "col_urban" then
    return none
  let es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth
  let phi0 := frame.phi0
  let t'1 ← Gen.engine.Params.number (α := α) params "h_0"
  let h0 := (t'1.getD (0.0 : α)) / (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth)
  let sinphi0 := Num.sin phi0
  let nu0 := (Gen.projections.col_urban.nu (α := α)) es sinphi0
  let rho0 := (Gen.projections.col_urban.rho (α := α)) es sinphi0
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.col_urban.Urban.toKernel (α := α) ({ phi0 := phi0, h0 := h0, rho0 := rho0, a_coeff := (1.0 : α) + (h0 / nu0), b_coeff := (Num.tan phi0) / (((2.0 : α) * rho0) * nu0), c_coeff := (1.0 : α) + h0, d_coeff := rho0 * ((1.0 : α) + (h0 / ((1.0 : α) - es))), es := es } : (Gen.projections.col_urban.Urban α))))

end ProjModel

-- Written by formal/extract from src/projections/col_urban.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.col_urban.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.col_urban.Urban.forward {α : Type} [Num α] (self : (Gen.projections.col_urban.Urban α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let sinphi := Num.sin phi; let scaled := (lam * ((Gen.projections.col_urban.nu (α := α)) self.es sinphi)) * (Num.cos phi); let sin_mid := Num.sin ((0.5 : α) * (phi + self.phi0)); let radius := (Gen.projections.col_urban.rho (α := α)) self.es sin_mid; let height := (1.0 : α) + (self.h0 / radius); .ok (self.a_coeff * scaled, (height * self.rho0) * ((phi - self.phi0) + ((self.b_coeff * scaled) * scaled))))

@[nospecialize] def Gen.projections.col_urban.Urban.inverse {α : Type} [Num α] (self : (Gen.projections.col_urban.Urban α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let ratio := x / self.c_coeff; let phi := (self.phi0 + (y / self.d_coeff)) - ((self.b_coeff * ratio) * ratio); let sinphi := Num.sin phi; let lam := x / ((self.c_coeff * ((Gen.projections.col_urban.nu (α := α)) self.es sinphi)) * (Num.cos phi)); .ok (lam, phi))

@[nospecialize] def Gen.projections.col_urban.Urban.toKernel {α : Type} [Num α] (self : (Gen.projections.col_urban.Urban α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.col_urban.Urban.forward (α := α) self, inverse := Gen.projections.col_urban.Urban.inverse (α := α) self }
  base

end ProjModel

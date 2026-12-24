-- Written by formal/extract from src/projections/col_urban.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.col_urban.extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "col_urban" then (some #["h_0"]) else none

structure Gen.projections.col_urban.Urban (α : Type) where
  phi0 : α
  h0 : α
  rho0 : α
  a_coeff : α
  b_coeff : α
  c_coeff : α
  d_coeff : α
  es : α
deriving Inhabited

def Gen.projections.col_urban.nu {α : Type} [Num α] (es : α) (sinphi : α) : α :=
  (1.0 : α) / (Num.sqrt ((1.0 : α) - ((es * sinphi) * sinphi)))

def Gen.projections.col_urban.rho {α : Type} [Num α] (es : α) (sinphi : α) : α :=
  ((1.0 : α) - es) / (Num.powf ((1.0 : α) - ((es * sinphi) * sinphi)) (1.5 : α))

def Gen.projections.col_urban.Urban.forward {α : Type} [Num α] (self : (Gen.projections.col_urban.Urban α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let sinphi := Num.sin phi; let scaled := (lam * ((Gen.projections.col_urban.nu (α := α)) self.es sinphi)) * (Num.cos phi); let sin_mid := Num.sin ((0.5 : α) * (phi + self.phi0)); let radius := (Gen.projections.col_urban.rho (α := α)) self.es sin_mid; let height := (1.0 : α) + (self.h0 / radius); .ok (self.a_coeff * scaled, (height * self.rho0) * ((phi - self.phi0) + ((self.b_coeff * scaled) * scaled))))

def Gen.projections.col_urban.Urban.inverse {α : Type} [Num α] (self : (Gen.projections.col_urban.Urban α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let ratio := x / self.c_coeff; let phi := (self.phi0 + (y / self.d_coeff)) - ((self.b_coeff * ratio) * ratio); let sinphi := Num.sin phi; let lam := x / ((self.c_coeff * ((Gen.projections.col_urban.nu (α := α)) self.es sinphi)) * (Num.cos phi)); .ok (lam, phi))

def Gen.projections.col_urban.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "col_urban" then
    return none
  let es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth
  let phi0 := frame.phi0
  let t'1 ← Gen.engine.Params.number (α := α) params "h_0"
  let h0 := (t'1.getD (0.0 : α)) / (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth)
  let sinphi0 := Num.sin phi0
  let nu0 := (Gen.projections.col_urban.nu (α := α)) es sinphi0
  let rho0 := (Gen.projections.col_urban.rho (α := α)) es sinphi0
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.col_urban.Urban.forward (α := α) ({ phi0 := phi0, h0 := h0, rho0 := rho0, a_coeff := (1.0 : α) + (h0 / nu0), b_coeff := (Num.tan phi0) / (((2.0 : α) * rho0) * nu0), c_coeff := (1.0 : α) + h0, d_coeff := rho0 * ((1.0 : α) + (h0 / ((1.0 : α) - es))), es := es } : (Gen.projections.col_urban.Urban α))) (Gen.projections.col_urban.Urban.inverse (α := α) ({ phi0 := phi0, h0 := h0, rho0 := rho0, a_coeff := (1.0 : α) + (h0 / nu0), b_coeff := (Num.tan phi0) / (((2.0 : α) * rho0) * nu0), c_coeff := (1.0 : α) + h0, d_coeff := rho0 * ((1.0 : α) + (h0 / ((1.0 : α) - es))), es := es } : (Gen.projections.col_urban.Urban α))))

end ProjModel

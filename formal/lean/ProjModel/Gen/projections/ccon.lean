-- Written by formal/extract from src/projections/ccon.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.engine

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.ccon

def extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "ccon" then (some #["lat_1"]) else none

structure Ccon (α : Type) where
  phi1 : α
  cot_phi1 : α
  sin_phi1 : α
deriving Inhabited

def Ccon.forward {α : Type} [Num α] (self : (Gen.projections.ccon.Ccon α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let radius := self.cot_phi1 - (Num.tan (phi - self.phi1)); let angle := lam * self.sin_phi1; .ok (radius * (Num.sin angle), self.cot_phi1 - (radius * (Num.cos angle))))

def Ccon.inverse {α : Type} [Num α] (self : (Gen.projections.ccon.Ccon α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let y := self.cot_phi1 - y; let phi := self.phi1 - (Num.atan ((Num.hypot x y) - self.cot_phi1)); let lam := (Num.atan2 x y) / self.sin_phi1; .ok (lam, phi))

def EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

def build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "ccon" then
    return none
  let t'1 ← Gen.engine.Params.radians (α := α) params "lat_1"
  let phi1 := t'1.getD (0.0 : α)
  if (Num.abs phi1) < (Gen.projections.ccon.EPS10 (α := α) : α) then
    throw (Gen.engine.CreateError.IllegalValue "lat_1")
  let sin_phi1 := Num.sin phi1
  return some (Gen.engine.classic_step (α := α) frame (Gen.projections.ccon.Ccon.forward (α := α) ({ phi1 := phi1, cot_phi1 := (Num.cos phi1) / sin_phi1, sin_phi1 := sin_phi1 } : (Gen.projections.ccon.Ccon α))) (Gen.projections.ccon.Ccon.inverse (α := α) ({ phi1 := phi1, cot_phi1 := (Num.cos phi1) / sin_phi1, sin_phi1 := sin_phi1 } : (Gen.projections.ccon.Ccon α))))

end Gen.projections.ccon

end ProjModel

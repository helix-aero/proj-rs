-- Written by formal/extract from src/projections/sphere3.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.globe.s01
import ProjModel.Gen.projections.sphere3.s00
import ProjModel.Gen.projections.sphere3.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.sphere3.Aitoff.inverse {α : Type} [Num α] (self : (Gen.projections.sphere3.Aitoff α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  if ¬ (self.wintri = true) then
    let half_x := (0.5 : α) * x
    let alpha := Num.hypot half_x y
    let sin_alpha := Num.sin alpha
    if (alpha > (Num.pi : α)) ∨ (sin_alpha < (0.0 : α)) then
      throw Gen.engine.TransformError.OutsideDomain
    let phi := if Num.eq alpha (0.0 : α) then y else (Num.asin ((y / alpha) * sin_alpha))
    let lam := (2.0 : α) * (Num.atan2 (half_x * sin_alpha) (alpha * (Num.cos alpha)))
    return (lam, phi)
  if ((Num.abs x) < (Gen.projections.sphere3.EPSILON (α := α) : α)) ∧ ((Num.abs y) < (Gen.projections.sphere3.EPSILON (α := α) : α)) then
    return ((0.0 : α), (0.0 : α))
  let cosphi1 := self.cosphi1
  let mut phi := y
  let mut lam := x
  for u_round in Rs.rangeI (0 : Int) (21 : Int) do
    let t'1 ← (Gen.projections.sphere3.wintri_newton (α := α)) cosphi1 x y lam phi
    (lam, phi) := t'1
    if phi > (Rs.fracPi2 : α) then
      phi := phi - ((2.0 : α) * (phi - (Rs.fracPi2 : α)))
    if phi < (-(Rs.fracPi2 : α)) then
      phi := phi - ((2.0 : α) * (phi + (Rs.fracPi2 : α)))
    let (px, py) := (Gen.projections.sphere3.aitoff_forward (α := α)) lam phi
    let px'2 := (px + (lam * cosphi1)) * (0.5 : α)
    let py'3 := (py + phi) * (0.5 : α)
    if ((Num.abs (x - px'2)) ≤ (Gen.projections.sphere3.EPSILON (α := α) : α)) ∧ ((Num.abs (y - py'3)) ≤ (Gen.projections.sphere3.EPSILON (α := α) : α)) then
      break
  (Gen.projections.globe.on_globe (α := α)) lam phi

@[nospecialize] def Gen.projections.sphere3.Aitoff.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere3.Aitoff α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere3.Aitoff.forward (α := α) self, inverse := Gen.projections.sphere3.Aitoff.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere3.Sconic.inverse {α : Type} [Num α] (self : (Gen.projections.sphere3.Sconic α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut x := x
  let mut y := y
  y := self.rho_0 - y
  let mut rho := Num.hypot x y
  if self.n < (0.0 : α) then
    rho := -rho
    x := -x
    y := -y
  let lam := (Num.atan2 x y) / self.n
  let mut t'1 : α := default
  match self.kind with
  | Gen.projections.sphere3.ConicKind.Pconic =>
    t'1 := (Num.atan (self.c1 - (rho / self.c2))) + self.sig
  | Gen.projections.sphere3.ConicKind.Murd2 =>
    t'1 := self.sig - (Num.atan (rho - self.rho_c))
  | Gen.projections.sphere3.ConicKind.Tissot =>
    let sine := (0.5 : α) * (self.rho_c - ((self.n * rho) * rho))
    let t'5 ← Except.mapError (fun (() : Unit) => Gen.engine.TransformError.OutsideDomain) ((Gen.projmath.aasin (α := α)) sine)
    t'1 := t'5
  | _ =>
    t'1 := self.rho_c - rho
  let phi := t'1
  (Gen.projections.globe.on_globe (α := α)) lam phi

@[nospecialize] def Gen.projections.sphere3.Sconic.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere3.Sconic α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere3.Sconic.forward (α := α) self, inverse := Gen.projections.sphere3.Sconic.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere3.step {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (kernel : (Gen.engine.Kernel α)) : (Gen.engine.Step α) :=
  (Gen.engine.classic_step (α := α)) frame kernel

@[nospecialize] def Gen.projections.sphere3.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : Gen.projections.sphere3.ConicKind := default
  match name with
  | "euler" =>
    t'1 := Gen.projections.sphere3.ConicKind.Euler
  | "murd1" =>
    t'1 := Gen.projections.sphere3.ConicKind.Murd1
  | "murd2" =>
    t'1 := Gen.projections.sphere3.ConicKind.Murd2
  | "murd3" =>
    t'1 := Gen.projections.sphere3.ConicKind.Murd3
  | "pconic" =>
    t'1 := Gen.projections.sphere3.ConicKind.Pconic
  | "tissot" =>
    t'1 := Gen.projections.sphere3.ConicKind.Tissot
  | "vitk1" =>
    t'1 := Gen.projections.sphere3.ConicKind.Vitk1
  | "aitoff" =>
    return some ((Gen.projections.sphere3.step (α := α)) frame (Gen.projections.sphere3.Aitoff.toKernel (α := α) ({ wintri := false, cosphi1 := (1.0 : α) } : (Gen.projections.sphere3.Aitoff α))))
  | "wintri" =>
    let mut t'11 : α := default
    if (Gen.engine.Params.flag (α := α) params "lat_1") = true then
      let t'12 ← Gen.engine.Params.radians (α := α) params "lat_1"
      let lat1 := t'12.getD (0.0 : α)
      let cosphi1 := Num.cos lat1
      if Num.eq cosphi1 (0.0 : α) then
        throw (Gen.engine.CreateError.IllegalValue "lat_1")
      t'11 := cosphi1
    else
      t'11 := (0.636619772367581343 : α)
    let cosphi1 := t'11
    return some ((Gen.projections.sphere3.step (α := α)) frame (Gen.projections.sphere3.Aitoff.toKernel (α := α) ({ wintri := true, cosphi1 := cosphi1 } : (Gen.projections.sphere3.Aitoff α))))
  | _ =>
    return none
  let kind := t'1
  let t'14 ← (Gen.projections.sphere3.sconic (α := α)) frame params kind
  return some ((Gen.projections.sphere3.step (α := α)) frame (Gen.projections.sphere3.Sconic.toKernel (α := α) t'14))

end ProjModel

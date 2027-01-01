-- Written by formal/extract from src/projections/simple.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.globe.s01
import ProjModel.Gen.projections.simple.s00
import ProjModel.Gen.projections.simple.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.simple.Cc.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Cc) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Cc.forward (α := α) self, inverse := Gen.projections.simple.Cc.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.Collg.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Collg) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Collg.forward (α := α) self, inverse := Gen.projections.simple.Collg.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.Comill.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Comill) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Comill.forward (α := α) self, inverse := Gen.projections.simple.Comill.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.Crast.inverse {α : Type} [Num α] (self : Gen.projections.simple.Crast) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let RXM : α := (1.02332670794648848847 : α); let RYM : α := (0.32573500793527994772 : α); let THIRD : α := (0.333333333333333333 : α); let phi := (3.0 : α) * (Num.asin (y * RYM)); (Gen.projections.globe.on_globe (α := α)) ((x * RXM) / (((2.0 : α) * (Num.cos ((phi + phi) * THIRD))) - (1.0 : α))) phi)

@[nospecialize] def Gen.projections.simple.Crast.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Crast) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Crast.forward (α := α) self, inverse := Gen.projections.simple.Crast.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.Eck1.inverse {α : Type} [Num α] (self : Gen.projections.simple.Eck1) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let FC : α := (0.92131773192356127802 : α); let RP : α := (0.31830988618379067154 : α); let phi := y / FC; (Gen.projections.globe.on_globe (α := α)) (x / (FC * ((1.0 : α) - (RP * (Num.abs phi))))) phi)

@[nospecialize] def Gen.projections.simple.Eck1.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Eck1) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Eck1.forward (α := α) self, inverse := Gen.projections.simple.Eck1.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.Eck2.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Eck2) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Eck2.forward (α := α) self, inverse := Gen.projections.simple.Eck2.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.Eck4.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Eck4) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Eck4.forward (α := α) self, inverse := Gen.projections.simple.Eck4.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.Eck5.inverse {α : Type} [Num α] (self : Gen.projections.simple.Eck5) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let RXF : α := (2.26750802723822639137 : α); let RYF : α := (1.13375401361911319568 : α); let phi := RYF * y; (Gen.projections.globe.on_globe (α := α)) ((RXF * x) / ((1.0 : α) + (Num.cos phi))) phi)

@[nospecialize] def Gen.projections.simple.Eck5.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Eck5) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Eck5.forward (α := α) self, inverse := Gen.projections.simple.Eck5.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.EckFamily.inverse {α : Type} [Num α] (self : (Gen.projections.simple.EckFamily α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let phi := y / self.cy
  let denom := self.cx * (self.a + ((Gen.projmath.asqrt (α := α)) ((1.0 : α) - ((self.b * phi) * phi))))
  if Num.eq denom (0.0 : α) then
    throw Gen.engine.TransformError.OutsideDomain
  (Gen.projections.globe.on_globe (α := α)) (x / denom) phi

@[nospecialize] def Gen.projections.simple.EckFamily.toKernel {α : Type} [Num α] (self : (Gen.projections.simple.EckFamily α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.EckFamily.forward (α := α) self, inverse := Gen.projections.simple.EckFamily.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.Fahey.inverse {α : Type} [Num α] (self : Gen.projections.simple.Fahey) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let TOL : α := (1.0e-6 : α); let t := y / (1.819152 : α); let phi := (2.0 : α) * (Num.atan t); let remain := (1.0 : α) - (t * t); let lam := if (Num.abs remain) < TOL then (0.0 : α) else (x / ((0.819152 : α) * (Num.sqrt remain))); (Gen.projections.globe.on_globe (α := α)) lam phi)

@[nospecialize] def Gen.projections.simple.Fahey.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Fahey) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Fahey.forward (α := α) self, inverse := Gen.projections.simple.Fahey.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.FoucS.inverse {α : Type} [Num α] (self : (Gen.projections.simple.FoucS α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut t'1 : α := default
  if Num.eq self.n (0.0 : α) then
    let t'2 ← (Gen.projections.simple.asin_proj (α := α)) y
    t'1 := t'2
  else
    let mut phi := y
    let mut left := (10 : Int)
    let mut converged := false
    for _ in [0:Rs.loopFuel] do
      if ¬ (left > (0 : Int)) then break
      left := left - (1 : Int)
      let step := (((self.n * phi) + (self.n1 * (Num.sin phi))) - y) / (self.n + (self.n1 * (Num.cos phi)))
      phi := phi - step
      if (Num.abs step) < (1.0e-7 : α) then
        converged := true
        break
    if ¬ (converged = true) then
      if y < (0.0 : α) then
        t'1 := -(Rs.fracPi2 : α)
      else
        t'1 := (Rs.fracPi2 : α)
    else
      t'1 := phi
  let phi := t'1
  let v := Num.cos phi
  (Gen.projections.globe.on_globe (α := α)) ((x * (self.n + (self.n1 * v))) / v) phi

@[nospecialize] def Gen.projections.simple.FoucS.toKernel {α : Type} [Num α] (self : (Gen.projections.simple.FoucS α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.FoucS.forward (α := α) self, inverse := Gen.projections.simple.FoucS.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.Gall.inverse {α : Type} [Num α] (self : Gen.projections.simple.Gall) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let RXF : α := (1.41421356237309504880 : α); let RYF : α := (0.58578643762690495119 : α); (Gen.projections.globe.on_globe (α := α)) (RXF * x) ((2.0 : α) * (Num.atan (y * RYF))))

@[nospecialize] def Gen.projections.simple.Gall.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Gall) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Gall.forward (α := α) self, inverse := Gen.projections.simple.Gall.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.Mill.inverse {α : Type} [Num α] (self : Gen.projections.simple.Mill) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (Gen.projections.globe.on_globe (α := α)) x ((2.5 : α) * ((Num.atan (Num.exp ((0.8 : α) * y))) - (Rs.fracPi4 : α)))

@[nospecialize] def Gen.projections.simple.Mill.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Mill) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Mill.forward (α := α) self, inverse := Gen.projections.simple.Mill.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.Tcc.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Tcc) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Tcc.forward (α := α) self, inverse := Gen.projections.simple.Tcc.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.Tcea.toKernel {α : Type} [Num α] (self : (Gen.projections.simple.Tcea α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Tcea.forward (α := α) self, inverse := Gen.projections.simple.Tcea.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.Wag2.inverse {α : Type} [Num α] (self : Gen.projections.simple.Wag2) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let C_X : α := (0.92483 : α)
  let C_Y : α := (1.38725 : α)
  let C_P1 : α := (0.88022 : α)
  let C_P2 : α := (0.88550 : α)
  let phi := y / C_Y
  let lam := x / (C_X * (Num.cos phi))
  let t'1 ← (Gen.projections.simple.asin_proj (α := α)) ((Num.sin phi) / C_P1)
  (Gen.projections.globe.on_globe (α := α)) lam (t'1 / C_P2)

@[nospecialize] def Gen.projections.simple.Wag2.toKernel {α : Type} [Num α] (self : Gen.projections.simple.Wag2) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Wag2.forward (α := α) self, inverse := Gen.projections.simple.Wag2.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.Wag3.inverse {α : Type} [Num α] (self : (Gen.projections.simple.Wag3 α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let TWOTHIRD : α := (0.6666666666666666666667 : α); (Gen.projections.globe.on_globe (α := α)) (x / (self.cx * (Num.cos (TWOTHIRD * y)))) y)

@[nospecialize] def Gen.projections.simple.Wag3.toKernel {α : Type} [Num α] (self : (Gen.projections.simple.Wag3 α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Wag3.forward (α := α) self, inverse := Gen.projections.simple.Wag3.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.Wink1.inverse {α : Type} [Num α] (self : (Gen.projections.simple.Wink1 α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (Gen.projections.globe.on_globe (α := α)) (((2.0 : α) * x) / (self.cosphi1 + (Num.cos y))) y

@[nospecialize] def Gen.projections.simple.Wink1.toKernel {α : Type} [Num α] (self : (Gen.projections.simple.Wink1 α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.simple.Wink1.forward (α := α) self, inverse := Gen.projections.simple.Wink1.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.simple.unit {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (kernel : (Gen.engine.Kernel α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) :=
  .ok ((Gen.engine.classic_step (α := α)) frame kernel)

@[nospecialize] def Gen.projections.simple.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : (Gen.engine.Step α) := default
  match name with
  | "mill" =>
    let t'3 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.Mill.toKernel (α := α) Gen.projections.simple.Mill.mk)
    t'1 := t'3
  | "gall" =>
    let t'5 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.Gall.toKernel (α := α) Gen.projections.simple.Gall.mk)
    t'1 := t'5
  | "eck1" =>
    let t'7 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.Eck1.toKernel (α := α) Gen.projections.simple.Eck1.mk)
    t'1 := t'7
  | "eck2" =>
    let t'9 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.Eck2.toKernel (α := α) Gen.projections.simple.Eck2.mk)
    t'1 := t'9
  | "eck5" =>
    let t'11 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.Eck5.toKernel (α := α) Gen.projections.simple.Eck5.mk)
    t'1 := t'11
  | "cc" =>
    let t'13 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.Cc.toKernel (α := α) Gen.projections.simple.Cc.mk)
    t'1 := t'13
  | "tcc" =>
    let t'15 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.Tcc.toKernel (α := α) Gen.projections.simple.Tcc.mk)
    t'1 := t'15
  | "collg" =>
    let t'17 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.Collg.toKernel (α := α) Gen.projections.simple.Collg.mk)
    t'1 := t'17
  | "crast" =>
    let t'19 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.Crast.toKernel (α := α) Gen.projections.simple.Crast.mk)
    t'1 := t'19
  | "fahey" =>
    let t'21 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.Fahey.toKernel (α := α) Gen.projections.simple.Fahey.mk)
    t'1 := t'21
  | "comill" =>
    let t'23 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.Comill.toKernel (α := α) Gen.projections.simple.Comill.mk)
    t'1 := t'23
  | "wag2" =>
    let t'25 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.Wag2.toKernel (α := α) Gen.projections.simple.Wag2.mk)
    t'1 := t'25
  | "eck4" =>
    let t'27 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.Eck4.toKernel (α := α) ({ over := frame.over } : Gen.projections.simple.Eck4))
    t'1 := t'27
  | "tcea" =>
    let t'29 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.Tcea.toKernel (α := α) ({ k0 := frame.k0, phi0 := frame.phi0 } : (Gen.projections.simple.Tcea α)))
    t'1 := t'29
  | "fouc_s" =>
    let t'31 ← Gen.engine.Params.number (α := α) params "n"
    let n := t'31.getD (0.0 : α)
    if ¬ ((decide ((0.0 : α) ≤ n) && decide (n ≤ (1.0 : α))) = true) then
      throw (Gen.engine.CreateError.IllegalValue "n")
    let t'32 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.FoucS.toKernel (α := α) ({ n := n, n1 := (1.0 : α) - n } : (Gen.projections.simple.FoucS α)))
    t'1 := t'32
  | "eck3" =>
    let t'34 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.EckFamily.toKernel (α := α) ({ cx := (0.42223820031577120149 : α), cy := (0.84447640063154240298 : α), a := (1.0 : α), b := (0.4052847345693510857755 : α) } : (Gen.projections.simple.EckFamily α)))
    t'1 := t'34
  | "kav7" =>
    let t'36 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.EckFamily.toKernel (α := α) ({ cx := (0.8660254037844 : α), cy := (1.0 : α), a := (0.0 : α), b := (0.30396355092701331433 : α) } : (Gen.projections.simple.EckFamily α)))
    t'1 := t'36
  | "wag6" =>
    let t'38 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.EckFamily.toKernel (α := α) ({ cx := (1.0 : α), cy := (1.0 : α), a := (0.0 : α), b := (0.30396355092701331433 : α) } : (Gen.projections.simple.EckFamily α)))
    t'1 := t'38
  | "putp1" =>
    let t'40 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.EckFamily.toKernel (α := α) ({ cx := (1.89490 : α), cy := (0.94745 : α), a := (-0.5 : α), b := (0.30396355092701331433 : α) } : (Gen.projections.simple.EckFamily α)))
    t'1 := t'40
  | "wag3" =>
    let t'42 ← Gen.engine.Params.radians (α := α) params "lat_ts"
    let ts := t'42.getD (0.0 : α)
    let t'43 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.Wag3.toKernel (α := α) ({ cx := (Num.cos ts) / (Num.cos (((2.0 : α) * ts) / (3.0 : α))) } : (Gen.projections.simple.Wag3 α)))
    t'1 := t'43
  | "wink1" =>
    let t'45 ← Gen.engine.Params.radians (α := α) params "lat_ts"
    let ts := t'45.getD (0.0 : α)
    let t'46 ← (Gen.projections.simple.unit (α := α)) frame (Gen.projections.simple.Wink1.toKernel (α := α) ({ cosphi1 := Num.cos ts } : (Gen.projections.simple.Wink1 α)))
    t'1 := t'46
  | _ =>
    return none
  let step := t'1
  return some step

end ProjModel

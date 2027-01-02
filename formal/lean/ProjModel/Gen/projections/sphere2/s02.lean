-- Written by formal/extract from src/projections/sphere2.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.generic_inverse.s01
import ProjModel.Gen.projections.globe.s01
import ProjModel.Gen.projections.sphere2.s00
import ProjModel.Gen.projections.sphere2.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.sphere2.Bacon.toKernel {α : Type} [Num α] (self : Gen.projections.sphere2.Bacon) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Bacon.forward (α := α) self, inverse := Gen.projections.sphere2.Bacon.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.Gins8.toKernel {α : Type} [Num α] (self : Gen.projections.sphere2.Gins8) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Gins8.forward (α := α) self, inverse := Gen.projections.sphere2.Gins8.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.GnSinu.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.GnSinu α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  match self.kind with
  | Gen.projections.sphere2.GnKind.Sphere m n c_x c_y =>
    let y'2 := y / c_y
    let mut t'3 : α := default
    if ¬ Num.eq m (0.0 : α) then
      let t'4 ← (Gen.projections.sphere2.asin_or (α := α)) (((m * y'2) + (Num.sin y'2)) / n)
      t'3 := t'4
    else
      if ¬ Num.eq n (1.0 : α) then
        let t'5 ← (Gen.projections.sphere2.asin_or (α := α)) ((Num.sin y'2) / n)
        t'3 := t'5
      else
        t'3 := y'2
    let phi := t'3
    (Gen.projections.globe.on_globe (α := α)) (x / (c_x * (m + (Num.cos y'2)))) phi
  | Gen.projections.sphere2.GnKind.Ellipsoid es meridian =>
    let phi := Gen.projmath.Meridian.inverse (α := α) meridian y
    let magnitude := Num.abs phi
    let mut t'7 : α := default
    if magnitude < (Rs.fracPi2 : α) then
      let s := Num.sin phi
      t'7 := (x * (Num.sqrt ((1.0 : α) - ((es * s) * s)))) / (Num.cos phi)
    else
      if (magnitude - (1.0e-10 : α)) < (Rs.fracPi2 : α) then
        t'7 := (0.0 : α)
      else
        throw Gen.engine.TransformError.OutsideDomain
    let lam := t'7
    (Gen.projections.globe.on_globe (α := α)) lam phi

@[nospecialize] def Gen.projections.sphere2.GnSinu.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.GnSinu α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.GnSinu.forward (α := α) self, inverse := Gen.projections.sphere2.GnSinu.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.Goode.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Goode α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  if (Num.abs y) ≤ (Gen.projections.sphere2.GOODE_LIM (α := α) : α) then (Gen.projections.sphere2.GnSinu.inverse (α := α) self.sinu x y) else (let y'1 := y + (if y ≥ (0.0 : α) then (Gen.projections.sphere2.GOODE_Y (α := α) : α) else (-(Gen.projections.sphere2.GOODE_Y (α := α) : α))); Gen.projections.sphere2.Moll.inverse (α := α) self.moll x y'1)

@[nospecialize] def Gen.projections.sphere2.Goode.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Goode α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Goode.forward (α := α) self, inverse := Gen.projections.sphere2.Goode.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.Hammer.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Hammer α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Hammer.forward (α := α) self, inverse := Gen.projections.sphere2.Hammer.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.Hatano.toKernel {α : Type} [Num α] (self : Gen.projections.sphere2.Hatano) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Hatano.forward (α := α) self, inverse := Gen.projections.sphere2.Hatano.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.Loxim.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Loxim α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let phi := y + self.phi1; let lam := if (Num.abs y) < (Gen.projections.sphere2.LOXIM_EPS (α := α) : α) then (x / self.cosphi1) else (let t := (Rs.fracPi4 : α) + ((0.5 : α) * phi); if ((Num.abs t) < (Gen.projections.sphere2.LOXIM_EPS (α := α) : α)) ∨ ((Num.abs ((Num.abs t) - (Rs.fracPi2 : α))) < (Gen.projections.sphere2.LOXIM_EPS (α := α) : α)) then (0.0 : α) else ((x * (Num.ln ((Num.tan t) / self.tanphi1))) / y)); (Gen.projections.globe.on_globe (α := α)) lam phi)

@[nospecialize] def Gen.projections.sphere2.Loxim.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Loxim α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Loxim.forward (α := α) self, inverse := Gen.projections.sphere2.Loxim.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.MbtFps.toKernel {α : Type} [Num α] (self : Gen.projections.sphere2.MbtFps) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.MbtFps.forward (α := α) self, inverse := Gen.projections.sphere2.MbtFps.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.Mbtfpp.toKernel {α : Type} [Num α] (self : Gen.projections.sphere2.Mbtfpp) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Mbtfpp.forward (α := α) self, inverse := Gen.projections.sphere2.Mbtfpp.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.Mbtfpq.toKernel {α : Type} [Num α] (self : Gen.projections.sphere2.Mbtfpq) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Mbtfpq.forward (α := α) self, inverse := Gen.projections.sphere2.Mbtfpq.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.NellH.inverse {α : Type} [Num α] (self : Gen.projections.sphere2.NellH) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let p := (0.5 : α) * y
  let mut phi := (0.0 : α)
  let mut guard := (9 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (guard ≠ (0 : Int)) then break
    let c := Num.cos ((0.5 : α) * phi)
    let v := ((phi - (Num.tan (phi / (2.0 : α)))) - p) / ((1.0 : α) - ((0.5 : α) / (c * c)))
    phi := phi - v
    if (Num.abs v) < (1.0e-7 : α) then
      break
    guard := guard - (1 : Int)
  let mut t'1 : α := default
  if guard = (0 : Int) then
    phi := if p < (0.0 : α) then (-(Rs.fracPi2 : α)) else (Rs.fracPi2 : α)
    t'1 := (2.0 : α) * x
  else
    t'1 := ((2.0 : α) * x) / ((1.0 : α) + (Num.cos phi))
  let lam := t'1
  (Gen.projections.globe.on_globe (α := α)) lam phi

@[nospecialize] def Gen.projections.sphere2.NellH.toKernel {α : Type} [Num α] (self : Gen.projections.sphere2.NellH) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.NellH.forward (α := α) self, inverse := Gen.projections.sphere2.NellH.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.Putp3.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp3 α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let phi := y / (Gen.projections.sphere2.PUTP3_C (α := α) : α); (Gen.projections.globe.on_globe (α := α)) (x / ((Gen.projections.sphere2.PUTP3_C (α := α) : α) * ((1.0 : α) - ((self.a * phi) * phi)))) phi)

@[nospecialize] def Gen.projections.sphere2.Putp3.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp3 α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Putp3.forward (α := α) self, inverse := Gen.projections.sphere2.Putp3.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.Putp4.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp4 α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Putp4.forward (α := α) self, inverse := Gen.projections.sphere2.Putp4.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.Putp5.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp5 α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let phi := y / (Gen.projections.sphere2.PUTP5_C (α := α) : α); (Gen.projections.globe.on_globe (α := α)) (x / ((Gen.projections.sphere2.PUTP5_C (α := α) : α) * (self.a - (self.b * (Num.sqrt ((1.0 : α) + (((Gen.projections.sphere2.PUTP5_D (α := α) : α) * phi) * phi))))))) phi)

@[nospecialize] def Gen.projections.sphere2.Putp5.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp5 α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Putp5.forward (α := α) self, inverse := Gen.projections.sphere2.Putp5.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.Putp6.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Putp6 α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Putp6.forward (α := α) self, inverse := Gen.projections.sphere2.Putp6.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.Times.inverse {α : Type} [Num α] (self : Gen.projections.sphere2.Times) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let t := y / (1.70711 : α); let s2 := Num.powi (Num.sin ((Rs.fracPi4 : α) * t)) (2 : Int); (Gen.projections.globe.on_globe (α := α)) (x / ((0.74482 : α) - ((0.34588 : α) * s2))) ((2.0 : α) * (Num.atan t)))

@[nospecialize] def Gen.projections.sphere2.Times.toKernel {α : Type} [Num α] (self : Gen.projections.sphere2.Times) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Times.forward (α := α) self, inverse := Gen.projections.sphere2.Times.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.Tobmerc.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Tobmerc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Tobmerc.forward (α := α) self, inverse := Gen.projections.sphere2.Tobmerc.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.Urmfps.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Urmfps α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Urmfps.forward (α := α) self, inverse := Gen.projections.sphere2.Urmfps.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.WagnerV.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.WagnerV α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.WagnerV.forward (α := α) self, inverse := Gen.projections.sphere2.WagnerV.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.Wink2.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Wink2 α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  (let cosphi1 := self.cosphi1; (Gen.projections.generic_inverse.generic_inverse_2d (α := α)) x y x y (1.0e-10 : α) (fun (lam : α) (phi : α) => .ok ((Gen.projections.sphere2.wink2_xy (α := α)) cosphi1 lam phi)))

@[nospecialize] def Gen.projections.sphere2.Wink2.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Wink2 α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Wink2.forward (α := α) self, inverse := Gen.projections.sphere2.Wink2.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.Moll.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Moll α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Moll.forward (α := α) self, inverse := Gen.projections.sphere2.Moll.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.step {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (kernel : (Gen.engine.Kernel α)) : (Gen.engine.Step α) :=
  (Gen.engine.classic_step (α := α)) frame kernel

@[nospecialize] def Gen.projections.sphere2.moll_from_p {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (p : α) : (Gen.engine.Step α) :=
  (let p2 := p + p; let sp := Num.sin p; let r := Num.sqrt ((((2.0 : α) * (Num.pi : α)) * sp) / (p2 + (Num.sin p2))); (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Moll.toKernel (α := α) ({ c_x := ((2.0 : α) * r) / (Num.pi : α), c_y := r / sp, c_p := p2 + (Num.sin p2) } : (Gen.projections.sphere2.Moll α))))

@[nospecialize] def Gen.projections.sphere2.Sts.inverse {α : Type} [Num α] (self : (Gen.projections.sphere2.Sts α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut y := y
  y := y / self.c_y
  let mut t'1 : α := default
  if self.tan_mode = true then
    t'1 := Num.atan y
  else
    let t'2 ← (Gen.projections.sphere2.asin_or (α := α)) y
    t'1 := t'2
  let mut phi := t'1
  let c := Num.cos phi
  phi := phi / self.c_p
  let mut lam := x / (self.c_x * (Num.cos phi))
  if self.tan_mode = true then
    lam := lam / (c * c)
  else
    lam := lam * c
  (Gen.projections.globe.on_globe (α := α)) lam phi

@[nospecialize] def Gen.projections.sphere2.Sts.toKernel {α : Type} [Num α] (self : (Gen.projections.sphere2.Sts α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.sphere2.Sts.forward (α := α) self, inverse := Gen.projections.sphere2.Sts.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.sphere2.sts {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (p : α) (q : α) (tan_mode : Bool) : (Gen.engine.Step α) :=
  (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Sts.toKernel (α := α) ({ c_x := q / p, c_y := p, c_p := (1.0 : α) / q, tan_mode := tan_mode } : (Gen.projections.sphere2.Sts α)))

@[nospecialize] def Gen.projections.sphere2.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : (Gen.engine.Step α) := default
  match name with
  | "kav5" =>
    t'1 := (Gen.projections.sphere2.sts (α := α)) frame (1.50488 : α) (1.35439 : α) false
  | "qua_aut" =>
    t'1 := (Gen.projections.sphere2.sts (α := α)) frame (2.0 : α) (2.0 : α) false
  | "fouc" =>
    t'1 := (Gen.projections.sphere2.sts (α := α)) frame (2.0 : α) (2.0 : α) true
  | "mbt_s" =>
    t'1 := (Gen.projections.sphere2.sts (α := α)) frame (1.48875 : α) (1.36509 : α) false
  | "moll" =>
    t'1 := (Gen.projections.sphere2.moll_from_p (α := α)) frame (Rs.fracPi2 : α)
  | "wag4" =>
    t'1 := (Gen.projections.sphere2.moll_from_p (α := α)) frame ((Num.pi : α) / (3.0 : α))
  | "wag5" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.WagnerV.toKernel (α := α) ({ moll := ({ c_x := (0.90977 : α), c_y := (1.65014 : α), c_p := (3.00896 : α) } : (Gen.projections.sphere2.Moll α)) } : (Gen.projections.sphere2.WagnerV α)))
  | "tobmerc" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Tobmerc.toKernel (α := α) ({ k0 := frame.k0 } : (Gen.projections.sphere2.Tobmerc α)))
  | "hammer" =>
    let mut t'11 : α := default
    if (Gen.engine.Params.flag (α := α) params "W") = true then
      let t'12 ← Gen.engine.Params.number (α := α) params "W"
      let w := Num.abs (t'12.getD (0.0 : α))
      if w ≤ (0.0 : α) then
        throw (Gen.engine.CreateError.IllegalValue "W")
      t'11 := w
    else
      t'11 := (0.5 : α)
    let w := t'11
    let mut t'13 : α := default
    if (Gen.engine.Params.flag (α := α) params "M") = true then
      let t'14 ← Gen.engine.Params.number (α := α) params "M"
      let m := Num.abs (t'14.getD (0.0 : α))
      if m ≤ (0.0 : α) then
        throw (Gen.engine.CreateError.IllegalValue "M")
      t'13 := m
    else
      t'13 := (1.0 : α)
    let mut m := t'13
    let rm := (1.0 : α) / m
    m := m / w
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Hammer.toKernel (α := α) ({ w := w, m := m, rm := rm } : (Gen.projections.sphere2.Hammer α)))
  | "wink2" =>
    let t'16 ← Gen.engine.Params.radians (α := α) params "lat_1"
    let lat1 := t'16.getD (0.0 : α)
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Wink2.toKernel (α := α) ({ cosphi1 := Num.cos lat1 } : (Gen.projections.sphere2.Wink2 α)))
  | "loxim" =>
    let t'18 ← Gen.engine.Params.radians (α := α) params "lat_1"
    let phi1 := t'18.getD (0.0 : α)
    let cosphi1 := Num.cos phi1
    if cosphi1 < (Gen.projections.sphere2.LOXIM_EPS (α := α) : α) then
      throw (Gen.engine.CreateError.IllegalValue "lat_1")
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Loxim.toKernel (α := α) ({ phi1 := phi1, cosphi1 := cosphi1, tanphi1 := Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * phi1)) } : (Gen.projections.sphere2.Loxim α)))
  | "putp3" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Putp3.toKernel (α := α) ({ a := (4.0 : α) * (0.1013211836 : α) } : (Gen.projections.sphere2.Putp3 α)))
  | "putp3p" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Putp3.toKernel (α := α) ({ a := (2.0 : α) * (0.1013211836 : α) } : (Gen.projections.sphere2.Putp3 α)))
  | "putp4p" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Putp4.toKernel (α := α) ({ c_x := (2.0 : α) * (Num.sqrt ((0.6 : α) / (Num.pi : α))), c_y := (2.0 : α) * (Num.sqrt ((1.2 : α) * (Num.pi : α))) } : (Gen.projections.sphere2.Putp4 α)))
  | "weren" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Putp4.toKernel (α := α) ({ c_x := (1.0 : α), c_y := (Num.pi : α) * (Rs.sqrt2 : α) } : (Gen.projections.sphere2.Putp4 α)))
  | "putp5" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Putp5.toKernel (α := α) ({ a := (2.0 : α), b := (1.0 : α) } : (Gen.projections.sphere2.Putp5 α)))
  | "putp5p" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Putp5.toKernel (α := α) ({ a := (1.5 : α), b := (0.5 : α) } : (Gen.projections.sphere2.Putp5 α)))
  | "putp6" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Putp6.toKernel (α := α) ({ c_x := (1.01346 : α), c_y := (0.91910 : α), a := (4.0 : α), b := (2.1471437182129378784 : α), d := (2.0 : α) } : (Gen.projections.sphere2.Putp6 α)))
  | "putp6p" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Putp6.toKernel (α := α) ({ c_x := (0.44329 : α), c_y := (0.80404 : α), a := (6.0 : α), b := (5.61125 : α), d := (3.0 : α) } : (Gen.projections.sphere2.Putp6 α)))
  | "sinu" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.GnSinu.toKernel (α := α) ({ kind := if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then ((Gen.projections.sphere2.gn_sphere (α := α)) (0.0 : α) (1.0 : α)) else (Gen.projections.sphere2.GnKind.Ellipsoid (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) ((Gen.projmath.Meridian.new (α := α)) (Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth))) } : (Gen.projections.sphere2.GnSinu α)))
  | "eck6" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.GnSinu.toKernel (α := α) ({ kind := (Gen.projections.sphere2.gn_sphere (α := α)) (1.0 : α) (2.570796326794896619231321691 : α) } : (Gen.projections.sphere2.GnSinu α)))
  | "mbtfps" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.GnSinu.toKernel (α := α) ({ kind := (Gen.projections.sphere2.gn_sphere (α := α)) (0.5 : α) (1.785398163397448309615660845 : α) } : (Gen.projections.sphere2.GnSinu α)))
  | "gn_sinu" =>
    if ¬ ((Gen.engine.Params.flag (α := α) params "n") = true) then
      throw (Gen.engine.CreateError.MissingArgument "n")
    if ¬ ((Gen.engine.Params.flag (α := α) params "m") = true) then
      throw (Gen.engine.CreateError.MissingArgument "m")
    let t'31 ← Gen.engine.Params.number (α := α) params "n"
    let n := t'31.getD (0.0 : α)
    let t'32 ← Gen.engine.Params.number (α := α) params "m"
    let m := t'32.getD (0.0 : α)
    if n ≤ (0.0 : α) then
      throw (Gen.engine.CreateError.IllegalValue "n")
    if m < (0.0 : α) then
      throw (Gen.engine.CreateError.IllegalValue "m")
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.GnSinu.toKernel (α := α) ({ kind := (Gen.projections.sphere2.gn_sphere (α := α)) m n } : (Gen.projections.sphere2.GnSinu α)))
  | "hatano" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Hatano.toKernel (α := α) Gen.projections.sphere2.Hatano.mk)
  | "mbt_fps" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.MbtFps.toKernel (α := α) Gen.projections.sphere2.MbtFps.mk)
  | "nell_h" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.NellH.toKernel (α := α) Gen.projections.sphere2.NellH.mk)
  | "mbtfpp" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Mbtfpp.toKernel (α := α) Gen.projections.sphere2.Mbtfpp.mk)
  | "mbtfpq" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Mbtfpq.toKernel (α := α) Gen.projections.sphere2.Mbtfpq.mk)
  | "bacon" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Bacon.toKernel (α := α) ({ bacn := true, ortl := false } : Gen.projections.sphere2.Bacon))
  | "apian" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Bacon.toKernel (α := α) ({ bacn := false, ortl := false } : Gen.projections.sphere2.Bacon))
  | "ortel" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Bacon.toKernel (α := α) ({ bacn := false, ortl := true } : Gen.projections.sphere2.Bacon))
  | "times" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Times.toKernel (α := α) Gen.projections.sphere2.Times.mk)
  | "wag1" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Urmfps.toKernel (α := α) ({ n := (0.8660254037844386467637231707 : α), c_y := (Gen.projections.sphere2.URMFPS_CY (α := α) : α) / (0.8660254037844386467637231707 : α) } : (Gen.projections.sphere2.Urmfps α)))
  | "urmfps" =>
    if ¬ ((Gen.engine.Params.flag (α := α) params "n") = true) then
      throw (Gen.engine.CreateError.MissingArgument "n")
    let t'44 ← Gen.engine.Params.number (α := α) params "n"
    let n := t'44.getD (0.0 : α)
    if (n ≤ (0.0 : α)) ∨ (n > (1.0 : α)) then
      throw (Gen.engine.CreateError.IllegalValue "n")
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Urmfps.toKernel (α := α) ({ n := n, c_y := (Gen.projections.sphere2.URMFPS_CY (α := α) : α) / n } : (Gen.projections.sphere2.Urmfps α)))
  | "gins8" =>
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Gins8.toKernel (α := α) Gen.projections.sphere2.Gins8.mk)
  | "goode" =>
    let p2 := (Num.pi : α)
    let sp := (1.0 : α)
    let r := Num.sqrt ((((2.0 : α) * (Num.pi : α)) * sp) / (p2 + (Num.sin p2)))
    t'1 := (Gen.projections.sphere2.step (α := α)) frame (Gen.projections.sphere2.Goode.toKernel (α := α) ({ sinu := ({ kind := (Gen.projections.sphere2.gn_sphere (α := α)) (0.0 : α) (1.0 : α) } : (Gen.projections.sphere2.GnSinu α)), moll := ({ c_x := ((2.0 : α) * r) / (Num.pi : α), c_y := r / sp, c_p := p2 + (Num.sin p2) } : (Gen.projections.sphere2.Moll α)) } : (Gen.projections.sphere2.Goode α)))
  | _ =>
    return none
  let built := t'1
  return some built

end ProjModel

-- Written by formal/extract from src/projections/more.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.globe.s01
import ProjModel.Gen.projections.more.s00
import ProjModel.Gen.projections.more.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.more.NatEarth2.toKernel {α : Type} [Num α] (self : Gen.projections.more.NatEarth2) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.NatEarth2.forward (α := α) self, inverse := Gen.projections.more.NatEarth2.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.more.NatEarth.inverse {α : Type} [Num α] (self : Gen.projections.more.NatEarth) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) := do
  let mut y := y
  let A0 : α := (0.8707 : α)
  let A1 : α := (-0.131979 : α)
  let A2 : α := (-0.013791 : α)
  let A3 : α := (0.003971 : α)
  let A4 : α := (-0.001529 : α)
  let B0 : α := (1.007226 : α)
  let B1 : α := (0.015085 : α)
  let B2 : α := (-0.044475 : α)
  let B3 : α := (0.028874 : α)
  let B4 : α := (-0.005916 : α)
  let C1 : α := (3.0 : α) * B1
  let C2 : α := (7.0 : α) * B2
  let C3 : α := (9.0 : α) * B3
  let C4 : α := (11.0 : α) * B4
  let max_y := ((0.8707 : α) * (0.52 : α)) * (Num.pi : α)
  y := Rs.clampF y (-max_y) max_y
  let mut yc := y
  let mut guard := (100 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (guard ≠ (0 : Int)) then break
    let y2 := yc * yc
    let y4 := y2 * y2
    let f := (yc * (B0 + (y2 * (B1 + (y4 * ((B2 + (B3 * y2)) + (B4 * y4))))))) - y
    let slope := B0 + (y2 * (C1 + (y4 * ((C2 + (C3 * y2)) + (C4 * y4)))))
    let tol := f / slope
    yc := yc - tol
    if (Num.abs tol) < (1.0e-11 : α) then
      break
    guard := guard - (1 : Int)
  if guard = (0 : Int) then
    throw Gen.engine.TransformError.OutsideDomain
  let y2 := yc * yc
  let lam := x / (A0 + (y2 * (A1 + (y2 * (A2 + (((y2 * y2) * y2) * (A3 + (y2 * A4))))))))
  (Gen.projections.globe.on_globe (α := α)) lam yc

@[nospecialize] def Gen.projections.more.NatEarth.toKernel {α : Type} [Num α] (self : Gen.projections.more.NatEarth) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.NatEarth.forward (α := α) self, inverse := Gen.projections.more.NatEarth.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.more.Nicol.toKernel {α : Type} [Num α] (self : Gen.projections.more.Nicol) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.Nicol.forward (α := α) self, inverse := Gen.projections.more.Nicol.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.more.Poly.toKernel {α : Type} [Num α] (self : (Gen.projections.more.Poly α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.Poly.forward (α := α) self, inverse := Gen.projections.more.Poly.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.more.Rpoly.toKernel {α : Type} [Num α] (self : (Gen.projections.more.Rpoly α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.Rpoly.forward (α := α) self, inverse := Gen.projections.more.Rpoly.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.more.Urm5.toKernel {α : Type} [Num α] (self : (Gen.projections.more.Urm5 α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.Urm5.forward (α := α) self, inverse := Gen.projections.more.Urm5.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.more.Vandg23.toKernel {α : Type} [Num α] (self : Gen.projections.more.Vandg23) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.Vandg23.forward (α := α) self, inverse := Gen.projections.more.Vandg23.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.more.Vandg4.toKernel {α : Type} [Num α] (self : Gen.projections.more.Vandg4) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.Vandg4.forward (α := α) self, inverse := Gen.projections.more.Vandg4.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.more.Vandg.toKernel {α : Type} [Num α] (self : Gen.projections.more.Vandg) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.more.Vandg.forward (α := α) self, inverse := Gen.projections.more.Vandg.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.more.step {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (kernel : (Gen.engine.Kernel α)) : (Gen.engine.Step α) :=
  (Gen.engine.classic_step (α := α)) frame kernel

@[nospecialize] def Gen.projections.more.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let mut t'1 : (Gen.engine.Step α) := default
  match name with
  | "vandg" =>
    t'1 := (Gen.projections.more.step (α := α)) frame (Gen.projections.more.Vandg.toKernel (α := α) ({ over := frame.over } : Gen.projections.more.Vandg))
  | "natearth" =>
    t'1 := (Gen.projections.more.step (α := α)) frame (Gen.projections.more.NatEarth.toKernel (α := α) Gen.projections.more.NatEarth.mk)
  | "natearth2" =>
    t'1 := (Gen.projections.more.step (α := α)) frame (Gen.projections.more.NatEarth2.toKernel (α := α) Gen.projections.more.NatEarth2.mk)
  | "vandg2" =>
    t'1 := (Gen.projections.more.step (α := α)) frame (Gen.projections.more.Vandg23.toKernel (α := α) ({ third := false } : Gen.projections.more.Vandg23))
  | "vandg3" =>
    t'1 := (Gen.projections.more.step (α := α)) frame (Gen.projections.more.Vandg23.toKernel (α := α) ({ third := true } : Gen.projections.more.Vandg23))
  | "vandg4" =>
    t'1 := (Gen.projections.more.step (α := α)) frame (Gen.projections.more.Vandg4.toKernel (α := α) Gen.projections.more.Vandg4.mk)
  | "nicol" =>
    t'1 := (Gen.projections.more.step (α := α)) frame (Gen.projections.more.Nicol.toKernel (α := α) Gen.projections.more.Nicol.mk)
  | "urm5" =>
    if ¬ ((Gen.engine.Params.flag (α := α) params "n") = true) then
      throw ((Gen.engine.CreateError.missing (α := α)) "Missing parameter n.")
    let t'10 ← Gen.engine.Params.number (α := α) params "n"
    let n := t'10.getD (0.0 : α)
    if (n ≤ (0.0 : α)) ∨ (n > (1.0 : α)) then
      throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for n: it should be in ]0,1] range.")
    let t'11 ← Gen.engine.Params.number (α := α) params "q"
    let q3 := (t'11.getD (0.0 : α)) / (3.0 : α)
    let t'12 ← Gen.engine.Params.radians (α := α) params "alpha"
    let alpha := t'12.getD (0.0 : α)
    let t := n * (Num.sin alpha)
    let denom := Num.sqrt ((1.0 : α) - (t * t))
    if Num.eq denom (0.0 : α) then
      throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for n / alpha: n * sin(|alpha|) should be < 1.")
    let m := (Num.cos alpha) / denom
    t'1 := (Gen.projections.more.step (α := α)) frame (Gen.projections.more.Urm5.toKernel (α := α) ({ m := m, rmn := (1.0 : α) / (m * n), q3 := q3, n := n } : (Gen.projections.more.Urm5 α)))
  | "rpoly" =>
    let t'14 ← Gen.engine.Params.radians (α := α) params "lat_ts"
    let phi1 := Num.abs (t'14.getD (0.0 : α))
    let mode := decide (phi1 > (1.0e-9 : α))
    let (fxa, fxb) := if mode = true then (let fxb := (0.5 : α) * (Num.sin phi1); ((0.5 : α) / fxb, fxb)) else ((0.0 : α), (0.0 : α))
    t'1 := (Gen.projections.more.step (α := α)) frame (Gen.projections.more.Rpoly.toKernel (α := α) ({ phi0 := frame.phi0, mode := mode, fxa := fxa, fxb := fxb } : (Gen.projections.more.Rpoly α)))
  | "poly" =>
    let es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth
    if Num.eq es (0.0 : α) then
      t'1 := (Gen.projections.more.step (α := α)) frame (Gen.projections.more.Poly.toKernel (α := α) ({ ml0 := -frame.phi0, phi0 := frame.phi0, es := es, one_es := (1.0 : α), meridian := none } : (Gen.projections.more.Poly α)))
    else
      let meridian := (Gen.projmath.Meridian.new (α := α)) (Gen.ellipsoid.Ellipsoid.n' (α := α) frame.earth)
      t'1 := (Gen.projections.more.step (α := α)) frame (Gen.projections.more.Poly.toKernel (α := α) ({ ml0 := Gen.projmath.Meridian.forward (α := α) meridian frame.phi0, phi0 := frame.phi0, es := es, one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) frame.earth, meridian := some meridian } : (Gen.projections.more.Poly α)))
  | _ =>
    return none
  let built := t'1
  return some built

end ProjModel

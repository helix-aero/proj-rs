-- Written by formal/extract from src/projections/ellip.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.ellip.s00
import ProjModel.Gen.projections.ellip.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.ellip.Gstmerc.toKernel {α : Type} [Num α] (self : (Gen.projections.ellip.Gstmerc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.ellip.Gstmerc.forward (α := α) self, inverse := Gen.projections.ellip.Gstmerc.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.ellip.Somerc.toKernel {α : Type} [Num α] (self : (Gen.projections.ellip.Somerc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.ellip.Somerc.forward (α := α) self, inverse := Gen.projections.ellip.Somerc.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.ellip.build {α : Type} [Num α] (name : String) (u_params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let earth := frame.earth
  let mut t'1 : (Gen.engine.Step α) := default
  match name with
  | "somerc" =>
    let e := Gen.ellipsoid.Ellipsoid.e' (α := α) earth
    let es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth
    let phi0 := frame.phi0
    let hlf_e := (0.5 : α) * e
    let cp := Num.powi (Num.cos phi0) (2 : Int)
    let rone_es := (1.0 : α) / (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth)
    let c := Num.sqrt ((1.0 : α) + (((es * cp) * cp) * rone_es))
    let mut sp := Num.sin phi0
    let sinp0 := sp / c
    let t'3 ← Except.mapError (fun (_ : Gen.engine.TransformError) => Gen.engine.CreateError.IllegalValue "lat_0") ((Gen.projections.ellip.asin_or (α := α)) sinp0)
    let phip0 := t'3
    sp := sp * e
    let k := (Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * phip0)))) - (c * ((Num.ln (Num.tan ((Rs.fracPi4 : α) + ((0.5 : α) * phi0)))) - (hlf_e * (Num.ln (((1.0 : α) + sp) / ((1.0 : α) - sp))))))
    let kr := (frame.k0 * (Num.sqrt (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth))) / ((1.0 : α) - (sp * sp))
    let kernel := ({ k := k, c := c, hlf_e := hlf_e, kr := kr, cosp0 := Num.cos phip0, sinp0 := sinp0, e := e, rone_es := rone_es } : (Gen.projections.ellip.Somerc α))
    t'1 := (Gen.engine.classic_step_batch (α := α)) frame (Gen.projections.ellip.Somerc.toKernel (α := α) kernel) default
  | "gstmerc" =>
    let e := Gen.ellipsoid.Ellipsoid.e' (α := α) earth
    let es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth
    let phi0 := frame.phi0
    let n1 := Num.sqrt ((1.0 : α) + ((es * (Num.powi (Num.cos phi0) (4 : Int))) / ((1.0 : α) - es)))
    let phic := Num.asin ((Num.sin phi0) / n1)
    let c := (Num.ln ((Gen.projmath.tsfn (α := α)) (-phic) ((-(Num.sin phi0)) / n1) (0.0 : α))) - (n1 * (Num.ln ((Gen.projmath.tsfn (α := α)) (-phi0) (-(Num.sin phi0)) e)))
    let n2 := (frame.k0 * (Num.sqrt (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth))) / ((1.0 : α) - (es * (Num.powi (Num.sin phi0) (2 : Int))))
    t'1 := (Gen.engine.classic_step (α := α)) frame (Gen.projections.ellip.Gstmerc.toKernel (α := α) ({ c := c, n1 := n1, n2 := n2, ys := (-n2) * phic, e := e } : (Gen.projections.ellip.Gstmerc α)))
  | _ =>
    return none
  let built := t'1
  return some built

end ProjModel

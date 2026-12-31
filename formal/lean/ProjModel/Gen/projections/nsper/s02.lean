-- Written by formal/extract from src/projections/nsper.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.nsper.s00
import ProjModel.Gen.projections.nsper.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.nsper.Perspective.toStep {α : Type} [Num α] (self : (Gen.projections.nsper.Perspective α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.nsper.Perspective.forward (α := α) self, inverse := Gen.projections.nsper.Perspective.inverse (α := α) self, input_kind := Gen.projections.nsper.Perspective.input_kind (α := α) self, output_kind := Gen.projections.nsper.Perspective.output_kind (α := α) self, distance_ellipsoid := Gen.projections.nsper.Perspective.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.nsper.NsPer.toKernel {α : Type} [Num α] (self : (Gen.projections.nsper.NsPer α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.nsper.NsPer.forward (α := α) self, inverse := Gen.projections.nsper.NsPer.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.nsper.finish {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (height : α) (tilt : Bool) (cg : α) (sg : α) (cw : α) (sw : α) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let pn1 := height / (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth)
  if (pn1 ≤ (0.0 : α)) ∨ (pn1 > (1.0e10 : α)) then
    throw ((Gen.engine.CreateError.illegal (α := α)) "Invalid value for h")
  let mode := if (Num.abs ((Num.abs frame.phi0) - (Rs.fracPi2 : α))) < (Gen.projections.nsper.EPS10 (α := α) : α) then (if frame.phi0 < (0.0 : α) then Gen.projections.nsper.Mode.South else Gen.projections.nsper.Mode.North) else (if (Num.abs frame.phi0) < (Gen.projections.nsper.EPS10 (α := α) : α) then Gen.projections.nsper.Mode.Equator else Gen.projections.nsper.Mode.Oblique)
  let (sinph0, cosph0) := if mode = Gen.projections.nsper.Mode.Oblique then (Num.sin frame.phi0, Num.cos frame.phi0) else ((0.0 : α), (0.0 : α))
  let p := (1.0 : α) + pn1
  return (Gen.engine.classic_step (α := α)) frame (Gen.projections.nsper.NsPer.toKernel (α := α) ({ mode := mode, sinph0 := sinph0, cosph0 := cosph0, phi0 := frame.phi0, p := p, rp := (1.0 : α) / p, pn1 := pn1, pfact := (p + (1.0 : α)) / pn1, h := (1.0 : α) / pn1, cg := cg, sg := sg, sw := sw, cw := cw, tilt := tilt } : (Gen.projections.nsper.NsPer α)))

@[nospecialize] def Gen.projections.nsper.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  match name with
  | "nsper" =>
    let t'2 ← Gen.engine.Params.number (α := α) params "h"
    let height := t'2.getD (0.0 : α)
    if (Gen.engine.Params.flag (α := α) params "ellipsoidal") = true then
      let t'3 ← Gen.engine.Params.number (α := α) params "h_0"
      let origin_height := t'3.getD (0.0 : α)
      let t'4 ← (Gen.projections.nsper.Perspective.new (α := α)) frame height origin_height
      return some (Gen.projections.nsper.Perspective.toStep (α := α) t'4)
    let t'5 ← (Gen.projections.nsper.finish (α := α)) frame height false (1.0 : α) (0.0 : α) (1.0 : α) (0.0 : α)
    return some t'5
  | "tpers" =>
    let t'7 ← Gen.engine.Params.number (α := α) params "h"
    let height := t'7.getD (0.0 : α)
    let t'8 ← Gen.engine.Params.radians (α := α) params "tilt"
    let omega := t'8.getD (0.0 : α)
    let t'9 ← Gen.engine.Params.radians (α := α) params "azi"
    let gamma := t'9.getD (0.0 : α)
    let t'10 ← (Gen.projections.nsper.finish (α := α)) frame height true (Num.cos gamma) (Num.sin gamma) (Num.cos omega) (Num.sin omega)
    return some t'10
  | _ =>
    return none

end ProjModel

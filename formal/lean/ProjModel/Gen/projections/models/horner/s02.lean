-- Written by formal/extract from src/projections/models/horner.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.models.horner.s00
import ProjModel.Gen.projections.models.horner.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.models.horner.Horner.toStep {α : Type} [Num α] (self : (Gen.projections.models.horner.Horner α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.models.horner.Horner.forward (α := α) self, inverse := Gen.projections.models.horner.Horner.inverse (α := α) self, input_kind := Gen.projections.models.horner.Horner.input_kind (α := α) self, output_kind := Gen.projections.models.horner.Horner.output_kind (α := α) self, distance_ellipsoid := Gen.projections.models.horner.Horner.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

def Gen.projections.models.horner.build {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← Gen.engine.Params.integer (α := α) params "deg"
  let some degree := t'1
    | throw (Gen.engine.CreateError.MissingArgument "deg")
  if ¬ ((decide ((0 : Int) ≤ degree) && decide (degree ≤ (10000 : Int))) = true) then
    throw (Gen.engine.CreateError.IllegalValue "deg")
  let t'2 ← Except.mapError (fun (_ : Unit) => Gen.engine.CreateError.IllegalValue "deg") (if 0 ≤ degree ∧ degree ≤ (2 ^ 32 - 1) then Except.ok degree else Except.error ())
  let order := t'2
  let complex := (Gen.engine.Params.text (α := α) params "fwd_c").isSome || (Gen.engine.Params.text (α := α) params "inv_c").isSome
  let has_inv := if complex = true then ((Gen.engine.Params.text (α := α) params "inv_c").isSome || (Gen.engine.Params.text (α := α) params "inv_origin").isSome) else (((Gen.engine.Params.text (α := α) params "inv_u").isSome || (Gen.engine.Params.text (α := α) params "inv_v").isSome) || (Gen.engine.Params.text (α := α) params "inv_origin").isSome)
  let mut t'3 : ((Option (Gen.projections.models.horner.RealCoefficients α)) × (Option (Gen.projections.models.horner.ComplexCoefficients α))) := default
  if complex = true then
    let n := (Gen.projections.models.horner.complex_count (α := α)) order
    let t'4 ← (Gen.projections.models.horner.coefficients (α := α)) params "fwd_c" n
    let t'5 ← (Gen.projections.models.horner.coefficients (α := α)) params "fwd_c" n
    let t'6 ← Rs.okOr t'5 (Gen.engine.CreateError.MissingArgument "fwd_c")
    let fwd_c := t'6
    let mut t'7 : (Array α) := default
    if has_inv = true then
      let t'8 ← (Gen.projections.models.horner.coefficients (α := α)) params "inv_c" n
      let t'9 ← (Gen.projections.models.horner.coefficients (α := α)) params "inv_c" n
      let t'10 ← Rs.okOr t'9 (Gen.engine.CreateError.MissingArgument "inv_c")
      t'7 := t'10
    else
      t'7 := Array.replicate (Int.toNat n) (0.0 : α)
    let inv_c := t'7
    t'3 := (none, some ({ fwd_c := fwd_c, inv_c := inv_c } : (Gen.projections.models.horner.ComplexCoefficients α)))
  else
    let n := (Gen.projections.models.horner.real_count (α := α)) order
    let t'11 ← (Gen.projections.models.horner.coefficients (α := α)) params "fwd_u" n
    let t'12 ← (Gen.projections.models.horner.coefficients (α := α)) params "fwd_u" n
    let t'13 ← Rs.okOr t'12 (Gen.engine.CreateError.MissingArgument "fwd_u")
    let fwd_u := t'13
    let t'14 ← (Gen.projections.models.horner.coefficients (α := α)) params "fwd_v" n
    let t'15 ← (Gen.projections.models.horner.coefficients (α := α)) params "fwd_v" n
    let t'16 ← Rs.okOr t'15 (Gen.engine.CreateError.MissingArgument "fwd_v")
    let fwd_v := t'16
    let mut t'17 : ((Array α) × (Array α)) := default
    if has_inv = true then
      let t'18 ← (Gen.projections.models.horner.coefficients (α := α)) params "inv_u" n
      let t'19 ← (Gen.projections.models.horner.coefficients (α := α)) params "inv_u" n
      let t'20 ← Rs.okOr t'19 (Gen.engine.CreateError.MissingArgument "inv_u")
      let t'21 ← (Gen.projections.models.horner.coefficients (α := α)) params "inv_v" n
      let t'22 ← (Gen.projections.models.horner.coefficients (α := α)) params "inv_v" n
      let t'23 ← Rs.okOr t'22 (Gen.engine.CreateError.MissingArgument "inv_v")
      t'17 := (t'20, t'23)
    else
      t'17 := (Array.replicate (Int.toNat n) (0.0 : α), Array.replicate (Int.toNat n) (0.0 : α))
    let (inv_u, inv_v) := t'17
    t'3 := (some ({ fwd_u := fwd_u, fwd_v := fwd_v, inv_u := inv_u, inv_v := inv_v } : (Gen.projections.models.horner.RealCoefficients α)), none)
  let (real, complex_coefs) := t'3
  let t'24 ← (Gen.projections.models.horner.pair (α := α)) params "fwd_origin"
  let t'25 ← (Gen.projections.models.horner.pair (α := α)) params "fwd_origin"
  let t'26 ← Rs.okOr t'25 (Gen.engine.CreateError.MissingArgument "fwd_origin")
  let fwd_origin := t'26
  let mut t'27 : (α × α) := default
  if has_inv = true then
    let t'28 ← (Gen.projections.models.horner.pair (α := α)) params "inv_origin"
    let t'29 ← (Gen.projections.models.horner.pair (α := α)) params "inv_origin"
    let t'30 ← Rs.okOr t'29 (Gen.engine.CreateError.MissingArgument "inv_origin")
    t'27 := t'30
  else
    t'27 := ((0.0 : α), (0.0 : α))
  let inv_origin := t'27
  let t'31 ← Gen.engine.Params.number (α := α) params "range"
  let range := t'31.getD (500000.0 : α)
  let t'32 ← Gen.engine.Params.number (α := α) params "inv_tolerance"
  let inverse_tolerance := t'32.getD (0.001 : α)
  let poly := ({ order := order, range := range, inverse_tolerance := inverse_tolerance, uneg := Gen.engine.Params.flag (α := α) params "uneg", vneg := Gen.engine.Params.flag (α := α) params "vneg", fwd_origin := fwd_origin, inv_origin := inv_origin, real := real, complex := complex_coefs, has_inv := has_inv } : (Gen.projections.models.horner.Polynomials α))
  return Gen.projections.models.horner.Horner.toStep (α := α) ({ poly := poly, a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth } : (Gen.projections.models.horner.Horner α))

end ProjModel

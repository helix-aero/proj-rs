-- Written by formal/extract from src/projections/sch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.error
import ProjModel.Gen.projections.sch.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.sch.Sch.toStep {α : Type} [Num α] (self : (Gen.projections.sch.Sch α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.sch.Sch.forward (α := α) self, inverse := Gen.projections.sch.Sch.inverse (α := α) self, input_kind := Gen.projections.sch.Sch.input_kind (α := α) self, output_kind := Gen.projections.sch.Sch.output_kind (α := α) self, distance_ellipsoid := Gen.projections.sch.Sch.distance_ellipsoid (α := α) self, computes_height := Gen.projections.sch.Sch.computes_height (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

def Gen.projections.sch.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "sch" then
    return none
  let t'1 ← Gen.engine.Params.radians (α := α) params "plat_0"
  let t'2 ← Gen.engine.Params.radians (α := α) params "plat_0"
  let t'3 ← Rs.okOr t'2 (Gen.engine.CreateError.MissingArgument "plat_0")
  let plat := t'3
  let t'4 ← Gen.engine.Params.radians (α := α) params "plon_0"
  let t'5 ← Gen.engine.Params.radians (α := α) params "plon_0"
  let t'6 ← Rs.okOr t'5 (Gen.engine.CreateError.MissingArgument "plon_0")
  let plon := t'6
  let t'7 ← Gen.engine.Params.radians (α := α) params "phdg_0"
  let t'8 ← Gen.engine.Params.radians (α := α) params "phdg_0"
  let t'9 ← Rs.okOr t'8 (Gen.engine.CreateError.MissingArgument "phdg_0")
  let phdg := t'9
  let t'10 ← Gen.engine.Params.number (α := α) params "h_0"
  let h0 := t'10.getD (0.0 : α)
  let earth := frame.earth
  let (clt, slt) := (Num.cos plat, Num.sin plat)
  let (clo, slo) := (Num.cos plon, Num.sin plon)
  let (chdg, shdg) := (Num.cos phdg, Num.sin phdg)
  let temp := Num.sqrt ((1.0 : α) - (((Gen.ellipsoid.Ellipsoid.es' (α := α) earth) * slt) * slt))
  let reast := (Gen.ellipsoid.Ellipsoid.a' (α := α) earth) / temp
  let rnorth := ((Gen.ellipsoid.Ellipsoid.a' (α := α) earth) * ((1.0 : α) - (Gen.ellipsoid.Ellipsoid.es' (α := α) earth))) / (Num.powi temp (3 : Int))
  let rcurv := h0 + ((reast * rnorth) / (((reast * chdg) * chdg) + ((rnorth * shdg) * shdg)))
  let t'11 ← Except.mapError (fun (_ : Gen.error.EllipsoidError) => Gen.engine.CreateError.IllegalValue "h_0") ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) rcurv (0.0 : α))
  let sphere := t'11
  let rot := #[clt * clo, ((-shdg) * slo) - ((slt * clo) * chdg), (slo * chdg) - ((slt * clo) * shdg), clt * slo, (clo * shdg) - ((slt * slo) * chdg), ((-clo) * chdg) - ((slt * slo) * shdg),
    slt, clt * chdg, clt * shdg]
  let (ox, oy, oz) := (Gen.engine.geodetic_to_cartesian (α := α)) earth plon plat h0
  let offset := #[ox - ((rcurv * clt) * clo), oy - ((rcurv * clt) * slo), oz - (rcurv * slt)]
  return some (Gen.projections.sch.Sch.toStep (α := α) ({ frame := frame, sphere := sphere, rcurv := rcurv, offset := offset, rot := rot } : (Gen.projections.sch.Sch α)))

end ProjModel

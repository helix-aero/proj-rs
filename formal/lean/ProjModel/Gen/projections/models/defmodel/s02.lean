-- Written by formal/extract from src/projections/models/defmodel.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s01
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projdb.s01
import ProjModel.Gen.projections.models.defmodel.s00
import ProjModel.Gen.projections.models.defmodel.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.defmodel.Model.toStep {α : Type} [Num α] (self : (Gen.projections.models.defmodel.Model α)) : (Gen.engine.Step α) :=
  let base : (Gen.engine.Step α) := { (default : (Gen.engine.Step α)) with forward := Gen.projections.models.defmodel.Model.forward (α := α) self, inverse := Gen.projections.models.defmodel.Model.inverse (α := α) self, input_kind := Gen.projections.models.defmodel.Model.input_kind (α := α) self, output_kind := Gen.projections.models.defmodel.Model.output_kind (α := α) self, distance_ellipsoid := Gen.projections.models.defmodel.Model.distance_ellipsoid (α := α) self }
  { base with angular_input_forward := Gen.engine.Step.angular_input_forward' (α := α) base, angular_output_forward := Gen.engine.Step.angular_output_forward' (α := α) base, degree_input_forward := Gen.engine.Step.degree_input_forward' (α := α) base, degree_output_forward := Gen.engine.Step.degree_output_forward' (α := α) base, pipeline_failure := Gen.engine.Step.pipeline_failure' (α := α) base, output_to_metre := Gen.engine.Step.output_to_metre' (α := α) base, unit_projection := Gen.engine.Step.unit_projection' (α := α) base, computes_height := Gen.engine.Step.computes_height' (α := α) base, needs_pipeline_stack := Gen.engine.Step.needs_pipeline_stack' (α := α) base, affine := Gen.engine.Step.affine' (α := α) base, stack_op := Gen.engine.Step.stack_op' (α := α) base, lower_gpu := Gen.engine.Step.lower_gpu' (α := α) base, forward_in_pipeline := Gen.engine.Step.forward_in_pipeline' (α := α) base, inverse_in_pipeline := Gen.engine.Step.inverse_in_pipeline' (α := α) base, forward_batch := Gen.engine.Step.forward_batch' (α := α) base, inverse_batch := Gen.engine.Step.inverse_batch' (α := α) base }

@[nospecialize] def Gen.projections.models.defmodel.is_geographic {α : Type} [Num α] (definition : String) : Bool := Id.run do
  let some (auth, code) := Rs.splitOnce definition (Rs.pChar ':')
    | return true
  match ((Gen.projdb.with_db (α := α)) (fun (connection : (Gen.outside.Connection α)) => (Gen.outside.Connection.query_row (α := α) connection "SELECT 1 FROM projected_crs WHERE auth_name = ?1 AND code = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (_ : (Gen.outside.Row α)) => .ok ()) : (Except Gen.outside.SqlError Unit))) : (Except Gen.projdb.DbFail Unit)) with
  | .ok () =>
    return false
  | .error _ =>
    return true

end ProjModel

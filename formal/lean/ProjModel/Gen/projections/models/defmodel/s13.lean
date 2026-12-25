-- Written by formal/extract from src/projections/models/defmodel.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.models.defmodel.s00
import ProjModel.Gen.projections.models.defmodel.s02
import ProjModel.Gen.projections.models.defmodel_grids.s00
import ProjModel.Gen.projections.models.defmodel_grids.s12
import ProjModel.Gen.projections.models.s09

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.defmodel.build {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let some file := (Gen.engine.Params.text (α := α) params "model").filter (fun (file : String) => !file.isEmpty)
    | throw ((Gen.engine.CreateError.missing (α := α)) "+model= should be specified.")
  let t'1 ← Except.mapError (fun (_ : Gen.engine.CreateError) => (Gen.engine.CreateError.file (α := α)) ("Cannot open " ++ file)) ((Gen.projections.models.read_resource (α := α)) file)
  let bytes := t'1
  if (Int.ofNat bytes.size) > (((10 : Int) * (1024 : Int)) * (1024 : Int)) then
    throw ((Gen.engine.CreateError.file (α := α)) ("File " ++ file ++ " too large"))
  let t'2 ← Except.mapError (fun (_ : Unit) => (Gen.engine.CreateError.file (α := α)) ("Cannot read " ++ file)) (Rs.fromUtf8 bytes)
  let text := t'2
  let t'3 ← Except.mapError (fun (_ : Gen.projections.models.defmodel.DefmodelError) => (Gen.engine.CreateError.file (α := α)) "invalid model: not a deformation model master file") ((Gen.projections.models.defmodel.MasterFile.parse (α := α)) text)
  let master := t'3
  if (master.file_type ≠ "deformation_model_master_file") ∨ (master.format_version ≠ "1.0") then
    throw (Gen.engine.CreateError.IllegalValue "model")
  if (master.components.any (fun (component : (Gen.projections.models.defmodel.Component α)) => (decide (component.displacement ≠ Gen.projections.models.defmodel.Displacement.None)) && (decide (component.spatial_model.model_type ≠ "GeoTIFF")))) = true then
    throw (Gen.engine.CreateError.IllegalValue "model")
  let t'4 ← Except.mapError (fun (_ : Gen.projections.models.defmodel.DefmodelError) => Gen.engine.CreateError.IllegalValue "model") ((Gen.projections.models.defmodel.Evaluator.new (α := α)) master (Gen.projections.models.defmodel_grids.ShiftGridProvider.toGridProvider (α := α) Gen.projections.models.defmodel_grids.ShiftGridProvider.mk) (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth) (Gen.ellipsoid.Ellipsoid.b (α := α) frame.earth))
  let evaluator := t'4
  return Gen.projections.models.defmodel.Model.toStep (α := α) ({ geographic := evaluator.geographic, a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth, evaluator := evaluator } : (Gen.projections.models.defmodel.Model α))

end ProjModel

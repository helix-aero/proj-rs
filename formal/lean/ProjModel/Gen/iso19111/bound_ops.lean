-- Written by formal/extract from src/iso19111/bound_ops.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.bound_ops.datums_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) : Bool :=
  (Option.map (fun (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) => (Gen.iso19111.equiv.datum_equivalent_to_frame (α := α)) right frame) ((Gen.iso19111.equiv.geodetic_frame (α := α)) left)).getD false

def Gen.iso19111.bound_ops.extract_geodetic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic _ => some crs | Gen.iso19111.model.Crs.Projected projected => some (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected)) | _ => none

def Gen.iso19111.bound_ops.operation_source {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Conversion conversion => Gen.iso19111.model.Conversion.source_crs (α := α) conversion | Gen.iso19111.model.CoordinateOperation.Transformation transformation => Gen.iso19111.model.Transformation.source_crs (α := α) transformation | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => Gen.iso19111.model.ConcatenatedOperation.source_crs (α := α) concatenated

def Gen.iso19111.bound_ops.operation_target {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Conversion conversion => Gen.iso19111.model.Conversion.target_crs (α := α) conversion | Gen.iso19111.model.CoordinateOperation.Transformation transformation => Gen.iso19111.model.Transformation.target_crs (α := α) transformation | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => Gen.iso19111.model.ConcatenatedOperation.target_crs (α := α) concatenated

def Gen.iso19111.bound_ops.single_axis_count {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option Int) :=
  match crs with | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => some (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => some (3 : Int) | Gen.iso19111.model.Crs.Projected projected => some (Int.ofNat (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected)).size) | Gen.iso19111.model.Crs.Vertical _ => some (1 : Int) | _ => none

def Gen.iso19111.bound_ops.step_source {α : Type} [Num α] (step : (Gen.iso19111.model.ConcatenatedStep α)) : (Option (Gen.iso19111.model.Crs α)) :=
  if step.reverse = true then (Gen.iso19111.model.CoordinateOperation.target_shared (α := α) step.operation) else (Gen.iso19111.model.CoordinateOperation.source_shared (α := α) step.operation)

def Gen.iso19111.bound_ops.step_target {α : Type} [Num α] (step : (Gen.iso19111.model.ConcatenatedStep α)) : (Option (Gen.iso19111.model.Crs α)) :=
  if step.reverse = true then (Gen.iso19111.model.CoordinateOperation.source_shared (α := α) step.operation) else (Gen.iso19111.model.CoordinateOperation.target_shared (α := α) step.operation)

end ProjModel

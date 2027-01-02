-- Written by formal/extract from src/iso19111/json.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s01
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.json.geographic_dimension {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option Int) :=
  match crs with | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => some (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) | _ => none

@[nospecialize] def Gen.iso19111.json.write_method {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (method : (Gen.iso19111.model.OperationMethod α)) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.key (α := α) writer "name"
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.string (α := α) writer (Gen.iso19111.model.OperationMethod.name' (α := α) method)
  writer := t'6
  if (¬ ((Gen.iso19111.model.OperationMethod.code_space' (α := α) method).isEmpty = true)) ∧ (¬ ((Gen.iso19111.model.OperationMethod.code' (α := α) method).isEmpty = true)) then
    let t'8 := Gen.iso19111.json.write_id_code (α := α) writer (Gen.iso19111.model.OperationMethod.code_space' (α := α) method) (Gen.iso19111.model.OperationMethod.code' (α := α) method)
    writer := t'8
  let t'10 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'10
  return writer

@[nospecialize] def Gen.iso19111.json.dynamic_model {α : Type} [Num α] (datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) : (Option String) :=
  (datum.filter (fun (datum'1 : (Gen.iso19111.model.GeodeticReferenceFrame α)) => (Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch (α := α) datum'1).isSome)).bind (Gen.iso19111.model.GeodeticReferenceFrame.deformation_model' (α := α))

@[nospecialize] def Gen.iso19111.json.epsg_code_of {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option String) :=
  Option.map (fun (identifier : Gen.iso19111.model.Identifier) => Gen.iso19111.model.Identifier.code' (α := α) identifier) (Gen.iso19111.model.Crs.authority_code (α := α) crs "EPSG")

@[nospecialize] def Gen.iso19111.json.operation_ident {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Gen.iso19111.json.Ident :=
  (Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.CoordinateOperation.identifiers (α := α) operation)

end ProjModel

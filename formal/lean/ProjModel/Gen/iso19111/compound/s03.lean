-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.compound.s02
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.compound.qualifier {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : String := Id.run do
  match (Gen.iso19111.factory.geographic_of (α := α)) crs with
  | some geog =>
    if (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog)).size) = (2 : Int) then
      return " (geog2D)"
    else
      return " (geog3D)"
  | _ =>
    pure ()
  match crs with
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) =>
    return " (geocentric)"
  | _ =>
    return ""

@[nospecialize] def Gen.iso19111.compound.is_same_datum_unit_change {α : Type} [Num α] (transformation : (Gen.iso19111.model.Transformation α)) : Bool :=
  (decide ((Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation)) = "1069")) && (!(Rs.contains (Rs.lower (Gen.iso19111.model.Transformation.name (α := α) transformation)) (Rs.pStr "ballpark")))

@[nospecialize] def Gen.iso19111.compound.is_transformation_step {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Transformation transformation => (if (((Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation)) ≠ "9602") ∧ (¬ ((Gen.iso19111.model.Transformation.is_point_motion (α := α) transformation) = true))) then true else (match operation with | _ => false)) | _ => (match operation with | _ => false)

@[nospecialize] def Gen.iso19111.compound.datum_names_used {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Array String) := Id.run do
  let mut names : (Array String) := #[]
  for step in (Gen.iso19111.compound.flat_operations (α := α)) operation do
    if ¬ (((Gen.iso19111.compound.is_transformation_step (α := α)) step) = true) then
      continue
    for crs in #[Gen.iso19111.model.CoordinateOperation.source_crs (α := α) step, Gen.iso19111.model.CoordinateOperation.target_crs (α := α) step].filterMap fun x => x do
      match (Gen.iso19111.equiv.geodetic_frame (α := α)) crs with
      | some frame =>
        let t'1 := !(names.contains (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame))
        names := Rs.setPut (some Rs.cmpS) names (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame)
      | _ =>
        pure ()
  return names

end ProjModel

-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.compound.s00
import ProjModel.Gen.iso19111.compound.s02
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.pipeline.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.compound.proj_based_operation {α : Type} [Num α] (name : String) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) (accuracy : (Option α)) (proj_based : (Gen.iso19111.model.ProjBased α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let operation := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, steps := steps.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => ({ operation := operation, reverse := false } : (Gen.iso19111.model.ConcatenatedStep α))), source := some source, target := some target, accuracy := Option.map (Gen.iso19111.compound.stored_accuracy (α := α)) accuracy, accuracy_text := none, version := none, computed_name := false, source_epoch := none, target_epoch := none, proj_based := some proj_based, interpolation := none } : (Gen.iso19111.model.ConcatenatedOperation α))
  let t'1 ← (Gen.iso19111.model.ConcatenatedOperation.export_to_proj_string (α := α) operation Gen.iso19111.pipeline.ProjLines.Single).toOption
  some (Gen.iso19111.model.CoordinateOperation.Concatenated operation)

def Gen.iso19111.compound.proj_based_horiz_vertical {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let (name, steps) := if ((Gen.iso19111.compound.is_null_offset (α := α)) horizontal) = true then (Gen.iso19111.model.CoordinateOperation.name (α := α) vertical, #[vertical]) else ((Gen.iso19111.model.CoordinateOperation.name (α := α) horizontal) ++ " + " ++ (Gen.iso19111.model.CoordinateOperation.name (α := α) vertical), #[horizontal, vertical])
  let accuracy := (Gen.iso19111.compound.accuracy_sum (α := α)) steps
  let remarks_of := steps
  let t'1 ← (Gen.iso19111.compound.proj_based_operation (α := α)) name source target steps accuracy ({ kind := Gen.iso19111.model.ProjBasedKind.HorizVertical, horizontal := horizontal, vertical := vertical, last := none, interpolation := Gen.iso19111.model.Crs.Geographic geog_dst, inverted := false } : (Gen.iso19111.model.ProjBased α))
  some ((Gen.iso19111.compound.with_remarks (α := α)) t'1 remarks_of)

def Gen.iso19111.compound.datum_names_used {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Array String) := Id.run do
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

def Gen.iso19111.compound.qualifier {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : String := Id.run do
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

end ProjModel

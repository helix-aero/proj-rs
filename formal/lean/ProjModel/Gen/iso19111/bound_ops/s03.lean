-- Written by formal/extract from src/iso19111/bound_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound.s02
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.bound_ops.datums_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) : Bool :=
  (Option.map (fun (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) => (Gen.iso19111.equiv.datum_equivalent_to_frame (α := α)) right frame) ((Gen.iso19111.equiv.geodetic_frame (α := α)) left)).getD false

@[nospecialize] def Gen.iso19111.bound_ops.is_clarke_66_nad27_to_nad83 {α : Type} [Num α] (base_geog : (Gen.iso19111.model.Crs α)) (hub : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : Bool :=
  (((Option.map (fun (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) => (Gen.iso19111.equiv.ellipsoid_equivalent_loose (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) frame) (Gen.iso19111.model.Ellipsoid.clarke_1866 (α := α))) ((Gen.iso19111.equiv.geodetic_frame (α := α)) base_geog)).getD false) && ((Gen.iso19111.equiv.datum_equivalent_to_frame (α := α)) hub (Gen.iso19111.model.GeodeticReferenceFrame.epsg_6326 (α := α)))) && ((Gen.iso19111.equiv.datum_equivalent_to_frame (α := α)) target (Gen.iso19111.model.GeodeticReferenceFrame.epsg_6269 (α := α)))

@[nospecialize] def Gen.iso19111.bound_ops.with_endpoints {α : Type} [Num α] (bound : (Gen.iso19111.model.BoundCRS α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let mut operation := Gen.iso19111.model.BoundCRS.transformation' (α := α) bound
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    let mut transformation := transformation
    let base := Gen.iso19111.model.BoundCRS.source_crs (α := α) bound
    let source := match (base, (Gen.iso19111.bound.extract_geographic (α := α)) base) with | (Gen.iso19111.model.Crs.Projected _, some geographic) => Gen.iso19111.model.Crs.Geographic geographic | _ => base
    if (transformation.source.isNone = true) ∨ ((match transformation.source with | some (Gen.iso19111.model.Crs.Projected _) => true | _ => false) = true) then
      transformation := ({ transformation with source := some source } : (Gen.iso19111.model.Transformation α))
      operation := Gen.iso19111.model.CoordinateOperation.Transformation transformation
    if transformation.target.isNone = true then
      transformation := ({ transformation with target := some (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound) } : (Gen.iso19111.model.Transformation α))
      operation := Gen.iso19111.model.CoordinateOperation.Transformation transformation
  | _ =>
    pure ()
  return operation

end ProjModel

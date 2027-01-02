-- Written by formal/extract from src/iso19111/identify.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.identify.s02
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.identify.datum_equivalent_loose {α : Type} [Num α] (source : (Gen.iso19111.model.ProjectedCRS α)) (candidate : (Gen.iso19111.model.ProjectedCRS α)) : Bool := Id.run do
  let (some left, some right) := ((Gen.iso19111.identify.owning_frame (α := α)) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) source), (Gen.iso19111.identify.owning_frame (α := α)) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) candidate))
    | return false
  let names_match := (((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) right)) || ((decide ((Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) left) = "unknown")) && (decide ((Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) right) = "unnamed")))) || ((decide ((Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) left) = "unnamed")) && (decide ((Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) right) = "unknown")))
  return (((names_match && ((Gen.iso19111.equiv.ellipsoid_parameters_match (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) right))) && ((Gen.iso19111.equiv.meridian_equivalent (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) right))) && ((Gen.iso19111.equiv.same_epoch (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch (α := α) right))) && ((Gen.iso19111.equiv.models_equivalent (α := α)) ((Gen.iso19111.equiv.geodetic_motion (α := α)) left) ((Gen.iso19111.equiv.geodetic_motion (α := α)) right))

end ProjModel

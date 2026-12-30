-- Written by formal/extract from src/iso19111/json_read.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.coordinate_metadata.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.json_read.JsonObject (α : Type) where
  | Ellipsoid (f0 : (Gen.iso19111.model.Ellipsoid α))
  | PrimeMeridian (f0 : (Gen.iso19111.model.PrimeMeridian α))
  | Axis (f0 : (Gen.iso19111.model.Axis α))
  | GeodeticReferenceFrame (f0 : (Gen.iso19111.model.GeodeticReferenceFrame α))
  | VerticalReferenceFrame (f0 : (Gen.iso19111.model.VerticalReferenceFrame α))
  | DatumEnsemble (f0 : (Gen.iso19111.model.DatumEnsemble α))
  | Conversion (f0 : (Gen.iso19111.model.Conversion α))
  | Transformation (f0 : (Gen.iso19111.model.Transformation α))
  | Concatenated (f0 : (Gen.iso19111.model.ConcatenatedOperation α))
  | EngineeringDatum (f0 : (Gen.iso19111.model.EngineeringDatum α))
  | ParametricDatum (f0 : (Gen.iso19111.niche.ParametricDatum α))
  | TemporalDatum (f0 : (Gen.iso19111.niche.TemporalDatum α))
  | CoordinateMetadata (f0 : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α))
  | Crs (f0 : (Gen.iso19111.model.Crs α))
deriving Inhabited

end ProjModel

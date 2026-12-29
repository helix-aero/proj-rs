-- Written by formal/extract from src/iso19111/model.rs, src/iso19111/niche.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.metadata.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.param_codes
import ProjModel.Gen.iso19111.transform_export.s00
import ProjModel.Gen.iso19111.wkt.s00

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

mutual

structure Gen.iso19111.model.BoundCRS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  source : (Gen.iso19111.model.Crs α)
  target : (Gen.iso19111.model.Crs α)
  transformation : (Gen.iso19111.model.CoordinateOperation α)

structure Gen.iso19111.model.CartesianCS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  axes : (Array (Gen.iso19111.model.Axis α))

structure Gen.iso19111.model.CompoundCRS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  components : (Array (Gen.iso19111.model.Crs α))

structure Gen.iso19111.model.ConcatenatedOperation (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  steps : (Array (Gen.iso19111.model.ConcatenatedStep α))
  source : (Option (Gen.iso19111.model.Crs α))
  target : (Option (Gen.iso19111.model.Crs α))
  accuracy : (Option α)
  accuracy_text : (Option String)
  version : (Option String)
  computed_name : Bool
  proj_based : (Option (Gen.iso19111.model.ProjBased α))
  source_epoch : (Option α)
  target_epoch : (Option α)
  interpolation : (Option (Gen.iso19111.model.Crs α))

structure Gen.iso19111.model.ConcatenatedStep (α : Type) where
  operation : (Gen.iso19111.model.CoordinateOperation α)
  reverse : Bool

structure Gen.iso19111.model.Conversion (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  method : (Gen.iso19111.model.OperationMethod α)
  parameters : (Array (Gen.iso19111.model.Parameter α))
  source : (Option (Gen.iso19111.model.Crs α))
  target : (Option (Gen.iso19111.model.Crs α))
  version : (Option String)
  inverted : Bool
  interpolation : (Option (Gen.iso19111.model.Crs α))
  source_epoch : (Option α)
  target_epoch : (Option α)

inductive Gen.iso19111.model.CoordinateOperation (α : Type) where
  | Conversion (f0 : (Gen.iso19111.model.Conversion α))
  | Transformation (f0 : (Gen.iso19111.model.Transformation α))
  | Concatenated (f0 : (Gen.iso19111.model.ConcatenatedOperation α))

inductive Gen.iso19111.model.CoordinateSystem (α : Type) where
  | Ellipsoidal (f0 : (Gen.iso19111.model.EllipsoidalCS α))
  | Cartesian (f0 : (Gen.iso19111.model.CartesianCS α))
  | Vertical (f0 : (Gen.iso19111.model.VerticalCS α))
  | Spherical (f0 : (Gen.iso19111.model.SphericalCS α))
  | Ordinal (f0 : (Gen.iso19111.model.OrdinalCS α))
  | Affine (f0 : (Gen.iso19111.model.CartesianCS α))
  | Temporal (f0 : (Gen.iso19111.niche.TemporalCS α))
  | Parametric (f0 : (Gen.iso19111.niche.ParametricCS α))

inductive Gen.iso19111.model.Crs (α : Type) where
  | Geographic (f0 : (Gen.iso19111.model.GeographicCRS α))
  | Geodetic (f0 : (Gen.iso19111.model.GeodeticCRS α))
  | Projected (f0 : (Gen.iso19111.model.ProjectedCRS α))
  | Vertical (f0 : (Gen.iso19111.model.VerticalCRS α))
  | Compound (f0 : (Gen.iso19111.model.CompoundCRS α))
  | Bound (f0 : (Gen.iso19111.model.BoundCRS α))
  | Engineering (f0 : (Gen.iso19111.model.EngineeringCRS α))
  | DerivedProjected (f0 : (Gen.iso19111.model.DerivedProjectedCRS α))
  | Temporal (f0 : (Gen.iso19111.niche.TemporalCRS α))
  | Parametric (f0 : (Gen.iso19111.niche.ParametricCRS α))
  | Derived (f0 : (Gen.iso19111.niche.DerivedCRS α))

inductive Gen.iso19111.model.Datum (α : Type) where
  | Geodetic (f0 : (Gen.iso19111.model.GeodeticReferenceFrame α))
  | Vertical (f0 : (Gen.iso19111.model.VerticalReferenceFrame α))
  | Engineering (f0 : (Gen.iso19111.model.EngineeringDatum α))

structure Gen.iso19111.model.DatumEnsemble (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  members : (Array (Gen.iso19111.model.Datum α))
  accuracy : α
  accuracy_text : (Option String)

structure Gen.iso19111.model.DerivedProjectedCRS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  base : (Gen.iso19111.model.ProjectedCRS α)
  conversion : (Gen.iso19111.model.Conversion α)
  coordinate_system : (Gen.iso19111.model.CoordinateSystem α)

structure Gen.iso19111.model.Ellipsoid (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  semi_major : (Gen.iso19111.model.Measure α)
  inverse_flattening : (Option α)
  semi_minor : (Option (Gen.iso19111.model.Measure α))
  body : String

structure Gen.iso19111.model.EllipsoidalCS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  axes : (Array (Gen.iso19111.model.Axis α))

structure Gen.iso19111.model.EngineeringCRS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  datum : (Gen.iso19111.model.EngineeringDatum α)
  coordinate_system : (Gen.iso19111.model.CoordinateSystem α)

structure Gen.iso19111.model.EngineeringDatum (α : Type) where
  identified : (Gen.iso19111.model.Identified α)

structure Gen.iso19111.model.GeocentricCRS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))
  ensemble : (Option (Gen.iso19111.model.DatumEnsemble α))
  coordinate_system : (Gen.iso19111.model.CartesianCS α)

inductive Gen.iso19111.model.GeodeticCRS (α : Type) where
  | Geographic (f0 : (Gen.iso19111.model.GeographicCRS α))
  | Geocentric (f0 : (Gen.iso19111.model.GeocentricCRS α))
  | Spherical (f0 : (Gen.iso19111.model.SphericalGeodeticCRS α))

structure Gen.iso19111.model.GeodeticReferenceFrame (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  ellipsoid : (Gen.iso19111.model.Ellipsoid α)
  prime_meridian : (Gen.iso19111.model.PrimeMeridian α)
  frame_epoch : (Option α)
  deformation_model : (Option String)

structure Gen.iso19111.model.GeographicCRS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))
  ensemble : (Option (Gen.iso19111.model.DatumEnsemble α))
  coordinate_system : (Gen.iso19111.model.EllipsoidalCS α)
  implicit_cs : Bool

structure Gen.iso19111.model.GeoidModel (α : Type) where
  name : String
  identifiers : (Array Gen.iso19111.model.Identifier)
  interpolation_crs : (Option (Gen.iso19111.model.Crs α))
  accuracy : (Option α)

structure Gen.iso19111.model.Identified (α : Type) where
  name : String
  identifiers : (Array Gen.iso19111.model.Identifier)
  aliases : (Array String)
  remarks : String
  deprecated : Bool
  domains : (Array (Gen.iso19111.model.ObjectDomain α))
  anchor : (Option String)
  anchor_epoch : (Option α)
  publication_date : (Option String)
  vertical_extent : (Option (Gen.iso19111.model.VerticalExtent α))
  extension_proj4 : (Option String)
  proj_method_override : (Option String)
  original_compound : (Option (Gen.iso19111.model.CompoundCRS α))
  canonical_bound : (Option (Gen.iso19111.model.BoundCRS α))
  allow_non_conformant_wkt1 : Bool
  temporal_start : (Option String)
  temporal_end : (Option String)
  over : Bool

structure Gen.iso19111.model.OperationMethod (α : Type) where
  name : String
  code_space : String
  code : String
  parameters : (Array (Gen.iso19111.model.OperationParameter α))

structure Gen.iso19111.model.OperationParameter (α : Type) where
  identified : (Gen.iso19111.model.Identified α)

structure Gen.iso19111.model.OrdinalCS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  axes : (Array (Gen.iso19111.model.Axis α))

structure Gen.iso19111.model.PrimeMeridian (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  longitude : (Gen.iso19111.model.Measure α)

structure Gen.iso19111.model.ProjBased (α : Type) where
  kind : Gen.iso19111.model.ProjBasedKind
  horizontal : (Gen.iso19111.model.CoordinateOperation α)
  vertical : (Gen.iso19111.model.CoordinateOperation α)
  last : (Option (Gen.iso19111.model.CoordinateOperation α))
  interpolation : (Gen.iso19111.model.Crs α)
  inverted : Bool

structure Gen.iso19111.model.ProjectedCRS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  base : (Gen.iso19111.model.GeodeticCRS α)
  conversion : (Gen.iso19111.model.Conversion α)
  coordinate_system : (Gen.iso19111.model.CartesianCS α)
  implicit_cs : Bool

structure Gen.iso19111.model.SphericalCS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  axes : (Array (Gen.iso19111.model.Axis α))

structure Gen.iso19111.model.SphericalGeodeticCRS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))
  ensemble : (Option (Gen.iso19111.model.DatumEnsemble α))
  coordinate_system : (Gen.iso19111.model.SphericalCS α)

structure Gen.iso19111.model.Transformation (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  method : (Gen.iso19111.model.OperationMethod α)
  parameters : (Array (Gen.iso19111.model.Parameter α))
  source : (Option (Gen.iso19111.model.Crs α))
  target : (Option (Gen.iso19111.model.Crs α))
  interpolation : (Option (Gen.iso19111.model.Crs α))
  accuracy : (Option α)
  accuracy_text : (Option String)
  version : (Option String)
  point_motion : Bool
  forward : (Option (Gen.iso19111.model.ForwardFields α))
  inverted : Bool
  source_epoch : (Option α)
  target_epoch : (Option α)
  ballpark : Bool

structure Gen.iso19111.model.VerticalCRS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  datum : (Option (Gen.iso19111.model.VerticalReferenceFrame α))
  ensemble : (Option (Gen.iso19111.model.DatumEnsemble α))
  coordinate_system : (Gen.iso19111.model.VerticalCS α)
  geoid_models : (Array (Gen.iso19111.model.GeoidModel α))

structure Gen.iso19111.model.VerticalCS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  axis : (Gen.iso19111.model.Axis α)

structure Gen.iso19111.model.VerticalReferenceFrame (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  wkt1_type : String
  frame_epoch : (Option α)
  deformation_model : (Option String)
  realization_method : (Option Gen.iso19111.model.RealizationMethod)

structure Gen.iso19111.niche.DerivedCRS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  base : (Gen.iso19111.model.Crs α)
  conversion : (Gen.iso19111.model.Conversion α)
  coordinate_system : (Gen.iso19111.model.CoordinateSystem α)

structure Gen.iso19111.niche.ParametricCRS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  datum : (Gen.iso19111.niche.ParametricDatum α)
  coordinate_system : (Gen.iso19111.niche.ParametricCS α)

structure Gen.iso19111.niche.ParametricCS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  axis : (Gen.iso19111.model.Axis α)

structure Gen.iso19111.niche.ParametricDatum (α : Type) where
  identified : (Gen.iso19111.model.Identified α)

structure Gen.iso19111.niche.TemporalCRS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  datum : (Gen.iso19111.niche.TemporalDatum α)
  coordinate_system : (Gen.iso19111.niche.TemporalCS α)

structure Gen.iso19111.niche.TemporalCS (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  axis : (Gen.iso19111.model.Axis α)
  kind : Gen.iso19111.niche.TemporalCsKind

structure Gen.iso19111.niche.TemporalDatum (α : Type) where
  identified : (Gen.iso19111.model.Identified α)
  calendar : String
  origin : String

end

instance Gen.iso19111.model.GeoidModel.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.GeoidModel α) := ⟨⟨default, default, default, default⟩⟩
instance Gen.iso19111.model.Identified.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.Identified α) := ⟨⟨default, default, default, default, default, default, default, default, default, default, default, default, default, default, default, default, default, default⟩⟩
instance Gen.iso19111.model.OperationMethod.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.OperationMethod α) := ⟨⟨default, default, default, default⟩⟩
instance Gen.iso19111.model.OperationParameter.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.OperationParameter α) := ⟨⟨default⟩⟩
instance Gen.iso19111.model.OrdinalCS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.OrdinalCS α) := ⟨⟨default, default⟩⟩
instance Gen.iso19111.model.PrimeMeridian.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.PrimeMeridian α) := ⟨⟨default, default⟩⟩
instance Gen.iso19111.model.SphericalCS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.SphericalCS α) := ⟨⟨default, default⟩⟩
instance Gen.iso19111.model.SphericalGeodeticCRS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.SphericalGeodeticCRS α) := ⟨⟨default, default, default, default⟩⟩
instance Gen.iso19111.model.Transformation.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.Transformation α) := ⟨⟨default, default, default, default, default, default, default, default, default, default, default, default, default, default, default⟩⟩
instance Gen.iso19111.model.VerticalCS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.VerticalCS α) := ⟨⟨default, default⟩⟩
instance Gen.iso19111.model.VerticalReferenceFrame.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.VerticalReferenceFrame α) := ⟨⟨default, default, default, default, default⟩⟩
instance Gen.iso19111.niche.ParametricCS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.niche.ParametricCS α) := ⟨⟨default, default⟩⟩
instance Gen.iso19111.niche.ParametricDatum.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.niche.ParametricDatum α) := ⟨⟨default⟩⟩
instance Gen.iso19111.niche.TemporalCS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.niche.TemporalCS α) := ⟨⟨default, default, default⟩⟩
instance Gen.iso19111.niche.TemporalDatum.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.niche.TemporalDatum α) := ⟨⟨default, default, default⟩⟩
instance Gen.iso19111.model.CartesianCS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.CartesianCS α) := ⟨⟨default, default⟩⟩
instance Gen.iso19111.model.CompoundCRS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.CompoundCRS α) := ⟨⟨default, default⟩⟩
instance Gen.iso19111.model.ConcatenatedOperation.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.ConcatenatedOperation α) := ⟨⟨default, default, default, default, default, default, default, default, default, default, default, default⟩⟩
instance Gen.iso19111.model.Conversion.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.Conversion α) := ⟨⟨default, default, default, default, default, default, default, default, default, default⟩⟩
instance Gen.iso19111.model.CoordinateOperation.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.CoordinateOperation α) := ⟨.Conversion default⟩
instance Gen.iso19111.model.CoordinateSystem.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.CoordinateSystem α) := ⟨.Cartesian default⟩
instance Gen.iso19111.model.Crs.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.Crs α) := ⟨.Compound default⟩
instance Gen.iso19111.model.Datum.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.Datum α) := ⟨.Vertical default⟩
instance Gen.iso19111.model.DatumEnsemble.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.DatumEnsemble α) := ⟨⟨default, default, default, default⟩⟩
instance Gen.iso19111.model.Ellipsoid.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.Ellipsoid α) := ⟨⟨default, default, default, default, default⟩⟩
instance Gen.iso19111.model.EllipsoidalCS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.EllipsoidalCS α) := ⟨⟨default, default⟩⟩
instance Gen.iso19111.model.EngineeringDatum.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.EngineeringDatum α) := ⟨⟨default⟩⟩
instance Gen.iso19111.model.GeocentricCRS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.GeocentricCRS α) := ⟨⟨default, default, default, default⟩⟩
instance Gen.iso19111.model.GeodeticCRS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.GeodeticCRS α) := ⟨.Geocentric default⟩
instance Gen.iso19111.model.GeodeticReferenceFrame.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.GeodeticReferenceFrame α) := ⟨⟨default, default, default, default, default⟩⟩
instance Gen.iso19111.model.GeographicCRS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.GeographicCRS α) := ⟨⟨default, default, default, default, default⟩⟩
instance Gen.iso19111.model.ProjBased.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.ProjBased α) := ⟨⟨default, default, default, default, default, default⟩⟩
instance Gen.iso19111.model.ProjectedCRS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.ProjectedCRS α) := ⟨⟨default, default, default, default, default⟩⟩
instance Gen.iso19111.model.VerticalCRS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.VerticalCRS α) := ⟨⟨default, default, default, default, default⟩⟩
instance Gen.iso19111.niche.DerivedCRS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.niche.DerivedCRS α) := ⟨⟨default, default, default, default⟩⟩
instance Gen.iso19111.niche.ParametricCRS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.niche.ParametricCRS α) := ⟨⟨default, default, default⟩⟩
instance Gen.iso19111.niche.TemporalCRS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.niche.TemporalCRS α) := ⟨⟨default, default, default⟩⟩
instance Gen.iso19111.model.BoundCRS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.BoundCRS α) := ⟨⟨default, default, default, default⟩⟩
instance Gen.iso19111.model.ConcatenatedStep.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.ConcatenatedStep α) := ⟨⟨default, default⟩⟩
instance Gen.iso19111.model.DerivedProjectedCRS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.DerivedProjectedCRS α) := ⟨⟨default, default, default, default⟩⟩
instance Gen.iso19111.model.EngineeringCRS.instInhabited {α : Type} [Inhabited α] : Inhabited (Gen.iso19111.model.EngineeringCRS α) := ⟨⟨default, default, default⟩⟩

@[nospecialize] def Gen.iso19111.model.CompoundCRS.domains {α : Type} [Num α] (self : (Gen.iso19111.model.CompoundCRS α)) : (Array (Gen.iso19111.model.ObjectDomain α)) :=
  self.identified.domains

@[nospecialize] def Gen.iso19111.model.GeocentricCRS.domains {α : Type} [Num α] (self : (Gen.iso19111.model.GeocentricCRS α)) : (Array (Gen.iso19111.model.ObjectDomain α)) :=
  self.identified.domains

@[nospecialize] def Gen.iso19111.model.GeographicCRS.domains {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) : (Array (Gen.iso19111.model.ObjectDomain α)) :=
  self.identified.domains

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.domains {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) : (Array (Gen.iso19111.model.ObjectDomain α)) :=
  match self with | Gen.iso19111.model.GeodeticCRS.Geographic crs => Gen.iso19111.model.GeographicCRS.domains (α := α) crs | Gen.iso19111.model.GeodeticCRS.Geocentric crs => Gen.iso19111.model.GeocentricCRS.domains (α := α) crs | Gen.iso19111.model.GeodeticCRS.Spherical crs => crs.identified.domains

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.domains {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : (Array (Gen.iso19111.model.ObjectDomain α)) :=
  self.identified.domains

@[nospecialize] def Gen.iso19111.model.VerticalCRS.domains {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) : (Array (Gen.iso19111.model.ObjectDomain α)) :=
  self.identified.domains

@[nospecialize] def Gen.iso19111.model.Crs.domains {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : (Array (Gen.iso19111.model.ObjectDomain α)) :=
  match self with | Gen.iso19111.model.Crs.Geographic crs => Gen.iso19111.model.GeographicCRS.domains (α := α) crs | Gen.iso19111.model.Crs.Geodetic crs => Gen.iso19111.model.GeodeticCRS.domains (α := α) crs | Gen.iso19111.model.Crs.Projected crs => Gen.iso19111.model.ProjectedCRS.domains (α := α) crs | Gen.iso19111.model.Crs.Vertical crs => Gen.iso19111.model.VerticalCRS.domains (α := α) crs | Gen.iso19111.model.Crs.Compound crs => Gen.iso19111.model.CompoundCRS.domains (α := α) crs | Gen.iso19111.model.Crs.Bound crs => crs.identified.domains | Gen.iso19111.model.Crs.Engineering crs => crs.identified.domains | Gen.iso19111.model.Crs.DerivedProjected crs => crs.identified.domains | Gen.iso19111.model.Crs.Temporal crs => crs.identified.domains | Gen.iso19111.model.Crs.Parametric crs => crs.identified.domains | Gen.iso19111.model.Crs.Derived crs => crs.identified.domains

@[nospecialize] def Gen.iso19111.model.Identified.named {α : Type} [Num α] (name : String) : (Gen.iso19111.model.Identified α) :=
  ({ name := name, identifiers := #[], aliases := #[], remarks := "", deprecated := false, domains := #[], anchor := none, anchor_epoch := none, publication_date := none, vertical_extent := none, extension_proj4 := none, proj_method_override := none, original_compound := none, canonical_bound := none, allow_non_conformant_wkt1 := false, over := false, temporal_start := none, temporal_end := none } : (Gen.iso19111.model.Identified α))

@[nospecialize] def Gen.iso19111.model.Identified.default' {α : Type} [Num α] : (Gen.iso19111.model.Identified α) :=
  (Gen.iso19111.model.Identified.named (α := α)) ""

@[nospecialize] def Gen.iso19111.model.Identified.with_id {α : Type} [Num α] (self : (Gen.iso19111.model.Identified α)) (code_space : String) (code : String) : (Gen.iso19111.model.Identified α) := Id.run do
  let mut self := self
  if (¬ (code_space.isEmpty = true)) ∧ (¬ (code.isEmpty = true)) then
    self := ({ self with identifiers := self.identifiers.push ((Gen.iso19111.model.Identifier.new (α := α)) code_space code) } : (Gen.iso19111.model.Identified α))
  return self

@[nospecialize] def Gen.iso19111.model.BoundCRS.name {α : Type} [Num α] (self : (Gen.iso19111.model.BoundCRS α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.CompoundCRS.name {α : Type} [Num α] (self : (Gen.iso19111.model.CompoundCRS α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.DerivedProjectedCRS.name {α : Type} [Num α] (self : (Gen.iso19111.model.DerivedProjectedCRS α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.EngineeringCRS.name {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringCRS α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.GeocentricCRS.name {α : Type} [Num α] (self : (Gen.iso19111.model.GeocentricCRS α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.GeographicCRS.name {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.name {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) : String :=
  match self with | Gen.iso19111.model.GeodeticCRS.Geographic crs => Gen.iso19111.model.GeographicCRS.name (α := α) crs | Gen.iso19111.model.GeodeticCRS.Geocentric crs => Gen.iso19111.model.GeocentricCRS.name (α := α) crs | Gen.iso19111.model.GeodeticCRS.Spherical crs => crs.identified.name

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.name {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.VerticalCRS.name {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.interpolation_crs {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) : (Option (Gen.iso19111.model.Crs α)) :=
  self.interpolation

@[nospecialize] def Gen.iso19111.model.Conversion.interpolation_crs {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Option (Gen.iso19111.model.Crs α)) :=
  self.interpolation

@[nospecialize] def Gen.iso19111.model.Transformation.interpolation_crs {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Option (Gen.iso19111.model.Crs α)) :=
  self.interpolation

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.source_crs {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) : (Option (Gen.iso19111.model.Crs α)) :=
  self.source

@[nospecialize] def Gen.iso19111.model.Conversion.source_crs {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Option (Gen.iso19111.model.Crs α)) :=
  self.source

@[nospecialize] def Gen.iso19111.model.Transformation.source_crs {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Option (Gen.iso19111.model.Crs α)) :=
  self.source

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.source_crs {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match self with | Gen.iso19111.model.CoordinateOperation.Conversion operation => Gen.iso19111.model.Conversion.source_crs (α := α) operation | Gen.iso19111.model.CoordinateOperation.Transformation operation => Gen.iso19111.model.Transformation.source_crs (α := α) operation | Gen.iso19111.model.CoordinateOperation.Concatenated operation => Gen.iso19111.model.ConcatenatedOperation.source_crs (α := α) operation

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.target_crs {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) : (Option (Gen.iso19111.model.Crs α)) :=
  self.target

@[nospecialize] def Gen.iso19111.model.Conversion.target_crs {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Option (Gen.iso19111.model.Crs α)) :=
  self.target

@[nospecialize] def Gen.iso19111.model.Transformation.target_crs {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Option (Gen.iso19111.model.Crs α)) :=
  self.target

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.target_crs {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match self with | Gen.iso19111.model.CoordinateOperation.Conversion operation => Gen.iso19111.model.Conversion.target_crs (α := α) operation | Gen.iso19111.model.CoordinateOperation.Transformation operation => Gen.iso19111.model.Transformation.target_crs (α := α) operation | Gen.iso19111.model.CoordinateOperation.Concatenated operation => Gen.iso19111.model.ConcatenatedOperation.target_crs (α := α) operation

@[nospecialize] def Gen.iso19111.model.DatumEnsemble.name {α : Type} [Num α] (self : (Gen.iso19111.model.DatumEnsemble α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.Ellipsoid.inverse_flattening' {α : Type} [Num α] (self : (Gen.iso19111.model.Ellipsoid α)) : α := Id.run do
  match self.inverse_flattening with
  | some value =>
    return value
  | _ =>
    pure ()
  match self.semi_minor with
  | some minor =>
    let major := Gen.iso19111.model.Measure.si_value (α := α) self.semi_major
    let minor'4 := Gen.iso19111.model.Measure.si_value (α := α) minor
    if Num.eq major minor'4 then
      return (0.0 : α)
    return major / (major - minor'4)
  | _ =>
    pure ()
  return (0.0 : α)

@[nospecialize] def Gen.iso19111.model.Ellipsoid.name {α : Type} [Num α] (self : (Gen.iso19111.model.Ellipsoid α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.Ellipsoid.semi_major_axis {α : Type} [Num α] (self : (Gen.iso19111.model.Ellipsoid α)) : (Gen.iso19111.model.Measure α) :=
  self.semi_major

@[nospecialize] def Gen.iso19111.model.Ellipsoid.semi_minor_axis {α : Type} [Num α] (self : (Gen.iso19111.model.Ellipsoid α)) : (Option (Gen.iso19111.model.Measure α)) :=
  self.semi_minor

@[nospecialize] def Gen.iso19111.model.Ellipsoid.computed_semi_minor_axis {α : Type} [Num α] (self : (Gen.iso19111.model.Ellipsoid α)) : (Gen.iso19111.model.Measure α) := Id.run do
  match self.semi_minor with
  | some minor =>
    return minor
  | _ =>
    pure ()
  let inverse := Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) self
  let factor := if Num.eq inverse (0.0 : α) then (1.0 : α) else ((1.0 : α) - ((1.0 : α) / inverse))
  return ({ value := self.semi_major.value * factor, unit := self.semi_major.unit } : (Gen.iso19111.model.Measure α))

@[nospecialize] def Gen.iso19111.model.Ellipsoid.declared_inverse_flattening {α : Type} [Num α] (self : (Gen.iso19111.model.Ellipsoid α)) : (Option α) :=
  self.inverse_flattening

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.deformation_model' {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) : (Option String) :=
  self.deformation_model

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) : (Option α) :=
  self.frame_epoch

@[nospecialize] def Gen.iso19111.model.PrimeMeridian.longitude' {α : Type} [Num α] (self : (Gen.iso19111.model.PrimeMeridian α)) : (Gen.iso19111.model.Measure α) :=
  self.longitude

@[nospecialize] def Gen.iso19111.model.PrimeMeridian.name {α : Type} [Num α] (self : (Gen.iso19111.model.PrimeMeridian α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) : (Gen.iso19111.model.Ellipsoid α) :=
  self.ellipsoid

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.name {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) : (Gen.iso19111.model.PrimeMeridian α) :=
  self.prime_meridian

@[nospecialize] def Gen.iso19111.model.DatumEnsemble.members' {α : Type} [Num α] (self : (Gen.iso19111.model.DatumEnsemble α)) : (Array (Gen.iso19111.model.Datum α)) :=
  self.members

@[nospecialize] def Gen.iso19111.model.GeographicCRS.datum' {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) : (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) :=
  self.datum

@[nospecialize] def Gen.iso19111.model.GeographicCRS.datum_ensemble {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) : (Option (Gen.iso19111.model.DatumEnsemble α)) :=
  self.ensemble

@[nospecialize] def Gen.iso19111.model.EllipsoidalCS.axes' {α : Type} [Num α] (self : (Gen.iso19111.model.EllipsoidalCS α)) : (Array (Gen.iso19111.model.Axis α)) :=
  self.axes

@[nospecialize] def Gen.iso19111.model.GeographicCRS.coordinate_system' {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) : (Gen.iso19111.model.EllipsoidalCS α) :=
  self.coordinate_system

@[nospecialize] def Gen.iso19111.model.CartesianCS.axes' {α : Type} [Num α] (self : (Gen.iso19111.model.CartesianCS α)) : (Array (Gen.iso19111.model.Axis α)) :=
  self.axes

@[nospecialize] def Gen.iso19111.model.GeocentricCRS.coordinate_system' {α : Type} [Num α] (self : (Gen.iso19111.model.GeocentricCRS α)) : (Gen.iso19111.model.CartesianCS α) :=
  self.coordinate_system

@[nospecialize] def Gen.iso19111.model.GeocentricCRS.datum' {α : Type} [Num α] (self : (Gen.iso19111.model.GeocentricCRS α)) : (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) :=
  self.datum

@[nospecialize] def Gen.iso19111.model.BoundCRS.source_crs {α : Type} [Num α] (self : (Gen.iso19111.model.BoundCRS α)) : (Gen.iso19111.model.Crs α) :=
  self.source

@[nospecialize] def Gen.iso19111.model.BoundCRS.target_crs {α : Type} [Num α] (self : (Gen.iso19111.model.BoundCRS α)) : (Gen.iso19111.model.Crs α) :=
  self.target

@[nospecialize] def Gen.iso19111.model.BoundCRS.transformation' {α : Type} [Num α] (self : (Gen.iso19111.model.BoundCRS α)) : (Gen.iso19111.model.CoordinateOperation α) :=
  self.transformation

@[nospecialize] def Gen.iso19111.model.CompoundCRS.components' {α : Type} [Num α] (self : (Gen.iso19111.model.CompoundCRS α)) : (Array (Gen.iso19111.model.Crs α)) :=
  self.components

@[nospecialize] def Gen.iso19111.model.Conversion.parameters' {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Array (Gen.iso19111.model.Parameter α)) :=
  self.parameters

@[nospecialize] def Gen.iso19111.model.OperationMethod.inverse_of {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) : (Gen.iso19111.model.OperationMethod α) :=
  ({ name := "Inverse of " ++ self.name, code_space := "INVERSE(" ++ self.code_space ++ ")", code := self.code, parameters := self.parameters } : (Gen.iso19111.model.OperationMethod α))

@[nospecialize] def Gen.iso19111.model.Conversion.exposed_method {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Gen.iso19111.model.OperationMethod α) :=
  if self.inverted = true then (Gen.iso19111.model.OperationMethod.inverse_of (α := α) self.method) else self.method

@[nospecialize] def Gen.iso19111.model.OperationParameter.name {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameter α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.Conversion.method' {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Gen.iso19111.model.OperationMethod α) :=
  self.method

@[nospecialize] def Gen.iso19111.model.Conversion.name {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.OperationMethod.code' {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) : String :=
  self.code

@[nospecialize] def Gen.iso19111.model.CoordinateSystem.axes {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateSystem α)) : (Array (Gen.iso19111.model.Axis α)) :=
  match self with | Gen.iso19111.model.CoordinateSystem.Ellipsoidal cs => cs.axes | Gen.iso19111.model.CoordinateSystem.Cartesian cs => cs.axes | Gen.iso19111.model.CoordinateSystem.Vertical cs => #[cs.axis] | Gen.iso19111.model.CoordinateSystem.Spherical cs => cs.axes | Gen.iso19111.model.CoordinateSystem.Ordinal cs => cs.axes | Gen.iso19111.model.CoordinateSystem.Affine cs => cs.axes | Gen.iso19111.model.CoordinateSystem.Temporal cs => #[cs.axis] | Gen.iso19111.model.CoordinateSystem.Parametric cs => #[cs.axis]

@[nospecialize] def Gen.iso19111.model.Transformation.method' {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Gen.iso19111.model.OperationMethod α) :=
  self.method

@[nospecialize] def Gen.iso19111.model.Transformation.name {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.Transformation.parameters' {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Array (Gen.iso19111.model.Parameter α)) :=
  self.parameters

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.name {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.steps' {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) : (Array (Gen.iso19111.model.ConcatenatedStep α)) :=
  self.steps

@[nospecialize] def Gen.iso19111.model.ConcatenatedStep.operation' {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedStep α)) : (Gen.iso19111.model.CoordinateOperation α) :=
  self.operation

@[nospecialize] def Gen.iso19111.model.DerivedProjectedCRS.base_crs {α : Type} [Num α] (self : (Gen.iso19111.model.DerivedProjectedCRS α)) : (Gen.iso19111.model.ProjectedCRS α) :=
  self.base

@[nospecialize] def Gen.iso19111.model.DerivedProjectedCRS.coordinate_system' {α : Type} [Num α] (self : (Gen.iso19111.model.DerivedProjectedCRS α)) : (Gen.iso19111.model.CoordinateSystem α) :=
  self.coordinate_system

@[nospecialize] def Gen.iso19111.model.DerivedProjectedCRS.deriving_conversion {α : Type} [Num α] (self : (Gen.iso19111.model.DerivedProjectedCRS α)) : (Gen.iso19111.model.Conversion α) :=
  self.conversion

@[nospecialize] def Gen.iso19111.model.EngineeringDatum.name {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringDatum α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.EngineeringCRS.coordinate_system' {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringCRS α)) : (Gen.iso19111.model.CoordinateSystem α) :=
  self.coordinate_system

@[nospecialize] def Gen.iso19111.model.EngineeringCRS.datum' {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringCRS α)) : (Gen.iso19111.model.EngineeringDatum α) :=
  self.datum

@[nospecialize] def Gen.iso19111.model.EngineeringDatum.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringDatum α)) (other : (Gen.iso19111.model.EngineeringDatum α)) : Bool :=
  (Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.EngineeringDatum.name (α := α) self) (Gen.iso19111.model.EngineeringDatum.name (α := α) other)

@[nospecialize] def Gen.iso19111.model.OperationMethod.named_code {α : Type} [Num α] (name : String) (code_space : String) (code : String) : (Gen.iso19111.model.OperationMethod α) :=
  ({ name := name, code_space := code_space, code := code, parameters := #[] } : (Gen.iso19111.model.OperationMethod α))

@[nospecialize] def Gen.iso19111.model.GeographicCRS.ellipsoid {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) : (Option (Gen.iso19111.model.Ellipsoid α)) := Id.run do
  match self.datum with
  | some datum =>
    return some (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) datum)
  | _ =>
    pure ()
  return self.ensemble.bind (fun (ensemble : (Gen.iso19111.model.DatumEnsemble α)) => (Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble).findSome? (fun (member : (Gen.iso19111.model.Datum α)) => match member with | Gen.iso19111.model.Datum.Geodetic frame => some (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) frame) | _ => none))

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.ellipsoid {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) : (Option (Gen.iso19111.model.Ellipsoid α)) :=
  match self with | Gen.iso19111.model.GeodeticCRS.Geographic crs => Gen.iso19111.model.GeographicCRS.ellipsoid (α := α) crs | Gen.iso19111.model.GeodeticCRS.Geocentric crs => (Option.map (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α)) (Gen.iso19111.model.GeocentricCRS.datum' (α := α) crs)).or (crs.ensemble.bind (fun (ensemble : (Gen.iso19111.model.DatumEnsemble α)) => (Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble).findSome? (fun (member : (Gen.iso19111.model.Datum α)) => match member with | Gen.iso19111.model.Datum.Geodetic frame => some (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) frame) | _ => none))) | Gen.iso19111.model.GeodeticCRS.Spherical crs => Option.map (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α)) crs.datum

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.base_crs {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : (Gen.iso19111.model.GeodeticCRS α) :=
  self.base

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.deriving_conversion {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : (Gen.iso19111.model.Conversion α) :=
  self.conversion

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.coordinate_system' {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : (Gen.iso19111.model.CartesianCS α) :=
  self.coordinate_system

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.deformation_model' {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) : (Option String) :=
  self.deformation_model

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.frame_reference_epoch {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) : (Option α) :=
  self.frame_epoch

@[nospecialize] def Gen.iso19111.model.VerticalCRS.datum' {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) : (Option (Gen.iso19111.model.VerticalReferenceFrame α)) :=
  self.datum

@[nospecialize] def Gen.iso19111.model.VerticalCRS.datum_ensemble {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) : (Option (Gen.iso19111.model.DatumEnsemble α)) :=
  self.ensemble

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.name {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) : String :=
  self.identified.name

@[nospecialize] def Gen.iso19111.model.VerticalCRS.coordinate_system' {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) : (Gen.iso19111.model.VerticalCS α) :=
  self.coordinate_system

@[nospecialize] def Gen.iso19111.model.VerticalCS.axis' {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCS α)) : (Gen.iso19111.model.Axis α) :=
  self.axis

@[nospecialize] def Gen.iso19111.model.ConcatenatedStep.is_reverse {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedStep α)) : Bool :=
  self.reverse

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.name {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : String :=
  match self with | Gen.iso19111.model.CoordinateOperation.Conversion operation => Gen.iso19111.model.Conversion.name (α := α) operation | Gen.iso19111.model.CoordinateOperation.Transformation operation => Gen.iso19111.model.Transformation.name (α := α) operation | Gen.iso19111.model.CoordinateOperation.Concatenated operation => Gen.iso19111.model.ConcatenatedOperation.name (α := α) operation

@[nospecialize] def Gen.iso19111.model.Crs.share {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  self

@[nospecialize] def Gen.iso19111.model.Conversion.with_endpoints {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Conversion α) := Id.run do
  let mut self := self
  self := ({ self with source := some (Gen.iso19111.model.Crs.share (α := α) source) } : (Gen.iso19111.model.Conversion α))
  self := ({ self with target := some (Gen.iso19111.model.Crs.share (α := α) target) } : (Gen.iso19111.model.Conversion α))
  return self

@[nospecialize] def Gen.iso19111.model.OperationMethod.code_space' {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) : String :=
  self.code_space

@[nospecialize] def Gen.iso19111.model.OperationMethod.create {α : Type} [Num α] (name : String) (parameters : (Array (Gen.iso19111.model.OperationParameter α))) : (Gen.iso19111.model.OperationMethod α) :=
  ({ name := name, code_space := "", code := "", parameters := parameters } : (Gen.iso19111.model.OperationMethod α))

@[nospecialize] def Gen.iso19111.model.OperationMethod.proj_based {α : Type} [Num α] (text : String) : (Gen.iso19111.model.OperationMethod α) :=
  (Gen.iso19111.model.OperationMethod.create (α := α)) ("PROJ-based operation method: " ++ text) #[]

@[nospecialize] def Gen.iso19111.model.OperationMethod.proj_based_text {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) : (Option String) :=
  (Rs.stripPrefix self.name (Rs.pStr "PROJ-based operation method: ")).or (Rs.stripPrefix self.name (Rs.pStr "PROJ-based operation method (approximate): "))

@[nospecialize] def Gen.iso19111.model.Transformation.has_translation_inverse {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : Bool :=
  match Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) self.method.code with | .ok 1031 | .ok 9603 | .ok 9604 | .ok 9605 | .ok 9601 | .ok 9619 | .ok 9660 | .ok 9618 | .ok 9616 | .ok 9656 => true | _ => false

@[nospecialize] def Gen.iso19111.model.Transformation.invert_unit_factor {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Gen.iso19111.model.Transformation α) := Id.run do
  let mut self := self
  for t'2 in Rs.rangeI 0 (Int.ofNat self.parameters.size) do
    let t'5 := t'2
    match Gen.iso19111.model.Parameter.value' (α := α) (Rs.idx self.parameters t'5) with
    | Gen.iso19111.model.ParameterValue.Measure measure =>
      let factor := Gen.iso19111.model.Measure.si_value (α := α) measure
      let reciprocal := if Num.eq factor (0.0 : α) then (0.0 : α) else ((1.0 : α) / factor)
      self := ({ self with parameters := Rs.setIdx self.parameters t'5 ({ (Rs.idx self.parameters t'5) with value := (Gen.iso19111.model.ParameterValue.scale (α := α)) reciprocal } : (Gen.iso19111.model.Parameter α)) } : (Gen.iso19111.model.Transformation α))
    | _ =>
      pure ()
  return self

@[nospecialize] def Gen.iso19111.model.OperationMethod.name' {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) : String :=
  self.name

@[nospecialize] def Gen.iso19111.model.Transformation.is_built_from_exports {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : Bool :=
  decide ((Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) self)) = (Gen.iso19111.transform_export.PROJ_BASED_METHOD (α := α) : String))

@[nospecialize] def Gen.iso19111.model.Transformation.negate_values {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Gen.iso19111.model.Transformation α) := Id.run do
  let mut self := self
  for t'2 in Rs.rangeI 0 (Int.ofNat self.parameters.size) do
    let t'5 := t'2
    match (Rs.idx self.parameters t'5).value with
    | Gen.iso19111.model.ParameterValue.Measure measure =>
      let mut measure := measure
      measure := ({ measure with value := (0.0 : α) - measure.value } : (Gen.iso19111.model.Measure α))
      self := ({ self with parameters := Rs.setIdx self.parameters t'5 ({ (Rs.idx self.parameters t'5) with value := Gen.iso19111.model.ParameterValue.Measure measure } : (Gen.iso19111.model.Parameter α)) } : (Gen.iso19111.model.Transformation α))
    | _ =>
      pure ()
  return self

@[nospecialize] def Gen.iso19111.model.Transformation.set_accuracy_zero {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Gen.iso19111.model.Transformation α) := Id.run do
  let mut self := self
  self := ({ self with accuracy := some (0.0 : α) } : (Gen.iso19111.model.Transformation α))
  self := ({ self with accuracy_text := some "0" } : (Gen.iso19111.model.Transformation α))
  return self

@[nospecialize] def Gen.iso19111.model.Parameter.epsg_code {α : Type} [Num α] (self : (Gen.iso19111.model.Parameter α)) : Int := Id.run do
  if (Rs.eqIgnoreCase (Gen.iso19111.model.Parameter.code_space' (α := α) self) "EPSG") = true then
    match Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.Parameter.code' (α := α) self) with
    | .ok code =>
      return code
    | _ =>
      pure ()
  let name := Gen.iso19111.model.Parameter.name' (α := α) self
  match (Gen.iso19111.param_codes.PARAM_NAME_CODES (α := α) : (Array (String × Int))).find? (fun ((known, _) : (String × Int)) => (Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) name known) with
  | some (_, code) =>
    return code
  | _ =>
    pure ()
  if ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) name "Latitude of origin") = true then
    return (8801 : Int)
  if ((Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) name "Scale factor") = true then
    return (8805 : Int)
  return (0 : Int)

@[nospecialize] def Gen.iso19111.model.CompoundCRS.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.CompoundCRS α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.GeocentricCRS.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.GeocentricCRS α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.GeographicCRS.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) : (Array Gen.iso19111.model.Identifier) :=
  match self with | Gen.iso19111.model.GeodeticCRS.Geographic crs => Gen.iso19111.model.GeographicCRS.identifiers (α := α) crs | Gen.iso19111.model.GeodeticCRS.Geocentric crs => Gen.iso19111.model.GeocentricCRS.identifiers (α := α) crs | Gen.iso19111.model.GeodeticCRS.Spherical crs => crs.identified.identifiers

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.VerticalCRS.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.Crs.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : (Array Gen.iso19111.model.Identifier) :=
  match self with | Gen.iso19111.model.Crs.Geographic crs => Gen.iso19111.model.GeographicCRS.identifiers (α := α) crs | Gen.iso19111.model.Crs.Geodetic crs => Gen.iso19111.model.GeodeticCRS.identifiers (α := α) crs | Gen.iso19111.model.Crs.Projected crs => Gen.iso19111.model.ProjectedCRS.identifiers (α := α) crs | Gen.iso19111.model.Crs.Vertical crs => Gen.iso19111.model.VerticalCRS.identifiers (α := α) crs | Gen.iso19111.model.Crs.Compound crs => Gen.iso19111.model.CompoundCRS.identifiers (α := α) crs | Gen.iso19111.model.Crs.Bound crs => crs.identified.identifiers | Gen.iso19111.model.Crs.Engineering crs => crs.identified.identifiers | Gen.iso19111.model.Crs.DerivedProjected crs => crs.identified.identifiers | Gen.iso19111.model.Crs.Temporal crs => crs.identified.identifiers | Gen.iso19111.model.Crs.Parametric crs => crs.identified.identifiers | Gen.iso19111.model.Crs.Derived crs => crs.identified.identifiers

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.accuracy' {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) : (Option α) :=
  self.accuracy

@[nospecialize] def Gen.iso19111.model.Transformation.accuracy' {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Option α) :=
  self.accuracy

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.accuracy {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : (Option α) :=
  match self with | Gen.iso19111.model.CoordinateOperation.Conversion _ => none | Gen.iso19111.model.CoordinateOperation.Transformation operation => Gen.iso19111.model.Transformation.accuracy' (α := α) operation | Gen.iso19111.model.CoordinateOperation.Concatenated operation => Gen.iso19111.model.ConcatenatedOperation.accuracy' (α := α) operation

@[nospecialize] def Gen.iso19111.model.Crs.identified_mut {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Identified α) :=
  match self with | Gen.iso19111.model.Crs.Geographic crs => crs.identified | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) => crs.identified | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs) => crs.identified | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs) => crs.identified | Gen.iso19111.model.Crs.Projected crs => crs.identified | Gen.iso19111.model.Crs.Vertical crs => crs.identified | Gen.iso19111.model.Crs.Compound crs => crs.identified | Gen.iso19111.model.Crs.Bound crs => crs.identified | Gen.iso19111.model.Crs.Engineering crs => crs.identified | Gen.iso19111.model.Crs.DerivedProjected crs => crs.identified | Gen.iso19111.model.Crs.Temporal crs => crs.identified | Gen.iso19111.model.Crs.Parametric crs => crs.identified | Gen.iso19111.model.Crs.Derived crs => crs.identified

@[nospecialize] def Gen.iso19111.model.Crs.with_canonical_bound {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (bound : (Gen.iso19111.model.BoundCRS α)) : (Gen.iso19111.model.Crs α) := Id.run do
  let mut self := self
  let t'1 := ({ (Gen.iso19111.model.Crs.identified_mut (α := α) self) with canonical_bound := some bound } : (Gen.iso19111.model.Identified α))
  let t'3 := t'1
  match self with
  | Gen.iso19111.model.Crs.Geographic crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.GeographicCRS α))
    self := Gen.iso19111.model.Crs.Geographic crs
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.GeographicCRS α))
    self := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs)
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs) =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.GeocentricCRS α))
    self := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs)
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs) =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.SphericalGeodeticCRS α))
    self := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs)
  | Gen.iso19111.model.Crs.Projected crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.ProjectedCRS α))
    self := Gen.iso19111.model.Crs.Projected crs
  | Gen.iso19111.model.Crs.Vertical crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.VerticalCRS α))
    self := Gen.iso19111.model.Crs.Vertical crs
  | Gen.iso19111.model.Crs.Compound crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.CompoundCRS α))
    self := Gen.iso19111.model.Crs.Compound crs
  | Gen.iso19111.model.Crs.Bound crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.BoundCRS α))
    self := Gen.iso19111.model.Crs.Bound crs
  | Gen.iso19111.model.Crs.Engineering crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.EngineeringCRS α))
    self := Gen.iso19111.model.Crs.Engineering crs
  | Gen.iso19111.model.Crs.DerivedProjected crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.DerivedProjectedCRS α))
    self := Gen.iso19111.model.Crs.DerivedProjected crs
  | Gen.iso19111.model.Crs.Temporal crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.niche.TemporalCRS α))
    self := Gen.iso19111.model.Crs.Temporal crs
  | Gen.iso19111.model.Crs.Parametric crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.niche.ParametricCRS α))
    self := Gen.iso19111.model.Crs.Parametric crs
  | Gen.iso19111.model.Crs.Derived crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.niche.DerivedCRS α))
    self := Gen.iso19111.model.Crs.Derived crs
  return self

@[nospecialize] def Gen.iso19111.model.BoundCRS.base_crs_with_canonical_bound_crs {α : Type} [Num α] (self : (Gen.iso19111.model.BoundCRS α)) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.model.Crs.with_canonical_bound (α := α) self.source self

@[nospecialize] def Gen.iso19111.model.CoordinateSystem.wkt2_type {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateSystem α)) : String :=
  match self with | Gen.iso19111.model.CoordinateSystem.Ellipsoidal _ => "ellipsoidal" | Gen.iso19111.model.CoordinateSystem.Cartesian _ => "Cartesian" | Gen.iso19111.model.CoordinateSystem.Vertical _ => "vertical" | Gen.iso19111.model.CoordinateSystem.Spherical _ => "spherical" | Gen.iso19111.model.CoordinateSystem.Ordinal _ => "ordinal" | Gen.iso19111.model.CoordinateSystem.Affine _ => "affine" | Gen.iso19111.model.CoordinateSystem.Temporal cs => (match cs.kind with | Gen.iso19111.niche.TemporalCsKind.DateTime => "TemporalDateTime" | Gen.iso19111.niche.TemporalCsKind.Count => "TemporalCount" | Gen.iso19111.niche.TemporalCsKind.Measure => "TemporalMeasure") | Gen.iso19111.model.CoordinateSystem.Parametric _ => "parametric"

@[nospecialize] def Gen.iso19111.model.Conversion.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.Transformation.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : (Array Gen.iso19111.model.Identifier) :=
  match self with | Gen.iso19111.model.CoordinateOperation.Conversion operation => Gen.iso19111.model.Conversion.identifiers (α := α) operation | Gen.iso19111.model.CoordinateOperation.Transformation operation => Gen.iso19111.model.Transformation.identifiers (α := α) operation | Gen.iso19111.model.CoordinateOperation.Concatenated operation => operation.identified.identifiers

@[nospecialize] def Gen.iso19111.model.DatumEnsemble.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.DatumEnsemble α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.Ellipsoid.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.Ellipsoid α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.EngineeringDatum.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringDatum α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.PrimeMeridian.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.PrimeMeridian α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.datum {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) : (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) :=
  match self with | Gen.iso19111.model.GeodeticCRS.Geographic crs => Gen.iso19111.model.GeographicCRS.datum' (α := α) crs | Gen.iso19111.model.GeodeticCRS.Geocentric crs => Gen.iso19111.model.GeocentricCRS.datum' (α := α) crs | Gen.iso19111.model.GeodeticCRS.Spherical crs => crs.datum

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.datum_ensemble {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) : (Option (Gen.iso19111.model.DatumEnsemble α)) :=
  match self with | Gen.iso19111.model.GeodeticCRS.Geographic crs => Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) crs | Gen.iso19111.model.GeodeticCRS.Geocentric crs => crs.ensemble | Gen.iso19111.model.GeodeticCRS.Spherical crs => crs.ensemble

@[nospecialize] def Gen.iso19111.model.Transformation.is_point_motion {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : Bool :=
  self.point_motion

@[nospecialize] def Gen.iso19111.model.Crs.vertical_frame.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.VerticalReferenceFrame α))) (self : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.VerticalReferenceFrame α)) :=
  match self with | Gen.iso19111.model.Crs.Vertical crs => Gen.iso19111.model.VerticalCRS.datum' (α := α) crs | Gen.iso19111.model.Crs.Compound crs => (Gen.iso19111.model.CompoundCRS.components' (α := α) crs).findSome? (rec') | Gen.iso19111.model.Crs.Bound crs => rec' (Gen.iso19111.model.BoundCRS.source_crs (α := α) crs) | _ => none

@[nospecialize] def Gen.iso19111.model.Crs.vertical_frame.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.VerticalReferenceFrame α)) :=
  match n with
  | 0 => fun self => default
  | n + 1 => fun self => Gen.iso19111.model.Crs.vertical_frame.once (α := α) (Gen.iso19111.model.Crs.vertical_frame.deep (α := α) n) self

@[nospecialize] def Gen.iso19111.model.Crs.vertical_frame {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.VerticalReferenceFrame α)) :=
  Gen.iso19111.model.Crs.vertical_frame.once (α := α) (Gen.iso19111.model.Crs.vertical_frame.deep (α := α) Rs.loopFuel) self

@[nospecialize] def Gen.iso19111.model.Ellipsoid.flattened {α : Type} [Num α] (name : String) (code : String) (major : α) (inverse_flattening : α) : (Gen.iso19111.model.Ellipsoid α) :=
  ({ identified := Gen.iso19111.model.Identified.with_id (α := α) ((Gen.iso19111.model.Identified.named (α := α)) name) "EPSG" code, semi_major := ({ value := major, unit := Gen.iso19111.model.UnitOfMeasure.metre (α := α) } : (Gen.iso19111.model.Measure α)), inverse_flattening := some inverse_flattening, semi_minor := none, body := "Earth" } : (Gen.iso19111.model.Ellipsoid α))

@[nospecialize] def Gen.iso19111.model.Ellipsoid.wgs84 {α : Type} [Num α] : (Gen.iso19111.model.Ellipsoid α) :=
  (Gen.iso19111.model.Ellipsoid.flattened (α := α)) "WGS 84" "7030" (6378137.0 : α) (298.257223563 : α)

@[nospecialize] def Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.EllipsoidalCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Latitude" "lat" "north" unit, (Gen.iso19111.model.Axis.new (α := α)) "Longitude" "lon" "east" unit] } : (Gen.iso19111.model.EllipsoidalCS α))

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.create {α : Type} [Num α] (name : String) (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) (prime_meridian : (Gen.iso19111.model.PrimeMeridian α)) : (Gen.iso19111.model.GeodeticReferenceFrame α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, ellipsoid := ellipsoid, prime_meridian := prime_meridian, frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.GeodeticReferenceFrame α))

@[nospecialize] def Gen.iso19111.model.PrimeMeridian.greenwich {α : Type} [Num α] : (Gen.iso19111.model.PrimeMeridian α) :=
  ({ identified := Gen.iso19111.model.Identified.with_id (α := α) ((Gen.iso19111.model.Identified.named (α := α)) "Greenwich") "EPSG" "8901", longitude := ({ value := (0.0 : α), unit := Gen.iso19111.model.UnitOfMeasure.degree (α := α) } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.PrimeMeridian α))

@[nospecialize] def Gen.iso19111.model.BoundCRS.identified_mut {α : Type} [Num α] (self : (Gen.iso19111.model.BoundCRS α)) : (Gen.iso19111.model.Identified α) :=
  self.identified

@[nospecialize] def Gen.iso19111.model.GeographicCRS.promote_to_3d {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  if (Int.ofNat self.coordinate_system.axes.size) ≠ (2 : Int) then
    return self
  let mut crs := self
  crs := ({ crs with coordinate_system := ({ crs.coordinate_system with axes := crs.coordinate_system.axes.push ((Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" "up" (Gen.iso19111.model.UnitOfMeasure.metre (α := α))) } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  return crs

@[nospecialize] def Gen.iso19111.model.Crs.from_GeodeticCRS {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) : (Gen.iso19111.model.Crs α) :=
  match crs with | Gen.iso19111.model.GeodeticCRS.Geographic crs'1 => Gen.iso19111.model.Crs.Geographic crs'1 | other => Gen.iso19111.model.Crs.Geodetic other

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.epsg {α : Type} [Num α] (name : String) (code : String) (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) (prime_meridian : (Gen.iso19111.model.PrimeMeridian α)) : (Gen.iso19111.model.GeodeticReferenceFrame α) :=
  ({ identified := Gen.iso19111.model.Identified.with_id (α := α) ((Gen.iso19111.model.Identified.named (α := α)) name) "EPSG" code, ellipsoid := ellipsoid, prime_meridian := prime_meridian, frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.GeodeticReferenceFrame α))

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.epsg_6326 {α : Type} [Num α] : (Gen.iso19111.model.GeodeticReferenceFrame α) :=
  (Gen.iso19111.model.GeodeticReferenceFrame.epsg (α := α)) "World Geodetic System 1984" "6326" (Gen.iso19111.model.Ellipsoid.wgs84 (α := α)) (Gen.iso19111.model.PrimeMeridian.greenwich (α := α))

@[nospecialize] def Gen.iso19111.model.GeographicCRS.from_datum {α : Type} [Num α] (name : String) (code : String) (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) (coordinate_system : (Gen.iso19111.model.EllipsoidalCS α)) : (Gen.iso19111.model.GeographicCRS α) :=
  ({ identified := Gen.iso19111.model.Identified.with_id (α := α) ((Gen.iso19111.model.Identified.named (α := α)) name) "EPSG" code, datum := some datum, ensemble := none, coordinate_system := coordinate_system, implicit_cs := false } : (Gen.iso19111.model.GeographicCRS α))

@[nospecialize] def Gen.iso19111.model.GeographicCRS.epsg_4326 {α : Type} [Num α] : (Gen.iso19111.model.GeographicCRS α) :=
  (Gen.iso19111.model.GeographicCRS.from_datum (α := α)) "WGS 84" "4326" (Gen.iso19111.model.GeodeticReferenceFrame.epsg_6326 (α := α)) ((Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))

@[nospecialize] def Gen.iso19111.model.Ellipsoid.celestial_body {α : Type} [Num α] (self : (Gen.iso19111.model.Ellipsoid α)) : String :=
  self.body

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.coordinate_system {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) : (Gen.iso19111.model.CoordinateSystem α) :=
  match self with | Gen.iso19111.model.GeodeticCRS.Geographic crs => Gen.iso19111.model.CoordinateSystem.Ellipsoidal crs.coordinate_system | Gen.iso19111.model.GeodeticCRS.Geocentric crs => Gen.iso19111.model.CoordinateSystem.Cartesian crs.coordinate_system | Gen.iso19111.model.GeodeticCRS.Spherical crs => Gen.iso19111.model.CoordinateSystem.Spherical crs.coordinate_system

@[nospecialize] def Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude_height {α : Type} [Num α] (angular : (Gen.iso19111.model.UnitOfMeasure α)) (linear : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.EllipsoidalCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Latitude" "lat" "north" angular, (Gen.iso19111.model.Axis.new (α := α)) "Longitude" "lon" "east" angular, (Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" "up" linear] } : (Gen.iso19111.model.EllipsoidalCS α))

@[nospecialize] def Gen.iso19111.model.GeographicCRS.epsg_4979 {α : Type} [Num α] : (Gen.iso19111.model.GeographicCRS α) :=
  (Gen.iso19111.model.GeographicCRS.from_datum (α := α)) "WGS 84" "4979" (Gen.iso19111.model.GeodeticReferenceFrame.epsg_6326 (α := α)) ((Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude_height (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)) (Gen.iso19111.model.UnitOfMeasure.metre (α := α)))

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.named {α : Type} [Num α] (name : String) : (Gen.iso19111.model.VerticalReferenceFrame α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, wkt1_type := "2005", frame_epoch := none, deformation_model := none, realization_method := none } : (Gen.iso19111.model.VerticalReferenceFrame α))

@[nospecialize] def Gen.iso19111.model.CartesianCS.create_geocentric {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.CartesianCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Geocentric X" "X" "geocentricX" unit, (Gen.iso19111.model.Axis.new (α := α)) "Geocentric Y" "Y" "geocentricY" unit, (Gen.iso19111.model.Axis.new (α := α)) "Geocentric Z" "Z" "geocentricZ" unit] } : (Gen.iso19111.model.CartesianCS α))

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.epsg_4978 {α : Type} [Num α] : (Gen.iso19111.model.GeodeticCRS α) :=
  Gen.iso19111.model.GeodeticCRS.Geocentric ({ identified := Gen.iso19111.model.Identified.with_id (α := α) ((Gen.iso19111.model.Identified.named (α := α)) "WGS 84") "EPSG" "4978", datum := some (Gen.iso19111.model.GeodeticReferenceFrame.epsg_6326 (α := α)), ensemble := none, coordinate_system := (Gen.iso19111.model.CartesianCS.create_geocentric (α := α)) (Gen.iso19111.model.UnitOfMeasure.metre (α := α)) } : (Gen.iso19111.model.GeocentricCRS α))

@[nospecialize] def Gen.iso19111.model.Ellipsoid.create {α : Type} [Num α] (name : String) (semi_major : (Gen.iso19111.model.Measure α)) (shape : (Gen.iso19111.model.EllipsoidShape α)) (celestial_body : String) : (Gen.iso19111.model.Ellipsoid α) :=
  (let (inverse_flattening, semi_minor) := (let t'1 := shape; match t'1 with | Gen.iso19111.model.EllipsoidShape.Sphere => (none, none) | Gen.iso19111.model.EllipsoidShape.InverseFlattening part__2 => (if (Num.eq part__2 (0.0 : α)) then (none, none) else (match t'1 with | Gen.iso19111.model.EllipsoidShape.InverseFlattening rf => (some rf, none) | Gen.iso19111.model.EllipsoidShape.SemiMinorAxis minor => (none, some minor) | _ => default)) | _ => (match t'1 with | Gen.iso19111.model.EllipsoidShape.InverseFlattening rf => (some rf, none) | Gen.iso19111.model.EllipsoidShape.SemiMinorAxis minor => (none, some minor) | _ => default)); ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, semi_major := semi_major, inverse_flattening := inverse_flattening, semi_minor := semi_minor, body := celestial_body } : (Gen.iso19111.model.Ellipsoid α)))

@[nospecialize] def Gen.iso19111.model.Ellipsoid.create_flattened_sphere {α : Type} [Num α] (name : String) (semi_major_metre : α) (inverse_flattening : α) : (Gen.iso19111.model.Ellipsoid α) :=
  (Gen.iso19111.model.Ellipsoid.create (α := α)) name ((Gen.iso19111.model.Measure.length (α := α)) semi_major_metre) (Gen.iso19111.model.EllipsoidShape.InverseFlattening inverse_flattening) "Earth"

@[nospecialize] def Gen.iso19111.model.Ellipsoid.create_two_axis {α : Type} [Num α] (name : String) (semi_major_metre : α) (semi_minor_metre : α) : (Gen.iso19111.model.Ellipsoid α) :=
  (Gen.iso19111.model.Ellipsoid.create (α := α)) name ((Gen.iso19111.model.Measure.length (α := α)) semi_major_metre) (Gen.iso19111.model.EllipsoidShape.SemiMinorAxis ((Gen.iso19111.model.Measure.length (α := α)) semi_minor_metre)) "Earth"

@[nospecialize] def Gen.iso19111.model.Ellipsoid.two_axis {α : Type} [Num α] (name : String) (code : String) (major : α) (minor : α) : (Gen.iso19111.model.Ellipsoid α) :=
  ({ identified := Gen.iso19111.model.Identified.with_id (α := α) ((Gen.iso19111.model.Identified.named (α := α)) name) "EPSG" code, semi_major := ({ value := major, unit := Gen.iso19111.model.UnitOfMeasure.metre (α := α) } : (Gen.iso19111.model.Measure α)), inverse_flattening := none, semi_minor := some ({ value := minor, unit := Gen.iso19111.model.UnitOfMeasure.metre (α := α) } : (Gen.iso19111.model.Measure α)), body := "Earth" } : (Gen.iso19111.model.Ellipsoid α))

@[nospecialize] def Gen.iso19111.model.Ellipsoid.clarke_1866 {α : Type} [Num α] : (Gen.iso19111.model.Ellipsoid α) :=
  (Gen.iso19111.model.Ellipsoid.two_axis (α := α)) "Clarke 1866" "7008" (6378206.4 : α) (6356583.8 : α)

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.epsg_6267 {α : Type} [Num α] : (Gen.iso19111.model.GeodeticReferenceFrame α) :=
  (Gen.iso19111.model.GeodeticReferenceFrame.epsg (α := α)) "North American Datum 1927" "6267" (Gen.iso19111.model.Ellipsoid.clarke_1866 (α := α)) (Gen.iso19111.model.PrimeMeridian.greenwich (α := α))

@[nospecialize] def Gen.iso19111.model.Ellipsoid.grs80 {α : Type} [Num α] : (Gen.iso19111.model.Ellipsoid α) :=
  (Gen.iso19111.model.Ellipsoid.flattened (α := α)) "GRS 1980" "7019" (6378137.0 : α) (298.257222101 : α)

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.epsg_6269 {α : Type} [Num α] : (Gen.iso19111.model.GeodeticReferenceFrame α) :=
  (Gen.iso19111.model.GeodeticReferenceFrame.epsg (α := α)) "North American Datum 1983" "6269" (Gen.iso19111.model.Ellipsoid.grs80 (α := α)) (Gen.iso19111.model.PrimeMeridian.greenwich (α := α))

@[nospecialize] def Gen.iso19111.model.PrimeMeridian.paris {α : Type} [Num α] : (Gen.iso19111.model.PrimeMeridian α) :=
  ({ identified := Gen.iso19111.model.Identified.with_id (α := α) ((Gen.iso19111.model.Identified.named (α := α)) "Paris") "EPSG" "8903", longitude := ({ value := (2.5969213 : α), unit := Gen.iso19111.model.UnitOfMeasure.grad (α := α) } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.PrimeMeridian α))

@[nospecialize] def Gen.iso19111.model.SphericalCS.axes' {α : Type} [Num α] (self : (Gen.iso19111.model.SphericalCS α)) : (Array (Gen.iso19111.model.Axis α)) :=
  self.axes

@[nospecialize] def Gen.iso19111.model.Ellipsoid.is_sphere {α : Type} [Num α] (self : (Gen.iso19111.model.Ellipsoid α)) : Bool := Id.run do
  match self.semi_minor with
  | some minor =>
    let major := Gen.iso19111.model.Measure.si_value (α := α) self.semi_major
    return decide ((Num.abs ((Gen.iso19111.model.Measure.si_value (α := α) minor) - major)) ≤ ((1.0e-10 : α) * (Num.abs major)))
  | _ =>
    pure ()
  return !(match self.inverse_flattening with | some rf => (if (¬ Num.eq rf (0.0 : α)) then true else (match self.inverse_flattening with | _ => false)) | _ => (match self.inverse_flattening with | _ => false))

@[nospecialize] def Gen.iso19111.model.Conversion.is_popular_visualisation_mercator {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : Bool :=
  Rs.eqIgnoreCase (Gen.iso19111.model.Conversion.name (α := α) self) "Popular Visualisation Mercator"

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.anchor_epoch {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) : (Option α) :=
  self.identified.anchor_epoch

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.anchor_epoch {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) : (Option α) :=
  self.identified.anchor_epoch

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.domains {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : (Array (Gen.iso19111.model.ObjectDomain α)) :=
  match self with | Gen.iso19111.model.CoordinateOperation.Conversion operation => operation.identified.domains | Gen.iso19111.model.CoordinateOperation.Transformation operation => operation.identified.domains | Gen.iso19111.model.CoordinateOperation.Concatenated operation => operation.identified.domains

@[nospecialize] def Gen.iso19111.model.GeographicCRS.create {α : Type} [Num α] (name : String) (datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) (ensemble : (Option (Gen.iso19111.model.DatumEnsemble α))) (coordinate_system : (Gen.iso19111.model.EllipsoidalCS α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeographicCRS α)) := do
  match (datum, ensemble) with
  | (none, none) =>
    throw (Gen.iso19111.model.FactoryError.Invalid "a geographic CRS needs a datum or a datum ensemble")
  | (some _, some _) =>
    throw (Gen.iso19111.model.FactoryError.Invalid "a geographic CRS cannot carry both a datum and a datum ensemble")
  | (none, some ensemble'1) =>
    if (ensemble'1.members.any (fun (member : (Gen.iso19111.model.Datum α)) => !(match member with | Gen.iso19111.model.Datum.Geodetic _ => true | _ => false))) = true then
      throw (Gen.iso19111.model.FactoryError.Invalid "a geographic CRS ensemble must contain geodetic datums")
  | (some _, none) =>
    pure ()
  return ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system, implicit_cs := false } : (Gen.iso19111.model.GeographicCRS α))

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.iso19111.model.CoordinateOperation α)), Bool) (self : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  match self with | Gen.iso19111.model.CoordinateOperation.Conversion _ => false | Gen.iso19111.model.CoordinateOperation.Transformation operation => operation.ballpark || (Rs.contains (Rs.lower (Gen.iso19111.model.Transformation.name (α := α) operation)) (Rs.pStr "ballpark")) | Gen.iso19111.model.CoordinateOperation.Concatenated operation => operation.steps.any (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => rec' step.operation)

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.iso19111.model.CoordinateOperation α)), Bool :=
  match n with
  | 0 => fun self => default
  | n + 1 => fun self => Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation.once (α := α) (Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation.deep (α := α) n) self

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation.once (α := α) (Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation.deep (α := α) Rs.loopFuel) self

@[nospecialize] def Gen.iso19111.model.GeoidModel.name' {α : Type} [Num α] (self : (Gen.iso19111.model.GeoidModel α)) : String :=
  self.name

@[nospecialize] def Gen.iso19111.model.VerticalCRS.geoid_models' {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) : (Array (Gen.iso19111.model.GeoidModel α)) :=
  self.geoid_models

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.remarks {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : String :=
  match self with | Gen.iso19111.model.CoordinateOperation.Conversion operation => operation.identified.remarks | Gen.iso19111.model.CoordinateOperation.Transformation operation => operation.identified.remarks | Gen.iso19111.model.CoordinateOperation.Concatenated operation => operation.identified.remarks

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.source_shared {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match self with | Gen.iso19111.model.CoordinateOperation.Conversion operation => operation.source | Gen.iso19111.model.CoordinateOperation.Transformation operation => operation.source | Gen.iso19111.model.CoordinateOperation.Concatenated operation => operation.source

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.target_shared {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match self with | Gen.iso19111.model.CoordinateOperation.Conversion operation => operation.target | Gen.iso19111.model.CoordinateOperation.Transformation operation => operation.target | Gen.iso19111.model.CoordinateOperation.Concatenated operation => operation.target

@[nospecialize] def Gen.iso19111.model.Crs.authority_code {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (authority : String) : (Option Gen.iso19111.model.Identifier) :=
  (Gen.iso19111.model.Crs.identifiers (α := α) self).find? (fun (identifier : Gen.iso19111.model.Identifier) => Rs.eqIgnoreCase identifier.code_space authority)

@[nospecialize] def Gen.iso19111.model.DatumEnsemble.as_datum {α : Type} [Num α] (self : (Gen.iso19111.model.DatumEnsemble α)) : (Option (Gen.iso19111.model.Datum α)) := do
  let t'1 ← Rs.getO self.members 0
  let member := t'1
  let mut identified := self.identified
  identified := ({ identified with anchor := none } : (Gen.iso19111.model.Identified α))
  identified := ({ identified with anchor_epoch := none } : (Gen.iso19111.model.Identified α))
  match member with
  | Gen.iso19111.model.Datum.Geodetic frame =>
    match (Gen.iso19111.model.ensemble_name_as_datum (α := α)) identified.name with
    | some name =>
      identified := ({ identified with name := name } : (Gen.iso19111.model.Identified α))
    | _ =>
      pure ()
    some (Gen.iso19111.model.Datum.Geodetic ({ identified := identified, ellipsoid := frame.ellipsoid, prime_meridian := frame.prime_meridian, frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.GeodeticReferenceFrame α)))
  | Gen.iso19111.model.Datum.Vertical _ =>
    some (Gen.iso19111.model.Datum.Vertical ({ realization_method := none, identified := identified, wkt1_type := "2005", frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.VerticalReferenceFrame α)))
  | Gen.iso19111.model.Datum.Engineering _ =>
    none

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.realization_method' {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) : (Option Gen.iso19111.model.RealizationMethod) :=
  self.realization_method

@[nospecialize] def Gen.iso19111.model.EngineeringCRS.demote_to_2d {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringCRS α)) : (Gen.iso19111.model.EngineeringCRS α) := Id.run do
  let t'1 := Rs.slice (Gen.iso19111.model.CoordinateSystem.axes (α := α) self.coordinate_system) (0 : Int) (Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) self.coordinate_system).size)
  if ¬ ((t'1.size = 3)) then
    return self
  let first := Rs.idx t'1 0
  let second := Rs.idx t'1 1
  return ({ identified := (Gen.iso19111.model.Identified.named (α := α)) (Gen.iso19111.model.EngineeringCRS.name (α := α) self), datum := self.datum, coordinate_system := Gen.iso19111.model.CoordinateSystem.Cartesian ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[first, second] } : (Gen.iso19111.model.CartesianCS α)) } : (Gen.iso19111.model.EngineeringCRS α))

@[nospecialize] def Gen.iso19111.model.VerticalCS.create_gravity_related_height {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.VerticalCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := (Gen.iso19111.model.Axis.new (α := α)) "Gravity-related height" "H" "up" unit } : (Gen.iso19111.model.VerticalCS α))

@[nospecialize] def Gen.iso19111.model.EllipsoidalCS.create_longitude_latitude {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.EllipsoidalCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Longitude" "lon" "east" unit, (Gen.iso19111.model.Axis.new (α := α)) "Latitude" "lat" "north" unit] } : (Gen.iso19111.model.EllipsoidalCS α))

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.publication_date {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) : (Option String) :=
  self.identified.publication_date

@[nospecialize] def Gen.iso19111.model.Crs.remarks {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : String :=
  match self with | Gen.iso19111.model.Crs.Geographic crs => crs.identified.remarks | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) => crs.identified.remarks | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs) => crs.identified.remarks | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs) => crs.identified.remarks | Gen.iso19111.model.Crs.Projected crs => crs.identified.remarks | Gen.iso19111.model.Crs.Vertical crs => crs.identified.remarks | Gen.iso19111.model.Crs.Compound crs => crs.identified.remarks | Gen.iso19111.model.Crs.Bound crs => crs.identified.remarks | Gen.iso19111.model.Crs.Engineering crs => crs.identified.remarks | Gen.iso19111.model.Crs.DerivedProjected crs => crs.identified.remarks | Gen.iso19111.model.Crs.Temporal crs => crs.identified.remarks | Gen.iso19111.model.Crs.Parametric crs => crs.identified.remarks | Gen.iso19111.model.Crs.Derived crs => crs.identified.remarks

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.domains {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) : (Array (Gen.iso19111.model.ObjectDomain α)) :=
  self.identified.domains

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.epochs {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : ((Option α) × (Option α)) :=
  match self with | Gen.iso19111.model.CoordinateOperation.Conversion operation => (operation.source_epoch, operation.target_epoch) | Gen.iso19111.model.CoordinateOperation.Transformation operation => (operation.source_epoch, operation.target_epoch) | Gen.iso19111.model.CoordinateOperation.Concatenated operation => (operation.source_epoch, operation.target_epoch)

@[nospecialize] def Gen.iso19111.model.Transformation.requires_per_coordinate_input_time {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : Bool :=
  (let code := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) self.method.code).toOption.getD (0 : Int); let name := Rs.lower self.method.name; ((Rs.contains name (Rs.pStr "time dependent")) || (Rs.contains name (Rs.pStr "time-dependent"))) || ((decide (self.method.code_space = "EPSG")) && (decide ((1053 : Int) ≤ code) && decide (code ≤ (1058 : Int)))))

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.has_west_south_axes {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : Bool :=
  (match Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) self)) with | "9819" | "1042" => true | _ => false) && (let part__1 := Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) self); if ((part__1.size = 2)) ∧ (let first := Rs.idx part__1 0; let second := Rs.idx part__1 1; (((Gen.iso19111.model.Axis.direction' (α := α) first) = "west") ∧ ((Gen.iso19111.model.Axis.direction' (α := α) second) = "south"))) then (let first := Rs.idx part__1 0; let second := Rs.idx part__1 1; true) else (match Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) self) with | _ => false))

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.prime_meridian {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) : (Option (Gen.iso19111.model.PrimeMeridian α)) :=
  (Option.map (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α)) (Gen.iso19111.model.GeodeticCRS.datum (α := α) self)).or ((Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) self).bind (fun (ensemble : (Gen.iso19111.model.DatumEnsemble α)) => (Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble).findSome? (fun (member : (Gen.iso19111.model.Datum α)) => match member with | Gen.iso19111.model.Datum.Geodetic frame => some (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) frame) | _ => none)))

@[nospecialize] def Gen.iso19111.model.Crs.identified {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Identified α) :=
  match self with | Gen.iso19111.model.Crs.Geographic crs => crs.identified | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) => crs.identified | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs) => crs.identified | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs) => crs.identified | Gen.iso19111.model.Crs.Projected crs => crs.identified | Gen.iso19111.model.Crs.Vertical crs => crs.identified | Gen.iso19111.model.Crs.Compound crs => crs.identified | Gen.iso19111.model.Crs.Bound crs => crs.identified | Gen.iso19111.model.Crs.Engineering crs => crs.identified | Gen.iso19111.model.Crs.DerivedProjected crs => crs.identified | Gen.iso19111.model.Crs.Temporal crs => crs.identified | Gen.iso19111.model.Crs.Parametric crs => crs.identified | Gen.iso19111.model.Crs.Derived crs => crs.identified

@[nospecialize] def Gen.iso19111.model.Crs.canonical_bound_crs {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.BoundCRS α)) :=
  (Gen.iso19111.model.Crs.identified (α := α) self).canonical_bound

@[nospecialize] def Gen.iso19111.model.CartesianCS.create_allowing_mixed_units {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CartesianCS α)) := do
  if ((Int.ofNat axes.size) ≠ (2 : Int)) ∧ ((Int.ofNat axes.size) ≠ (3 : Int)) then
    throw (Gen.iso19111.model.FactoryError.Invalid "a cartesian coordinate system has 2 or 3 axes")
  return ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.CartesianCS α))

@[nospecialize] def Gen.iso19111.model.Conversion.create_with_method {α : Type} [Num α] (method_name : String) (method_code_space : String) (method_code : String) (parameters : (Array (Gen.iso19111.model.Parameter α))) : (Gen.iso19111.model.Conversion α) :=
  ({ source_epoch := none, target_epoch := none, identified := (Gen.iso19111.model.Identified.named (α := α)) "", method := (Gen.iso19111.model.OperationMethod.named_code (α := α)) method_name method_code_space method_code, parameters := parameters, source := none, target := none, version := none, inverted := false, interpolation := none } : (Gen.iso19111.model.Conversion α))

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.create {α : Type} [Num α] (name : String) (base : (Gen.iso19111.model.GeodeticCRS α)) (conversion : (Gen.iso19111.model.Conversion α)) (coordinate_system : (Gen.iso19111.model.CartesianCS α)) : (Gen.iso19111.model.ProjectedCRS α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, base := base, conversion := conversion, coordinate_system := coordinate_system, implicit_cs := false } : (Gen.iso19111.model.ProjectedCRS α))

@[nospecialize] def Gen.iso19111.model.CartesianCS.create_easting_northing {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.CartesianCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Easting" "E" "east" unit, (Gen.iso19111.model.Axis.new (α := α)) "Northing" "N" "north" unit] } : (Gen.iso19111.model.CartesianCS α))

@[nospecialize] def Gen.iso19111.model.CartesianCS.create_north_pole_easting_south_northing_south {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.CartesianCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[Gen.iso19111.model.Axis.with_meridian (α := α) ((Gen.iso19111.model.Axis.new (α := α)) "Easting" "E" "south" unit) ((Gen.iso19111.model.Meridian.create (α := α)) ((Gen.iso19111.model.Measure.angle (α := α)) (90.0 : α))), Gen.iso19111.model.Axis.with_meridian (α := α) ((Gen.iso19111.model.Axis.new (α := α)) "Northing" "N" "south" unit) ((Gen.iso19111.model.Meridian.create (α := α)) ((Gen.iso19111.model.Measure.angle (α := α)) (180.0 : α)))] } : (Gen.iso19111.model.CartesianCS α))

@[nospecialize] def Gen.iso19111.model.CartesianCS.create_south_pole_easting_north_northing_north {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.CartesianCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[Gen.iso19111.model.Axis.with_meridian (α := α) ((Gen.iso19111.model.Axis.new (α := α)) "Easting" "E" "north" unit) ((Gen.iso19111.model.Meridian.create (α := α)) ((Gen.iso19111.model.Measure.angle (α := α)) (90.0 : α))), Gen.iso19111.model.Axis.with_meridian (α := α) ((Gen.iso19111.model.Axis.new (α := α)) "Northing" "N" "north" unit) ((Gen.iso19111.model.Meridian.create (α := α)) ((Gen.iso19111.model.Measure.angle (α := α)) (0.0 : α)))] } : (Gen.iso19111.model.CartesianCS α))

@[nospecialize] def Gen.iso19111.model.CartesianCS.create {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CartesianCS α)) := do
  if ((Int.ofNat axes.size) = (2 : Int)) ∨ ((Int.ofNat axes.size) = (3 : Int)) then
    let first := Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Rs.idx axes (0 : Int)).unit
    if (axes.any (fun (axis : (Gen.iso19111.model.Axis α)) => decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) axis.unit) ≠ first))) = true then
      throw (Gen.iso19111.model.FactoryError.Invalid "invalid coordinate system: cartesian axes use different units")
  (Gen.iso19111.model.CartesianCS.create_allowing_mixed_units (α := α)) axes

@[nospecialize] def Gen.iso19111.model.BoundCRS.source_crs_mut {α : Type} [Num α] (self : (Gen.iso19111.model.BoundCRS α)) : (Gen.iso19111.model.Crs α) :=
  self.source

@[nospecialize] def Gen.iso19111.model.ellipsoidal_height_geographic {α : Type} [Num α] (horizontal : (Gen.iso19111.model.GeographicCRS α)) (vertical : (Gen.iso19111.model.VerticalCRS α)) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let axis := Gen.iso19111.model.VerticalCS.axis' (α := α) vertical.coordinate_system
  let mut promoted := horizontal
  promoted := ({ promoted with identified := ({ promoted.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
  let metre_up := ((decide ((Gen.iso19111.model.Axis.direction' (α := α) axis) = "up")) && (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) = Gen.iso19111.model.UnitKind.Linear))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) - (1.0 : α))) < (1.0e-12 : α)))
  if ¬ (metre_up = true) then
    promoted := ({ promoted with identified := ({ promoted.identified with name := (Gen.iso19111.model.GeographicCRS.name (α := α) horizontal) ++ " (" ++ (Gen.iso19111.model.VerticalCRS.name (α := α) vertical) ++ ")" } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
  promoted := ({ promoted with coordinate_system := ({ promoted.coordinate_system with axes := promoted.coordinate_system.axes.push ((Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" (Gen.iso19111.model.Axis.direction' (α := α) axis) (Gen.iso19111.model.Axis.unit' (α := α) axis)) } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  return promoted

@[nospecialize] def Gen.iso19111.model.set_non_conformant_wkt1.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Gen.iso19111.model.Crs α)) (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) := Id.run do
  let mut crs := crs
  match crs with
  | Gen.iso19111.model.Crs.Geographic geographic =>
    let mut geographic := geographic
    geographic := ({ geographic with identified := ({ geographic.identified with allow_non_conformant_wkt1 := true } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
    crs := Gen.iso19111.model.Crs.Geographic geographic
  | Gen.iso19111.model.Crs.Projected projected =>
    let mut projected := projected
    projected := ({ projected with identified := ({ projected.identified with allow_non_conformant_wkt1 := true } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ProjectedCRS α))
    crs := Gen.iso19111.model.Crs.Projected projected
  | Gen.iso19111.model.Crs.Bound bound =>
    let t'5 := rec' bound.source
  | _ =>
    pure ()
  return crs

@[nospecialize] def Gen.iso19111.model.set_non_conformant_wkt1.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Gen.iso19111.model.Crs α) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.model.set_non_conformant_wkt1.once (α := α) (Gen.iso19111.model.set_non_conformant_wkt1.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.model.set_non_conformant_wkt1 {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.model.set_non_conformant_wkt1.once (α := α) (Gen.iso19111.model.set_non_conformant_wkt1.deep (α := α) Rs.loopFuel) crs

@[nospecialize] def Gen.iso19111.model.EllipsoidalCS.create_longitude_latitude_height {α : Type} [Num α] (angular : (Gen.iso19111.model.UnitOfMeasure α)) (linear : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.EllipsoidalCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Longitude" "lon" "east" angular, (Gen.iso19111.model.Axis.new (α := α)) "Latitude" "lat" "north" angular, (Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" "up" linear] } : (Gen.iso19111.model.EllipsoidalCS α))

@[nospecialize] def Gen.iso19111.model.DerivedProjectedCRS.create {α : Type} [Num α] (name : String) (base : (Gen.iso19111.model.ProjectedCRS α)) (conversion : (Gen.iso19111.model.Conversion α)) (coordinate_system : (Gen.iso19111.model.CoordinateSystem α)) : (Gen.iso19111.model.DerivedProjectedCRS α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, base := base, conversion := conversion, coordinate_system := coordinate_system } : (Gen.iso19111.model.DerivedProjectedCRS α))

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.create {α : Type} [Num α] (name : String) (datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) (ensemble : (Option (Gen.iso19111.model.DatumEnsemble α))) (cs : (Gen.iso19111.model.CoordinateSystem α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)) := do
  match (datum, ensemble) with
  | (none, none) =>
    throw (Gen.iso19111.model.FactoryError.Invalid "One of Datum or DatumEnsemble should be defined")
  | (some _, some _) =>
    throw (Gen.iso19111.model.FactoryError.Invalid "Datum and DatumEnsemble should not be defined")
  | _ =>
    pure ()
  match ensemble with
  | some ensemble'1 =>
    if ¬ ((match Rs.getO (Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble'1) 0 with | some (Gen.iso19111.model.Datum.Geodetic _) => true | _ => false) = true) then
      throw (Gen.iso19111.model.FactoryError.Invalid "Ensemble should contain GeodeticReferenceFrame")
  | _ =>
    pure ()
  let identified := (Gen.iso19111.model.Identified.named (α := α)) name
  let mut t'4 : (Gen.iso19111.model.GeodeticCRS α) := default
  match cs with
  | Gen.iso19111.model.CoordinateSystem.Ellipsoidal coordinate_system =>
    t'4 := Gen.iso19111.model.GeodeticCRS.Geographic ({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system, implicit_cs := false } : (Gen.iso19111.model.GeographicCRS α))
  | Gen.iso19111.model.CoordinateSystem.Cartesian coordinate_system =>
    t'4 := Gen.iso19111.model.GeodeticCRS.Geocentric ({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system } : (Gen.iso19111.model.GeocentricCRS α))
  | Gen.iso19111.model.CoordinateSystem.Spherical coordinate_system =>
    t'4 := Gen.iso19111.model.GeodeticCRS.Spherical ({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system } : (Gen.iso19111.model.SphericalGeodeticCRS α))
  | _ =>
    throw (Gen.iso19111.model.FactoryError.Invalid "a geodetic CRS uses an ellipsoidal, cartesian, or spherical coordinate system")
  let crs := t'4
  return crs

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.with_identifier {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) (code_space : String) (code : String) : (Gen.iso19111.model.ProjectedCRS α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with identifiers := self.identified.identifiers.push ((Gen.iso19111.model.Identifier.new (α := α)) code_space code) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ProjectedCRS α))
  return self

@[nospecialize] def Gen.iso19111.model.CoordinateSystem.identified {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateSystem α)) : (Gen.iso19111.model.Identified α) :=
  match self with | Gen.iso19111.model.CoordinateSystem.Ellipsoidal cs => cs.identified | Gen.iso19111.model.CoordinateSystem.Cartesian cs => cs.identified | Gen.iso19111.model.CoordinateSystem.Vertical cs => cs.identified | Gen.iso19111.model.CoordinateSystem.Spherical cs => cs.identified | Gen.iso19111.model.CoordinateSystem.Ordinal cs => cs.identified | Gen.iso19111.model.CoordinateSystem.Affine cs => cs.identified | Gen.iso19111.model.CoordinateSystem.Temporal cs => cs.identified | Gen.iso19111.model.CoordinateSystem.Parametric cs => cs.identified

@[nospecialize] def Gen.iso19111.model.CoordinateSystem.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateSystem α)) : (Array Gen.iso19111.model.Identifier) :=
  (Gen.iso19111.model.CoordinateSystem.identified (α := α) self).identifiers

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.anchor {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) : (Option String) :=
  self.identified.anchor

@[nospecialize] def Gen.iso19111.model.DatumEnsemble.positional_accuracy {α : Type} [Num α] (self : (Gen.iso19111.model.DatumEnsemble α)) : α :=
  self.accuracy

@[nospecialize] def Gen.iso19111.model.EngineeringCRS.domains {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringCRS α)) : (Array (Gen.iso19111.model.ObjectDomain α)) :=
  self.identified.domains

@[nospecialize] def Gen.iso19111.model.EngineeringCRS.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringCRS α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.EngineeringDatum.anchor_definition {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringDatum α)) : (Option String) :=
  self.identified.anchor

@[nospecialize] def Gen.iso19111.model.GeoidModel.identifiers' {α : Type} [Num α] (self : (Gen.iso19111.model.GeoidModel α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identifiers

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.anchor {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) : (Option String) :=
  self.identified.anchor

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.accuracy_text' {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) : (Option String) :=
  self.accuracy_text.or (Option.map (fun (value : α) => (Gen.iso19111.wkt.format_g (α := α)) value (15 : Int)) self.accuracy)

@[nospecialize] def Gen.iso19111.model.step_end {α : Type} [Num α] (step : (Option (Gen.iso19111.model.ConcatenatedStep α))) (side : Gen.iso19111.model.StepSide) : (Option (Gen.iso19111.model.Crs α)) := do
  let mut t'1 : ((Option (Gen.iso19111.model.Crs α)) × (Option (Gen.iso19111.model.Crs α))) := default
  let t'2 ← step
  match t'2.operation with
  | Gen.iso19111.model.CoordinateOperation.Conversion operation =>
    t'1 := (Gen.iso19111.model.Conversion.source_crs (α := α) operation, Gen.iso19111.model.Conversion.target_crs (α := α) operation)
  | Gen.iso19111.model.CoordinateOperation.Transformation operation =>
    t'1 := (Gen.iso19111.model.Transformation.source_crs (α := α) operation, Gen.iso19111.model.Transformation.target_crs (α := α) operation)
  | Gen.iso19111.model.CoordinateOperation.Concatenated operation =>
    t'1 := (Gen.iso19111.model.ConcatenatedOperation.source_crs (α := α) operation, Gen.iso19111.model.ConcatenatedOperation.target_crs (α := α) operation)
  let (source, target) := t'1
  match side with
  | Gen.iso19111.model.StepSide.Source =>
    source
  | Gen.iso19111.model.StepSide.Target =>
    target

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.crs_pair {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) : (Option ((Gen.iso19111.model.Crs α) × (Gen.iso19111.model.Crs α))) := do
  let t'2 ← ((Gen.iso19111.model.ConcatenatedOperation.source_crs (α := α) self).or (do
          let t'1 ← Rs.getO self.steps 0
          let step := t'1
          let side := if step.reverse = true then Gen.iso19111.model.StepSide.Target else Gen.iso19111.model.StepSide.Source
          (Gen.iso19111.model.step_end (α := α)) (some step) side))
  let source := t'2
  let t'4 ← ((Gen.iso19111.model.ConcatenatedOperation.target_crs (α := α) self).or (do
          let t'3 ← self.steps.back?
          let step := t'3
          let side := if step.reverse = true then Gen.iso19111.model.StepSide.Source else Gen.iso19111.model.StepSide.Target
          (Gen.iso19111.model.step_end (α := α)) (some step) side))
  let target := t'4
  some (source, target)

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.is_proj_based {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) : Bool :=
  (self.proj_based.isSome && self.source.isSome) && self.target.isSome

@[nospecialize] def Gen.iso19111.model.OperationMethod.inverse {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) : (Gen.iso19111.model.OperationMethod α) := Id.run do
  let mut inverse := self
  inverse := ({ inverse with name := match Rs.stripPrefix self.name (Rs.pStr "Inverse of ") with | some rest => rest | none => "Inverse of " ++ self.name } : (Gen.iso19111.model.OperationMethod α))
  if ¬ (inverse.code_space.isEmpty = true) then
    inverse := ({ inverse with code_space := (Gen.iso19111.buildop.inverse_code_space (α := α)) self.code_space } : (Gen.iso19111.model.OperationMethod α))
  return inverse

@[nospecialize] def Gen.iso19111.model.Datum.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.Datum α)) : (Array Gen.iso19111.model.Identifier) :=
  match self with | Gen.iso19111.model.Datum.Geodetic datum => Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) datum | Gen.iso19111.model.Datum.Vertical datum => Gen.iso19111.model.VerticalReferenceFrame.identifiers (α := α) datum | Gen.iso19111.model.Datum.Engineering datum => Gen.iso19111.model.EngineeringDatum.identifiers (α := α) datum

@[nospecialize] def Gen.iso19111.model.Datum.name {α : Type} [Num α] (self : (Gen.iso19111.model.Datum α)) : String :=
  match self with | Gen.iso19111.model.Datum.Geodetic datum => Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) datum | Gen.iso19111.model.Datum.Vertical datum => Gen.iso19111.model.VerticalReferenceFrame.name (α := α) datum | Gen.iso19111.model.Datum.Engineering datum => Gen.iso19111.model.EngineeringDatum.name (α := α) datum

@[nospecialize] def Gen.iso19111.model.GeographicCRS.epsg_4267 {α : Type} [Num α] : (Gen.iso19111.model.GeographicCRS α) :=
  (Gen.iso19111.model.GeographicCRS.from_datum (α := α)) "NAD27" "4267" (Gen.iso19111.model.GeodeticReferenceFrame.epsg_6267 (α := α)) ((Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))

@[nospecialize] def Gen.iso19111.model.GeographicCRS.epsg_4269 {α : Type} [Num α] : (Gen.iso19111.model.GeographicCRS α) :=
  (Gen.iso19111.model.GeographicCRS.from_datum (α := α)) "NAD83" "4269" (Gen.iso19111.model.GeodeticReferenceFrame.epsg_6269 (α := α)) ((Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.accuracy_text {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : (Option String) :=
  match self with | Gen.iso19111.model.CoordinateOperation.Transformation operation => operation.accuracy_text | Gen.iso19111.model.CoordinateOperation.Conversion _ | Gen.iso19111.model.CoordinateOperation.Concatenated _ => none

@[nospecialize] def Gen.iso19111.model.OperationMethod.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) : (Array Gen.iso19111.model.Identifier) :=
  if self.code.isEmpty = true then #[] else #[(Gen.iso19111.model.Identifier.new (α := α)) self.code_space self.code]

@[nospecialize] def Gen.iso19111.model.OperationParameter.create {α : Type} [Num α] (name : String) : (Gen.iso19111.model.OperationParameter α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name } : (Gen.iso19111.model.OperationParameter α))

@[nospecialize] def Gen.iso19111.model.Crs.is_deprecated {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : Bool :=
  match self with | Gen.iso19111.model.Crs.Geographic crs => crs.identified.deprecated | Gen.iso19111.model.Crs.Geodetic crs => (match crs with | Gen.iso19111.model.GeodeticCRS.Geographic crs'1 => crs'1.identified.deprecated | Gen.iso19111.model.GeodeticCRS.Geocentric crs'2 => crs'2.identified.deprecated | Gen.iso19111.model.GeodeticCRS.Spherical crs'3 => crs'3.identified.deprecated) | Gen.iso19111.model.Crs.Projected crs => crs.identified.deprecated | Gen.iso19111.model.Crs.Vertical crs => crs.identified.deprecated | Gen.iso19111.model.Crs.Compound crs => crs.identified.deprecated | Gen.iso19111.model.Crs.Bound crs => crs.identified.deprecated | Gen.iso19111.model.Crs.Engineering crs => crs.identified.deprecated | Gen.iso19111.model.Crs.DerivedProjected crs => crs.identified.deprecated | Gen.iso19111.model.Crs.Temporal crs => crs.identified.deprecated | Gen.iso19111.model.Crs.Parametric crs => crs.identified.deprecated | Gen.iso19111.model.Crs.Derived crs => crs.identified.deprecated

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.domains {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) : (Array (Gen.iso19111.model.ObjectDomain α)) :=
  self.identified.domains

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.publication_date {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) : (Option String) :=
  self.identified.publication_date

@[nospecialize] def Gen.iso19111.model.DatumEnsemble.domains {α : Type} [Num α] (self : (Gen.iso19111.model.DatumEnsemble α)) : (Array (Gen.iso19111.model.ObjectDomain α)) :=
  self.identified.domains

@[nospecialize] def Gen.iso19111.model.CartesianCS.create_northing_easting {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.CartesianCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Northing" "N" "north" unit, (Gen.iso19111.model.Axis.new (α := α)) "Easting" "E" "east" unit] } : (Gen.iso19111.model.CartesianCS α))

@[nospecialize] def Gen.iso19111.model.CartesianCS.create_westing_southing {α : Type} [Num α] (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.CartesianCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Easting" "Y" "west" unit, (Gen.iso19111.model.Axis.new (α := α)) "Northing" "X" "south" unit] } : (Gen.iso19111.model.CartesianCS α))

@[nospecialize] def Gen.iso19111.model.CartesianCS.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.CartesianCS α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.CompoundCRS.NamedAuthorityObject_identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.CompoundCRS α)) : (Array Gen.iso19111.model.Identifier) :=
  (Gen.iso19111.model.CompoundCRS.identifiers (α := α)) self

@[nospecialize] def Gen.iso19111.model.CompoundCRS.NamedAuthorityObject_name {α : Type} [Num α] (self : (Gen.iso19111.model.CompoundCRS α)) : String :=
  (Gen.iso19111.model.CompoundCRS.name (α := α)) self

@[nospecialize] def Gen.iso19111.model.CompoundCRS.class' {α : Type} [Num α] (self : (Gen.iso19111.model.CompoundCRS α)) : Int :=
  (15 : Int)

@[nospecialize] def Gen.iso19111.model.CompoundCRS.with_identifier {α : Type} [Num α] (self : (Gen.iso19111.model.CompoundCRS α)) (code_space : String) (code : String) : (Gen.iso19111.model.CompoundCRS α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with identifiers := self.identified.identifiers.push ((Gen.iso19111.model.Identifier.new (α := α)) code_space code) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.CompoundCRS α))
  return self

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.version' {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) : (Option String) :=
  self.version

@[nospecialize] def Gen.iso19111.model.Conversion.version' {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Option String) :=
  self.version

@[nospecialize] def Gen.iso19111.model.Conversion.with_name {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (name : String) : (Gen.iso19111.model.Conversion α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with name := name } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α))
  return self

@[nospecialize] def Gen.iso19111.model.Conversion.with_source_crs {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (source : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Conversion α) := Id.run do
  let mut self := self
  self := ({ self with source := some source } : (Gen.iso19111.model.Conversion α))
  return self

@[nospecialize] def Gen.iso19111.model.Conversion.with_target_crs {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.Conversion α) := Id.run do
  let mut self := self
  self := ({ self with target := some target } : (Gen.iso19111.model.Conversion α))
  return self

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.input_epoch {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : (Option α) :=
  match Gen.iso19111.model.CoordinateOperation.epochs (α := α) self with | (some epoch, none) | (none, some epoch) => some epoch | _ => none

@[nospecialize] def Gen.iso19111.model.Crs.alter_id {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (code_space : String) (code : String) : (Gen.iso19111.model.Crs α) := Id.run do
  let mut altered := self
  let t'1 := ({ (Gen.iso19111.model.Crs.identified_mut (α := α) altered) with identifiers := #[(Gen.iso19111.model.Identifier.new (α := α)) code_space code] } : (Gen.iso19111.model.Identified α))
  let t'3 := t'1
  match altered with
  | Gen.iso19111.model.Crs.Geographic crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.GeographicCRS α))
    altered := Gen.iso19111.model.Crs.Geographic crs
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.GeographicCRS α))
    altered := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs)
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs) =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.GeocentricCRS α))
    altered := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs)
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs) =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.SphericalGeodeticCRS α))
    altered := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs)
  | Gen.iso19111.model.Crs.Projected crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.ProjectedCRS α))
    altered := Gen.iso19111.model.Crs.Projected crs
  | Gen.iso19111.model.Crs.Vertical crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.VerticalCRS α))
    altered := Gen.iso19111.model.Crs.Vertical crs
  | Gen.iso19111.model.Crs.Compound crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.CompoundCRS α))
    altered := Gen.iso19111.model.Crs.Compound crs
  | Gen.iso19111.model.Crs.Bound crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.BoundCRS α))
    altered := Gen.iso19111.model.Crs.Bound crs
  | Gen.iso19111.model.Crs.Engineering crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.EngineeringCRS α))
    altered := Gen.iso19111.model.Crs.Engineering crs
  | Gen.iso19111.model.Crs.DerivedProjected crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.model.DerivedProjectedCRS α))
    altered := Gen.iso19111.model.Crs.DerivedProjected crs
  | Gen.iso19111.model.Crs.Temporal crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.niche.TemporalCRS α))
    altered := Gen.iso19111.model.Crs.Temporal crs
  | Gen.iso19111.model.Crs.Parametric crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.niche.ParametricCRS α))
    altered := Gen.iso19111.model.Crs.Parametric crs
  | Gen.iso19111.model.Crs.Derived crs =>
    let mut crs := crs
    crs := ({ crs with identified := t'3 } : (Gen.iso19111.niche.DerivedCRS α))
    altered := Gen.iso19111.model.Crs.Derived crs
  return altered

@[nospecialize] def Gen.iso19111.model.Crs.alter_name {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (name : String) : (Gen.iso19111.model.Crs α) := Id.run do
  let mut altered := self
  match Rs.stripSuffix name (Rs.pStr " (deprecated)") with
  | some stripped =>
    let t'2 := ({ (Gen.iso19111.model.Crs.identified_mut (α := α) altered) with name := stripped } : (Gen.iso19111.model.Identified α))
    let t'4 := t'2
    match altered with
    | Gen.iso19111.model.Crs.Geographic crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'4 } : (Gen.iso19111.model.GeographicCRS α))
      altered := Gen.iso19111.model.Crs.Geographic crs
    | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) =>
      let mut crs := crs
      crs := ({ crs with identified := t'4 } : (Gen.iso19111.model.GeographicCRS α))
      altered := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs)
    | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs) =>
      let mut crs := crs
      crs := ({ crs with identified := t'4 } : (Gen.iso19111.model.GeocentricCRS α))
      altered := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs)
    | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs) =>
      let mut crs := crs
      crs := ({ crs with identified := t'4 } : (Gen.iso19111.model.SphericalGeodeticCRS α))
      altered := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs)
    | Gen.iso19111.model.Crs.Projected crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'4 } : (Gen.iso19111.model.ProjectedCRS α))
      altered := Gen.iso19111.model.Crs.Projected crs
    | Gen.iso19111.model.Crs.Vertical crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'4 } : (Gen.iso19111.model.VerticalCRS α))
      altered := Gen.iso19111.model.Crs.Vertical crs
    | Gen.iso19111.model.Crs.Compound crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'4 } : (Gen.iso19111.model.CompoundCRS α))
      altered := Gen.iso19111.model.Crs.Compound crs
    | Gen.iso19111.model.Crs.Bound crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'4 } : (Gen.iso19111.model.BoundCRS α))
      altered := Gen.iso19111.model.Crs.Bound crs
    | Gen.iso19111.model.Crs.Engineering crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'4 } : (Gen.iso19111.model.EngineeringCRS α))
      altered := Gen.iso19111.model.Crs.Engineering crs
    | Gen.iso19111.model.Crs.DerivedProjected crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'4 } : (Gen.iso19111.model.DerivedProjectedCRS α))
      altered := Gen.iso19111.model.Crs.DerivedProjected crs
    | Gen.iso19111.model.Crs.Temporal crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'4 } : (Gen.iso19111.niche.TemporalCRS α))
      altered := Gen.iso19111.model.Crs.Temporal crs
    | Gen.iso19111.model.Crs.Parametric crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'4 } : (Gen.iso19111.niche.ParametricCRS α))
      altered := Gen.iso19111.model.Crs.Parametric crs
    | Gen.iso19111.model.Crs.Derived crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'4 } : (Gen.iso19111.niche.DerivedCRS α))
      altered := Gen.iso19111.model.Crs.Derived crs
    let t'6 := ({ (Gen.iso19111.model.Crs.identified_mut (α := α) altered) with deprecated := true } : (Gen.iso19111.model.Identified α))
    let t'8 := t'6
    match altered with
    | Gen.iso19111.model.Crs.Geographic crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'8 } : (Gen.iso19111.model.GeographicCRS α))
      altered := Gen.iso19111.model.Crs.Geographic crs
    | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) =>
      let mut crs := crs
      crs := ({ crs with identified := t'8 } : (Gen.iso19111.model.GeographicCRS α))
      altered := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs)
    | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs) =>
      let mut crs := crs
      crs := ({ crs with identified := t'8 } : (Gen.iso19111.model.GeocentricCRS α))
      altered := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs)
    | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs) =>
      let mut crs := crs
      crs := ({ crs with identified := t'8 } : (Gen.iso19111.model.SphericalGeodeticCRS α))
      altered := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs)
    | Gen.iso19111.model.Crs.Projected crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'8 } : (Gen.iso19111.model.ProjectedCRS α))
      altered := Gen.iso19111.model.Crs.Projected crs
    | Gen.iso19111.model.Crs.Vertical crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'8 } : (Gen.iso19111.model.VerticalCRS α))
      altered := Gen.iso19111.model.Crs.Vertical crs
    | Gen.iso19111.model.Crs.Compound crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'8 } : (Gen.iso19111.model.CompoundCRS α))
      altered := Gen.iso19111.model.Crs.Compound crs
    | Gen.iso19111.model.Crs.Bound crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'8 } : (Gen.iso19111.model.BoundCRS α))
      altered := Gen.iso19111.model.Crs.Bound crs
    | Gen.iso19111.model.Crs.Engineering crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'8 } : (Gen.iso19111.model.EngineeringCRS α))
      altered := Gen.iso19111.model.Crs.Engineering crs
    | Gen.iso19111.model.Crs.DerivedProjected crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'8 } : (Gen.iso19111.model.DerivedProjectedCRS α))
      altered := Gen.iso19111.model.Crs.DerivedProjected crs
    | Gen.iso19111.model.Crs.Temporal crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'8 } : (Gen.iso19111.niche.TemporalCRS α))
      altered := Gen.iso19111.model.Crs.Temporal crs
    | Gen.iso19111.model.Crs.Parametric crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'8 } : (Gen.iso19111.niche.ParametricCRS α))
      altered := Gen.iso19111.model.Crs.Parametric crs
    | Gen.iso19111.model.Crs.Derived crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'8 } : (Gen.iso19111.niche.DerivedCRS α))
      altered := Gen.iso19111.model.Crs.Derived crs
  | none =>
    let t'10 := ({ (Gen.iso19111.model.Crs.identified_mut (α := α) altered) with name := name } : (Gen.iso19111.model.Identified α))
    let t'12 := t'10
    match altered with
    | Gen.iso19111.model.Crs.Geographic crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'12 } : (Gen.iso19111.model.GeographicCRS α))
      altered := Gen.iso19111.model.Crs.Geographic crs
    | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) =>
      let mut crs := crs
      crs := ({ crs with identified := t'12 } : (Gen.iso19111.model.GeographicCRS α))
      altered := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs)
    | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs) =>
      let mut crs := crs
      crs := ({ crs with identified := t'12 } : (Gen.iso19111.model.GeocentricCRS α))
      altered := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs)
    | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs) =>
      let mut crs := crs
      crs := ({ crs with identified := t'12 } : (Gen.iso19111.model.SphericalGeodeticCRS α))
      altered := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs)
    | Gen.iso19111.model.Crs.Projected crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'12 } : (Gen.iso19111.model.ProjectedCRS α))
      altered := Gen.iso19111.model.Crs.Projected crs
    | Gen.iso19111.model.Crs.Vertical crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'12 } : (Gen.iso19111.model.VerticalCRS α))
      altered := Gen.iso19111.model.Crs.Vertical crs
    | Gen.iso19111.model.Crs.Compound crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'12 } : (Gen.iso19111.model.CompoundCRS α))
      altered := Gen.iso19111.model.Crs.Compound crs
    | Gen.iso19111.model.Crs.Bound crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'12 } : (Gen.iso19111.model.BoundCRS α))
      altered := Gen.iso19111.model.Crs.Bound crs
    | Gen.iso19111.model.Crs.Engineering crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'12 } : (Gen.iso19111.model.EngineeringCRS α))
      altered := Gen.iso19111.model.Crs.Engineering crs
    | Gen.iso19111.model.Crs.DerivedProjected crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'12 } : (Gen.iso19111.model.DerivedProjectedCRS α))
      altered := Gen.iso19111.model.Crs.DerivedProjected crs
    | Gen.iso19111.model.Crs.Temporal crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'12 } : (Gen.iso19111.niche.TemporalCRS α))
      altered := Gen.iso19111.model.Crs.Temporal crs
    | Gen.iso19111.model.Crs.Parametric crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'12 } : (Gen.iso19111.niche.ParametricCRS α))
      altered := Gen.iso19111.model.Crs.Parametric crs
    | Gen.iso19111.model.Crs.Derived crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'12 } : (Gen.iso19111.niche.DerivedCRS α))
      altered := Gen.iso19111.model.Crs.Derived crs
  return altered

@[nospecialize] def Gen.iso19111.model.Crs.is_derived {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : Bool :=
  match self with | Gen.iso19111.model.Crs.Projected _ | Gen.iso19111.model.Crs.DerivedProjected _ | Gen.iso19111.model.Crs.Derived _ => true | _ => false

structure Gen.iso19111.model.DerivedConversion (α : Type) where
  conversion : (Gen.iso19111.model.Conversion α)
  source : (Gen.iso19111.model.GeodeticCRS α)
  target : (Gen.iso19111.model.ProjectedCRS α)
deriving Inhabited

@[nospecialize] def Gen.iso19111.model.DerivedConversion.conversion' {α : Type} [Num α] (self : (Gen.iso19111.model.DerivedConversion α)) : (Gen.iso19111.model.Conversion α) :=
  self.conversion

@[nospecialize] def Gen.iso19111.model.DerivedConversion.source_crs {α : Type} [Num α] (self : (Gen.iso19111.model.DerivedConversion α)) : (Gen.iso19111.model.GeodeticCRS α) :=
  self.source

@[nospecialize] def Gen.iso19111.model.DerivedConversion.target_crs {α : Type} [Num α] (self : (Gen.iso19111.model.DerivedConversion α)) : (Gen.iso19111.model.ProjectedCRS α) :=
  self.target

structure Gen.iso19111.model.DynamicGeodeticReferenceFrame (α : Type) where
  f0 : (Gen.iso19111.model.GeodeticReferenceFrame α)
deriving Inhabited

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.with_anchor {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) (anchor : String) : (Gen.iso19111.model.GeodeticReferenceFrame α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with anchor := some anchor } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeodeticReferenceFrame α))
  return self

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.with_deformation_model {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) (model : String) : (Gen.iso19111.model.GeodeticReferenceFrame α) := Id.run do
  let mut self := self
  self := ({ self with deformation_model := some model } : (Gen.iso19111.model.GeodeticReferenceFrame α))
  return self

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.with_frame_epoch {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) (epoch : α) : (Gen.iso19111.model.GeodeticReferenceFrame α) := Id.run do
  let mut self := self
  self := ({ self with frame_epoch := some epoch } : (Gen.iso19111.model.GeodeticReferenceFrame α))
  return self

@[nospecialize] def Gen.iso19111.model.DynamicGeodeticReferenceFrame.create {α : Type} [Num α] (name : String) (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) (anchor : (Option String)) (prime_meridian : (Gen.iso19111.model.PrimeMeridian α)) (frame_reference_epoch : α) (deformation_model : (Option String)) : (Gen.iso19111.model.DynamicGeodeticReferenceFrame α) := Id.run do
  let mut frame := Gen.iso19111.model.GeodeticReferenceFrame.with_frame_epoch (α := α) ((Gen.iso19111.model.GeodeticReferenceFrame.create (α := α)) name ellipsoid prime_meridian) frame_reference_epoch
  match anchor with
  | some anchor'1 =>
    frame := Gen.iso19111.model.GeodeticReferenceFrame.with_anchor (α := α) frame anchor'1
  | _ =>
    pure ()
  match deformation_model with
  | some model =>
    frame := Gen.iso19111.model.GeodeticReferenceFrame.with_deformation_model (α := α) frame model
  | _ =>
    pure ()
  return Gen.iso19111.model.DynamicGeodeticReferenceFrame.mk frame

@[nospecialize] def Gen.iso19111.model.DynamicGeodeticReferenceFrame.deref {α : Type} [Num α] (self : (Gen.iso19111.model.DynamicGeodeticReferenceFrame α)) : (Gen.iso19111.model.GeodeticReferenceFrame α) :=
  self.f0

@[nospecialize] def Gen.iso19111.model.Ellipsoid.clarke_1880_ign {α : Type} [Num α] : (Gen.iso19111.model.Ellipsoid α) :=
  (Gen.iso19111.model.Ellipsoid.flattened (α := α)) "Clarke 1880 (IGN)" "7011" (6378249.2 : α) (293.4660212936269 : α)

@[nospecialize] def Gen.iso19111.model.EllipsoidalCS.create {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.EllipsoidalCS α)) := do
  if ¬ ((decide ((2 : Int) ≤ (Int.ofNat axes.size)) && decide ((Int.ofNat axes.size) ≤ (3 : Int))) = true) then
    throw (Gen.iso19111.model.FactoryError.Invalid "an ellipsoidal coordinate system has two or three axes")
  return ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.EllipsoidalCS α))

@[nospecialize] def Gen.iso19111.model.EllipsoidalCS.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.EllipsoidalCS α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.EngineeringCRS.create {α : Type} [Num α] (name : String) (datum : (Gen.iso19111.model.EngineeringDatum α)) (coordinate_system : (Gen.iso19111.model.CoordinateSystem α)) : (Gen.iso19111.model.EngineeringCRS α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, datum := datum, coordinate_system := coordinate_system } : (Gen.iso19111.model.EngineeringCRS α))

@[nospecialize] def Gen.iso19111.model.EngineeringDatum.anchor {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringDatum α)) : (Option String) :=
  self.identified.anchor

@[nospecialize] def Gen.iso19111.model.EngineeringDatum.anchor_epoch {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringDatum α)) : (Option α) :=
  self.identified.anchor_epoch

@[nospecialize] def Gen.iso19111.model.EngineeringDatum.create {α : Type} [Num α] (name : String) : (Gen.iso19111.model.EngineeringDatum α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name } : (Gen.iso19111.model.EngineeringDatum α))

@[nospecialize] def Gen.iso19111.model.EngineeringDatum.domains {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringDatum α)) : (Array (Gen.iso19111.model.ObjectDomain α)) :=
  self.identified.domains

@[nospecialize] def Gen.iso19111.model.EngineeringDatum.is_equivalent_to_datum {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringDatum α)) (other : (Gen.iso19111.model.Datum α)) : Bool :=
  match other with | Gen.iso19111.model.Datum.Engineering datum => (if ((Gen.iso19111.model.EngineeringDatum.is_equivalent_to (α := α) self datum) = true) then true else (match other with | _ => false)) | _ => (match other with | _ => false)

@[nospecialize] def Gen.iso19111.model.EngineeringDatum.publication_date {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringDatum α)) : (Option String) :=
  self.identified.publication_date

@[nospecialize] def Gen.iso19111.model.EngineeringDatum.with_anchor {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringDatum α)) (anchor : String) : (Gen.iso19111.model.EngineeringDatum α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with anchor := some anchor } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.EngineeringDatum α))
  return self

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.NamedAuthorityObject_identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) : (Array Gen.iso19111.model.Identifier) :=
  (Gen.iso19111.model.GeodeticCRS.identifiers (α := α)) self

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.NamedAuthorityObject_name {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) : String :=
  (Gen.iso19111.model.GeodeticCRS.name (α := α)) self

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.create_geocentric {α : Type} [Num α] (name : String) (datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) (ensemble : (Option (Gen.iso19111.model.DatumEnsemble α))) (coordinate_system : (Gen.iso19111.model.CartesianCS α)) : (Gen.iso19111.model.GeodeticCRS α) :=
  Gen.iso19111.model.GeodeticCRS.Geocentric ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system } : (Gen.iso19111.model.GeocentricCRS α))

@[nospecialize] def Gen.iso19111.model.GeographicCRS.with_domains {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) (domains : (Array (Gen.iso19111.model.ObjectDomain α))) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with domains := domains } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
  return self

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.with_domains {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) (domains : (Array (Gen.iso19111.model.ObjectDomain α))) : (Gen.iso19111.model.GeodeticCRS α) := Id.run do
  match self with
  | Gen.iso19111.model.GeodeticCRS.Geographic crs =>
    return Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.with_domains (α := α) crs domains)
  | Gen.iso19111.model.GeodeticCRS.Geocentric crs =>
    let mut crs := crs
    crs := ({ crs with identified := ({ crs.identified with domains := domains } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeocentricCRS α))
    return Gen.iso19111.model.GeodeticCRS.Geocentric crs
  | Gen.iso19111.model.GeodeticCRS.Spherical crs =>
    let mut crs := crs
    crs := ({ crs with identified := ({ crs.identified with domains := domains } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.SphericalGeodeticCRS α))
    return Gen.iso19111.model.GeodeticCRS.Spherical crs

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.with_identifier {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) (code_space : String) (code : String) : (Gen.iso19111.model.GeodeticCRS α) := Id.run do
  let mut self := self
  let identifier := (Gen.iso19111.model.Identifier.new (α := α)) code_space code
  match self with
  | Gen.iso19111.model.GeodeticCRS.Geographic crs =>
    let mut crs := crs
    crs := ({ crs with identified := ({ crs.identified with identifiers := crs.identified.identifiers.push identifier } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
    self := Gen.iso19111.model.GeodeticCRS.Geographic crs
  | Gen.iso19111.model.GeodeticCRS.Geocentric crs =>
    let mut crs := crs
    crs := ({ crs with identified := ({ crs.identified with identifiers := crs.identified.identifiers.push identifier } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeocentricCRS α))
    self := Gen.iso19111.model.GeodeticCRS.Geocentric crs
  | Gen.iso19111.model.GeodeticCRS.Spherical crs =>
    let mut crs := crs
    crs := ({ crs with identified := ({ crs.identified with identifiers := crs.identified.identifiers.push identifier } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.SphericalGeodeticCRS α))
    self := Gen.iso19111.model.GeodeticCRS.Spherical crs
  return self

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.NamedAuthorityObject_identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) : (Array Gen.iso19111.model.Identifier) :=
  (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α)) self

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.NamedAuthorityObject_name {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) : String :=
  (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α)) self

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.anonymous_wgs84 {α : Type} [Num α] : (Gen.iso19111.model.GeodeticReferenceFrame α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) "", ellipsoid := Gen.iso19111.model.Ellipsoid.wgs84 (α := α), prime_meridian := Gen.iso19111.model.PrimeMeridian.greenwich (α := α), frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.GeodeticReferenceFrame α))

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.class' {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) : Int :=
  (2 : Int)

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.from_DynamicGeodeticReferenceFrame {α : Type} [Num α] (frame : (Gen.iso19111.model.DynamicGeodeticReferenceFrame α)) : (Gen.iso19111.model.GeodeticReferenceFrame α) :=
  frame.f0

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.with_anchor_epoch {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) (epoch : α) : (Gen.iso19111.model.GeodeticReferenceFrame α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with anchor_epoch := some epoch } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeodeticReferenceFrame α))
  return self

@[nospecialize] def Gen.iso19111.model.GeographicCRS.epsg_4807 {α : Type} [Num α] : (Gen.iso19111.model.GeographicCRS α) :=
  (let datum := ({ identified := Gen.iso19111.model.Identified.with_id (α := α) ((Gen.iso19111.model.Identified.named (α := α)) "Nouvelle Triangulation Francaise (Paris)") "EPSG" "6807", ellipsoid := Gen.iso19111.model.Ellipsoid.clarke_1880_ign (α := α), prime_meridian := Gen.iso19111.model.PrimeMeridian.paris (α := α), frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.GeodeticReferenceFrame α)); (Gen.iso19111.model.GeographicCRS.from_datum (α := α)) "NTF (Paris)" "4807" datum ((Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.grad (α := α))))

@[nospecialize] def Gen.iso19111.model.GeographicCRS.ogc_crs84 {α : Type} [Num α] : (Gen.iso19111.model.GeographicCRS α) :=
  ({ identified := Gen.iso19111.model.Identified.with_id (α := α) ((Gen.iso19111.model.Identified.named (α := α)) "WGS 84 (CRS84)") "OGC" "CRS84", datum := some (Gen.iso19111.model.GeodeticReferenceFrame.epsg_6326 (α := α)), ensemble := none, coordinate_system := (Gen.iso19111.model.EllipsoidalCS.create_longitude_latitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)), implicit_cs := false } : (Gen.iso19111.model.GeographicCRS α))

@[nospecialize] def Gen.iso19111.model.GeographicCRS.with_identifier {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) (code_space : String) (code : String) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with identifiers := self.identified.identifiers.push ((Gen.iso19111.model.Identifier.new (α := α)) code_space code) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
  return self

@[nospecialize] def Gen.iso19111.model.GeoidModel.accuracy' {α : Type} [Num α] (self : (Gen.iso19111.model.GeoidModel α)) : (Option α) :=
  self.accuracy

@[nospecialize] def Gen.iso19111.model.GeoidModel.create {α : Type} [Num α] (name : String) : (Gen.iso19111.model.GeoidModel α) :=
  ({ name := name, identifiers := #[], interpolation_crs := none, accuracy := none } : (Gen.iso19111.model.GeoidModel α))

@[nospecialize] def Gen.iso19111.model.GeoidModel.with_accuracy {α : Type} [Num α] (self : (Gen.iso19111.model.GeoidModel α)) (accuracy : α) : (Gen.iso19111.model.GeoidModel α) := Id.run do
  let mut self := self
  self := ({ self with accuracy := some accuracy } : (Gen.iso19111.model.GeoidModel α))
  return self

@[nospecialize] def Gen.iso19111.model.GeoidModel.with_identifier {α : Type} [Num α] (self : (Gen.iso19111.model.GeoidModel α)) (code_space : String) (code : String) : (Gen.iso19111.model.GeoidModel α) := Id.run do
  let mut self := self
  self := ({ self with identifiers := self.identifiers.push ((Gen.iso19111.model.Identifier.new (α := α)) code_space code) } : (Gen.iso19111.model.GeoidModel α))
  return self

@[nospecialize] def Gen.iso19111.model.GeoidModel.with_interpolation_crs {α : Type} [Num α] (self : (Gen.iso19111.model.GeoidModel α)) (crs : (Gen.iso19111.model.GeographicCRS α)) : (Gen.iso19111.model.GeoidModel α) := Id.run do
  let mut self := self
  self := ({ self with interpolation_crs := some (Gen.iso19111.model.Crs.Geographic crs) } : (Gen.iso19111.model.GeoidModel α))
  return self

@[nospecialize] def Gen.iso19111.model.Identifier.authority {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) : (Option Gen.iso19111.metadata.Citation) :=
  Option.map (fun (title : String) => (Gen.iso19111.metadata.Citation.new (α := α)) title) self.authority_citation

@[nospecialize] def Gen.iso19111.model.Identifier.with_authority {α : Type} [Num α] (self : Gen.iso19111.model.Identifier) (citation : Gen.iso19111.metadata.Citation) : Gen.iso19111.model.Identifier := Id.run do
  let mut self := self
  self := ({ self with authority_citation := citation.title } : Gen.iso19111.model.Identifier)
  return self

@[nospecialize] def Gen.iso19111.model.OperationMethod.parameters' {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) : (Array (Gen.iso19111.model.OperationParameter α)) :=
  self.parameters

@[nospecialize] def Gen.iso19111.model.OperationMethod.with_identifier {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) (code_space : String) (code : String) : (Gen.iso19111.model.OperationMethod α) := Id.run do
  let mut self := self
  self := ({ self with code_space := code_space } : (Gen.iso19111.model.OperationMethod α))
  self := ({ self with code := code } : (Gen.iso19111.model.OperationMethod α))
  return self

@[nospecialize] def Gen.iso19111.model.OperationParameter.alias {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameter α)) : String :=
  (Option.map (fun (x__ : String) => x__) (Rs.getO self.identified.aliases 0)).getD ""

@[nospecialize] def Gen.iso19111.model.OperationParameter.aliases {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameter α)) : (Array String) :=
  self.identified.aliases

@[nospecialize] def Gen.iso19111.model.OperationParameter.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameter α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.OperationParameter.is_deprecated {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameter α)) : Bool :=
  self.identified.deprecated

@[nospecialize] def Gen.iso19111.model.OperationParameter.remarks {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameter α)) : String :=
  self.identified.remarks

@[nospecialize] def Gen.iso19111.model.OperationParameter.with_alias {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameter α)) (alias : String) : (Gen.iso19111.model.OperationParameter α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with aliases := self.identified.aliases.push alias } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.OperationParameter α))
  return self

@[nospecialize] def Gen.iso19111.model.OperationParameter.with_deprecated {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameter α)) : (Gen.iso19111.model.OperationParameter α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with deprecated := true } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.OperationParameter α))
  return self

@[nospecialize] def Gen.iso19111.model.OperationParameter.with_identifier {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameter α)) (code_space : String) (code : String) : (Gen.iso19111.model.OperationParameter α) :=
  ({ identified := Gen.iso19111.model.Identified.with_id (α := α) self.identified code_space code } : (Gen.iso19111.model.OperationParameter α))

@[nospecialize] def Gen.iso19111.model.OperationParameter.with_identifier_object {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameter α)) (identifier : Gen.iso19111.model.Identifier) : (Gen.iso19111.model.OperationParameter α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with identifiers := self.identified.identifiers.push identifier } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.OperationParameter α))
  return self

@[nospecialize] def Gen.iso19111.model.OperationParameter.with_remarks {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameter α)) (remarks : String) : (Gen.iso19111.model.OperationParameter α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with remarks := remarks } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.OperationParameter α))
  return self

structure Gen.iso19111.model.OperationParameterValue (α : Type) where
  parameter : (Gen.iso19111.model.OperationParameter α)
  value : (Gen.iso19111.model.ParameterValue α)
deriving Inhabited

@[nospecialize] def Gen.iso19111.model.OperationParameterValue.create {α : Type} [Num α] (parameter : (Gen.iso19111.model.OperationParameter α)) (value : (Gen.iso19111.model.ParameterValue α)) : (Gen.iso19111.model.OperationParameterValue α) :=
  ({ parameter := parameter, value := value } : (Gen.iso19111.model.OperationParameterValue α))

@[nospecialize] def Gen.iso19111.model.OperationParameterValue.parameter' {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameterValue α)) : (Gen.iso19111.model.OperationParameter α) :=
  self.parameter

@[nospecialize] def Gen.iso19111.model.OperationParameterValue.value' {α : Type} [Num α] (self : (Gen.iso19111.model.OperationParameterValue α)) : (Gen.iso19111.model.ParameterValue α) :=
  self.value

@[nospecialize] def Gen.iso19111.model.OrdinalCS.axes' {α : Type} [Num α] (self : (Gen.iso19111.model.OrdinalCS α)) : (Array (Gen.iso19111.model.Axis α)) :=
  self.axes

@[nospecialize] def Gen.iso19111.model.OrdinalCS.create {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) : (Gen.iso19111.model.OrdinalCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α))

@[nospecialize] def Gen.iso19111.model.PrimeMeridian.create {α : Type} [Num α] (name : String) (longitude : (Gen.iso19111.model.Measure α)) : (Gen.iso19111.model.PrimeMeridian α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, longitude := longitude } : (Gen.iso19111.model.PrimeMeridian α))

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.NamedAuthorityObject_identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : (Array Gen.iso19111.model.Identifier) :=
  (Gen.iso19111.model.ProjectedCRS.identifiers (α := α)) self

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.NamedAuthorityObject_name {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : String :=
  (Gen.iso19111.model.ProjectedCRS.name (α := α)) self

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.class' {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : Int :=
  (13 : Int)

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.deriving_operation {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : (Gen.iso19111.model.DerivedConversion α) :=
  ({ conversion := self.conversion, source := self.base, target := self } : (Gen.iso19111.model.DerivedConversion α))

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.with_override {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) (method : String) : (Gen.iso19111.model.ProjectedCRS α) := Id.run do
  let mut crs := self
  crs := ({ crs with conversion := ({ crs.conversion with identified := ({ crs.conversion.identified with proj_method_override := some method } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α)) } : (Gen.iso19111.model.ProjectedCRS α))
  return crs

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.with_approx_tmerc {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : (Gen.iso19111.model.ProjectedCRS α) :=
  Gen.iso19111.model.ProjectedCRS.with_override (α := α) self "tmerc approx"

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.with_approx_utm {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : (Gen.iso19111.model.ProjectedCRS α) :=
  Gen.iso19111.model.ProjectedCRS.with_override (α := α) self "utm approx"

@[nospecialize] def Gen.iso19111.model.Transformation.version' {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Option String) :=
  self.version

@[nospecialize] def Gen.iso19111.model.VerticalCRS.NamedAuthorityObject_identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) : (Array Gen.iso19111.model.Identifier) :=
  (Gen.iso19111.model.VerticalCRS.identifiers (α := α)) self

@[nospecialize] def Gen.iso19111.model.VerticalCRS.NamedAuthorityObject_name {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) : String :=
  (Gen.iso19111.model.VerticalCRS.name (α := α)) self

@[nospecialize] def Gen.iso19111.model.VerticalCRS.class' {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) : Int :=
  (14 : Int)

@[nospecialize] def Gen.iso19111.model.VerticalCRS.create {α : Type} [Num α] (name : String) (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) (coordinate_system : (Gen.iso19111.model.VerticalCS α)) : (Gen.iso19111.model.VerticalCRS α) :=
  ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, datum := some datum, ensemble := none, coordinate_system := coordinate_system, geoid_models := #[] } : (Gen.iso19111.model.VerticalCRS α))

@[nospecialize] def Gen.iso19111.model.VerticalCRS.create_ensemble {α : Type} [Num α] (name : String) (ensemble : (Gen.iso19111.model.DatumEnsemble α)) (coordinate_system : (Gen.iso19111.model.VerticalCS α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.VerticalCRS α)) := do
  if ((Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble).any (fun (member : (Gen.iso19111.model.Datum α)) => !(match member with | Gen.iso19111.model.Datum.Vertical _ => true | _ => false))) = true then
    throw (Gen.iso19111.model.FactoryError.Invalid "a vertical CRS ensemble must contain vertical datums")
  return ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, datum := none, ensemble := some ensemble, coordinate_system := coordinate_system, geoid_models := #[] } : (Gen.iso19111.model.VerticalCRS α))

@[nospecialize] def Gen.iso19111.model.VerticalCRS.with_geoid_model {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) (model : (Gen.iso19111.model.GeoidModel α)) : (Gen.iso19111.model.VerticalCRS α) := Id.run do
  let mut self := self
  self := ({ self with geoid_models := #[model] } : (Gen.iso19111.model.VerticalCRS α))
  return self

@[nospecialize] def Gen.iso19111.model.VerticalCRS.with_identifier {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) (code_space : String) (code : String) : (Gen.iso19111.model.VerticalCRS α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with identifiers := self.identified.identifiers.push ((Gen.iso19111.model.Identifier.new (α := α)) code_space code) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.VerticalCRS α))
  return self

@[nospecialize] def Gen.iso19111.model.VerticalCS.create {α : Type} [Num α] (axis : (Gen.iso19111.model.Axis α)) : (Gen.iso19111.model.VerticalCS α) :=
  ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := axis } : (Gen.iso19111.model.VerticalCS α))

@[nospecialize] def Gen.iso19111.model.VerticalCS.identifiers {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCS α)) : (Array Gen.iso19111.model.Identifier) :=
  self.identified.identifiers

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.with_anchor {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) (anchor : String) : (Gen.iso19111.model.VerticalReferenceFrame α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with anchor := some anchor } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.VerticalReferenceFrame α))
  return self

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.with_anchor_epoch {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) (epoch : α) : (Gen.iso19111.model.VerticalReferenceFrame α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with anchor_epoch := some epoch } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.VerticalReferenceFrame α))
  return self

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.with_deformation_model {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) (model : String) : (Gen.iso19111.model.VerticalReferenceFrame α) := Id.run do
  let mut self := self
  self := ({ self with deformation_model := some model } : (Gen.iso19111.model.VerticalReferenceFrame α))
  return self

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.with_frame_epoch {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) (epoch : α) : (Gen.iso19111.model.VerticalReferenceFrame α) := Id.run do
  let mut self := self
  self := ({ self with frame_epoch := some epoch } : (Gen.iso19111.model.VerticalReferenceFrame α))
  return self

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.with_identifier {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) (code_space : String) (code : String) : (Gen.iso19111.model.VerticalReferenceFrame α) := Id.run do
  let mut self := self
  self := ({ self with identified := ({ self.identified with identifiers := self.identified.identifiers.push ((Gen.iso19111.model.Identifier.new (α := α)) code_space code) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.VerticalReferenceFrame α))
  return self

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.with_realization_method {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) (method : Gen.iso19111.model.RealizationMethod) : (Gen.iso19111.model.VerticalReferenceFrame α) := Id.run do
  let mut self := self
  self := ({ self with realization_method := some method } : (Gen.iso19111.model.VerticalReferenceFrame α))
  return self

end ProjModel

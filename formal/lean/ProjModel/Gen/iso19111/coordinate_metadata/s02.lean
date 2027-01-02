-- Written by formal/extract from src/iso19111/coordinate_metadata.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.coordinate_metadata.CoordinateMetadata (α : Type) where
  crs : (Gen.iso19111.model.Crs α)
  epoch : (Option α)
deriving Inhabited

@[nospecialize] def Gen.iso19111.coordinate_metadata.extract_geodetic.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.GeodeticCRS α))) (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeodeticCRS α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic geographic => some (Gen.iso19111.model.GeodeticCRS.Geographic geographic) | Gen.iso19111.model.Crs.Geodetic geodetic => some geodetic | Gen.iso19111.model.Crs.Projected projected => some (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected) | Gen.iso19111.model.Crs.Compound compound => (Gen.iso19111.model.CompoundCRS.components' (α := α) compound).findSome? (rec') | _ => none

@[nospecialize] def Gen.iso19111.coordinate_metadata.extract_geodetic.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.GeodeticCRS α)) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.coordinate_metadata.extract_geodetic.once (α := α) (Gen.iso19111.coordinate_metadata.extract_geodetic.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.coordinate_metadata.extract_geodetic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeodeticCRS α)) :=
  Gen.iso19111.coordinate_metadata.extract_geodetic.once (α := α) (Gen.iso19111.coordinate_metadata.extract_geodetic.deep (α := α) Rs.loopFuel) crs

@[nospecialize] def Gen.iso19111.coordinate_metadata.CoordinateMetadata.coordinate_epoch {α : Type} [Num α] (self : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) : (Option α) :=
  self.epoch

@[nospecialize] def Gen.iso19111.coordinate_metadata.CoordinateMetadata.crs' {α : Type} [Num α] (self : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) : (Gen.iso19111.model.Crs α) :=
  self.crs

end ProjModel

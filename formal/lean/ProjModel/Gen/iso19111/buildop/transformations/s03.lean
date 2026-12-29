-- Written by formal/extract from src/iso19111/buildop/transformations.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.niche.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.buildop.transformations.towgs84_geodetic.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.Crs α))) (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic _ => some crs | Gen.iso19111.model.Crs.Projected projected => some (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected)) | Gen.iso19111.model.Crs.DerivedProjected derived => some (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) (Gen.iso19111.model.DerivedProjectedCRS.base_crs (α := α) derived))) | Gen.iso19111.model.Crs.Bound bound => (rec') (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) | Gen.iso19111.model.Crs.Compound compound => (Gen.iso19111.model.CompoundCRS.components' (α := α) compound).findSome? (rec') | Gen.iso19111.model.Crs.Derived derived => (rec') (Gen.iso19111.niche.DerivedCRS.base_crs (α := α) derived) | Gen.iso19111.model.Crs.Vertical _ | Gen.iso19111.model.Crs.Engineering _ | Gen.iso19111.model.Crs.Temporal _ | Gen.iso19111.model.Crs.Parametric _ => none

@[nospecialize] def Gen.iso19111.buildop.transformations.towgs84_geodetic.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.Crs α)) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.buildop.transformations.towgs84_geodetic.once (α := α) (Gen.iso19111.buildop.transformations.towgs84_geodetic.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.buildop.transformations.towgs84_geodetic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.buildop.transformations.towgs84_geodetic.once (α := α) (Gen.iso19111.buildop.transformations.towgs84_geodetic.deep (α := α) Rs.loopFuel) crs

end ProjModel

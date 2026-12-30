-- Written by formal/extract from src/iso19111/buildop/transformations.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.transformations.s00
import ProjModel.Gen.iso19111.buildop.transformations.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.buildop.transformations.angular_axes {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option Int) :=
  (let t'1 := crs; match t'1 with | Gen.iso19111.model.Crs.Geographic crs'2 | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs'2) => some (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs'2)).size) | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs'3) => some (Int.ofNat (Gen.iso19111.model.SphericalCS.axes' (α := α) crs'3.coordinate_system).size) | Gen.iso19111.model.Crs.Derived derived => (if ((Gen.iso19111.niche.DerivedCRS.kind (α := α) derived) = Gen.iso19111.niche.DerivedKind.Geographic) then (some (Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.niche.DerivedCRS.coordinate_system' (α := α) derived)).size)) else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none))

@[nospecialize] def Gen.iso19111.buildop.transformations.HelmertDomain.of {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.buildop.transformations.HelmertDomain) := do
  let inconsistent := fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid "Inconsistent CRS type"
  if (((Gen.iso19111.buildop.transformations.is_geocentric (α := α)) source) = true) ∧ (((Gen.iso19111.buildop.transformations.is_geocentric (α := α)) target) = true) then
    return Gen.iso19111.buildop.transformations.HelmertDomain.Geocentric
  let t'1 ← Rs.okOr ((Gen.iso19111.buildop.transformations.angular_axes (α := α)) source) (inconsistent ())
  let source'2 := t'1
  let t'3 ← Rs.okOr ((Gen.iso19111.buildop.transformations.angular_axes (α := α)) target) (inconsistent ())
  let target'4 := t'3
  return if (source'2 = (2 : Int)) ∧ (target'4 = (2 : Int)) then Gen.iso19111.buildop.transformations.HelmertDomain.Geographic2D else Gen.iso19111.buildop.transformations.HelmertDomain.Geographic3D

@[nospecialize] def Gen.iso19111.buildop.transformations.towgs84_geodetic.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.Crs α))) (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic _ => some crs | Gen.iso19111.model.Crs.Projected projected => some (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected)) | Gen.iso19111.model.Crs.DerivedProjected derived => some (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) (Gen.iso19111.model.DerivedProjectedCRS.base_crs (α := α) derived))) | Gen.iso19111.model.Crs.Bound bound => (rec') (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) | Gen.iso19111.model.Crs.Compound compound => (Gen.iso19111.model.CompoundCRS.components' (α := α) compound).findSome? (rec') | Gen.iso19111.model.Crs.Derived derived => (rec') (Gen.iso19111.niche.DerivedCRS.base_crs (α := α) derived) | Gen.iso19111.model.Crs.Vertical _ | Gen.iso19111.model.Crs.Engineering _ | Gen.iso19111.model.Crs.Temporal _ | Gen.iso19111.model.Crs.Parametric _ => none

@[nospecialize] def Gen.iso19111.buildop.transformations.towgs84_geodetic.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.Crs α)) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.buildop.transformations.towgs84_geodetic.once (α := α) (Gen.iso19111.buildop.transformations.towgs84_geodetic.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.buildop.transformations.towgs84_geodetic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.buildop.transformations.towgs84_geodetic.once (α := α) (Gen.iso19111.buildop.transformations.towgs84_geodetic.deep (α := α) Rs.loopFuel) crs

end ProjModel

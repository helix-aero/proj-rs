-- Written by formal/extract from src/iso19111/model.rs, src/iso19111/niche.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s01
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.equiv.s05
import ProjModel.Gen.iso19111.equiv.s07
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s07
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.niche.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) (other : (Gen.iso19111.model.ProjectedCRS α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if criterion ≠ Gen.iso19111.equiv.Equivalence.Strict then
    match (self.identified.extension_proj4, other.identified.extension_proj4) with
    | (some left, some right) =>
      return (Gen.iso19111.equiv.proj_extensions_equivalent (α := α)) left right
    | _ =>
      pure ()
  let implicit_base := fun (crs : (Gen.iso19111.model.ProjectedCRS α)) => match Gen.iso19111.model.ProjectedCRS.base_crs (α := α) crs with | Gen.iso19111.model.GeodeticCRS.Geographic base => (if (base.implicit_cs = true) then true else (match Gen.iso19111.model.ProjectedCRS.base_crs (α := α) crs with | _ => false)) | _ => (match Gen.iso19111.model.ProjectedCRS.base_crs (α := α) crs with | _ => false)
  let base_criterion := if (criterion = Gen.iso19111.equiv.Equivalence.Equivalent) ∧ (((implicit_base self) = true) ∨ ((implicit_base other) = true)) then Gen.iso19111.equiv.Equivalence.ExceptAxisOrder else criterion
  return ((((decide (criterion ≠ Gen.iso19111.equiv.Equivalence.Strict)) || ((Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.ProjectedCRS.name (α := α) self) (Gen.iso19111.model.ProjectedCRS.name (α := α) other))) && ((Gen.iso19111.equiv.geodetic_equivalent (α := α)) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) self) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) other) base_criterion)) && ((Gen.iso19111.equiv.projected_conversion_equivalent (α := α)) self other criterion)) && ((Gen.iso19111.equiv.cs_axes_match_for (α := α)) (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) self)) (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) other)) criterion)

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) (other : (Gen.iso19111.model.ProjectedCRS α)) : Bool :=
  Gen.iso19111.model.ProjectedCRS.is_equivalent_to_with (α := α) self other Gen.iso19111.equiv.Equivalence.Strict

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.iso19111.model.CompoundCRS.is_equivalent_to.Cycle (α : Type) [Num α] where
  iso19111_model_CompoundCRS_is_equivalent_to : ∀ (self : (Gen.iso19111.model.CompoundCRS α)) (other : (Gen.iso19111.model.CompoundCRS α)), Bool
  iso19111_model_Crs_is_equivalent_to : ∀ (self : (Gen.iso19111.model.Crs α)) (other : (Gen.iso19111.model.Crs α)), Bool
  iso19111_niche_DerivedCRS_is_equivalent_to : ∀ (self : (Gen.iso19111.niche.DerivedCRS α)) (other : (Gen.iso19111.niche.DerivedCRS α)), Bool

@[nospecialize] def Gen.iso19111.model.CompoundCRS.is_equivalent_to.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.model.CompoundCRS.is_equivalent_to.Cycle α) (self : (Gen.iso19111.model.CompoundCRS α)) (other : (Gen.iso19111.model.CompoundCRS α)) : Bool :=
  (((Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.CompoundCRS.name (α := α) self) (Gen.iso19111.model.CompoundCRS.name (α := α) other)) && (decide ((Int.ofNat (Gen.iso19111.model.CompoundCRS.components' (α := α) self).size) = (Int.ofNat (Gen.iso19111.model.CompoundCRS.components' (α := α) other).size)))) && (((Gen.iso19111.model.CompoundCRS.components' (α := α) self).zip (Gen.iso19111.model.CompoundCRS.components' (α := α) other)).all (fun ((left, right) : ((Gen.iso19111.model.Crs α) × (Gen.iso19111.model.Crs α))) => (rec' ()).iso19111_model_Crs_is_equivalent_to left right))

@[nospecialize] def Gen.iso19111.model.Crs.is_equivalent_to.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.model.CompoundCRS.is_equivalent_to.Cycle α) (self : (Gen.iso19111.model.Crs α)) (other : (Gen.iso19111.model.Crs α)) : Bool :=
  match (self, other) with | (Gen.iso19111.model.Crs.Geographic left, Gen.iso19111.model.Crs.Geographic right) => Gen.iso19111.model.GeographicCRS.is_equivalent_to (α := α) left right | (Gen.iso19111.model.Crs.Geodetic left, Gen.iso19111.model.Crs.Geodetic right) => Gen.iso19111.model.GeodeticCRS.is_equivalent_to (α := α) left right | (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic left), Gen.iso19111.model.Crs.Geographic right) | (Gen.iso19111.model.Crs.Geographic left, Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic right)) => Gen.iso19111.model.GeographicCRS.is_equivalent_to (α := α) left right | (Gen.iso19111.model.Crs.Projected left, Gen.iso19111.model.Crs.Projected right) => Gen.iso19111.model.ProjectedCRS.is_equivalent_to (α := α) left right | (Gen.iso19111.model.Crs.Vertical left, Gen.iso19111.model.Crs.Vertical right) => Gen.iso19111.model.VerticalCRS.is_equivalent_to (α := α) left right | (Gen.iso19111.model.Crs.Engineering left, Gen.iso19111.model.Crs.Engineering right) => Gen.iso19111.model.EngineeringCRS.is_equivalent_to (α := α) left right | (Gen.iso19111.model.Crs.Compound left, Gen.iso19111.model.Crs.Compound right) => (rec' ()).iso19111_model_CompoundCRS_is_equivalent_to left right | (Gen.iso19111.model.Crs.DerivedProjected left, Gen.iso19111.model.Crs.DerivedProjected right) => ((((Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.DerivedProjectedCRS.name (α := α) left) (Gen.iso19111.model.DerivedProjectedCRS.name (α := α) right)) && (Gen.iso19111.model.ProjectedCRS.is_equivalent_to (α := α) (Gen.iso19111.model.DerivedProjectedCRS.base_crs (α := α) left) (Gen.iso19111.model.DerivedProjectedCRS.base_crs (α := α) right))) && ((Gen.iso19111.equiv.conversion_equivalent (α := α)) (Gen.iso19111.model.DerivedProjectedCRS.deriving_conversion (α := α) left) (Gen.iso19111.model.DerivedProjectedCRS.deriving_conversion (α := α) right))) && ((Gen.iso19111.equiv.coordinate_system_equivalent (α := α)) (Gen.iso19111.model.DerivedProjectedCRS.coordinate_system' (α := α) left) (Gen.iso19111.model.DerivedProjectedCRS.coordinate_system' (α := α) right)) | (Gen.iso19111.model.Crs.Temporal left, Gen.iso19111.model.Crs.Temporal right) => Gen.iso19111.niche.TemporalCRS.is_equivalent_to (α := α) left right | (Gen.iso19111.model.Crs.Parametric left, Gen.iso19111.model.Crs.Parametric right) => Gen.iso19111.niche.ParametricCRS.is_equivalent_to (α := α) left right | (Gen.iso19111.model.Crs.Derived left, Gen.iso19111.model.Crs.Derived right) => (rec' ()).iso19111_niche_DerivedCRS_is_equivalent_to left right | (Gen.iso19111.model.Crs.Bound left, Gen.iso19111.model.Crs.Bound right) => ((((Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.BoundCRS.name (α := α) left) (Gen.iso19111.model.BoundCRS.name (α := α) right)) && ((rec' ()).iso19111_model_Crs_is_equivalent_to (Gen.iso19111.model.BoundCRS.source_crs (α := α) left) (Gen.iso19111.model.BoundCRS.source_crs (α := α) right))) && ((rec' ()).iso19111_model_Crs_is_equivalent_to (Gen.iso19111.model.BoundCRS.target_crs (α := α) left) (Gen.iso19111.model.BoundCRS.target_crs (α := α) right))) && ((Gen.iso19111.equiv.operations_equivalent (α := α)) (Gen.iso19111.model.BoundCRS.transformation' (α := α) left) (Gen.iso19111.model.BoundCRS.transformation' (α := α) right)) | _ => false

@[nospecialize] def Gen.iso19111.niche.DerivedCRS.is_equivalent_to.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.model.CompoundCRS.is_equivalent_to.Cycle α) (self : (Gen.iso19111.niche.DerivedCRS α)) (other : (Gen.iso19111.niche.DerivedCRS α)) : Bool :=
  ((((decide ((Gen.iso19111.niche.DerivedCRS.kind (α := α) self) = (Gen.iso19111.niche.DerivedCRS.kind (α := α) other))) && (decide ((Gen.iso19111.niche.DerivedCRS.name (α := α) self) = (Gen.iso19111.niche.DerivedCRS.name (α := α) other)))) && ((rec' ()).iso19111_model_Crs_is_equivalent_to self.base other.base)) && (Gen.iso19111.model.Conversion.is_equivalent_to (α := α) self.conversion other.conversion)) && (Gen.iso19111.model.CoordinateSystem.is_equivalent_to (α := α) self.coordinate_system other.coordinate_system)

@[nospecialize] def Gen.iso19111.model.CompoundCRS.is_equivalent_to.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.iso19111.model.CompoundCRS.is_equivalent_to.Cycle α :=
  match n with
  | 0 => fun _ => {
      iso19111_model_CompoundCRS_is_equivalent_to := fun self other => default
      iso19111_model_Crs_is_equivalent_to := fun self other => default
      iso19111_niche_DerivedCRS_is_equivalent_to := fun self other => default
    }
  | n + 1 => fun _ => {
      iso19111_model_CompoundCRS_is_equivalent_to := fun self other => Gen.iso19111.model.CompoundCRS.is_equivalent_to.once (α := α) (Gen.iso19111.model.CompoundCRS.is_equivalent_to.deep (α := α) n) self other
      iso19111_model_Crs_is_equivalent_to := fun self other => Gen.iso19111.model.Crs.is_equivalent_to.once (α := α) (Gen.iso19111.model.CompoundCRS.is_equivalent_to.deep (α := α) n) self other
      iso19111_niche_DerivedCRS_is_equivalent_to := fun self other => Gen.iso19111.niche.DerivedCRS.is_equivalent_to.once (α := α) (Gen.iso19111.model.CompoundCRS.is_equivalent_to.deep (α := α) n) self other
    }

@[nospecialize] def Gen.iso19111.model.CompoundCRS.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.CompoundCRS α)) (other : (Gen.iso19111.model.CompoundCRS α)) : Bool :=
  Gen.iso19111.model.CompoundCRS.is_equivalent_to.once (α := α) (Gen.iso19111.model.CompoundCRS.is_equivalent_to.deep (α := α) Rs.loopFuel) self other

@[nospecialize] def Gen.iso19111.model.Crs.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (other : (Gen.iso19111.model.Crs α)) : Bool :=
  Gen.iso19111.model.Crs.is_equivalent_to.once (α := α) (Gen.iso19111.model.CompoundCRS.is_equivalent_to.deep (α := α) Rs.loopFuel) self other

@[nospecialize] def Gen.iso19111.niche.DerivedCRS.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.niche.DerivedCRS α)) (other : (Gen.iso19111.niche.DerivedCRS α)) : Bool :=
  Gen.iso19111.niche.DerivedCRS.is_equivalent_to.once (α := α) (Gen.iso19111.model.CompoundCRS.is_equivalent_to.deep (α := α) Rs.loopFuel) self other

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.is_equivalent_to_with_database {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) (other : (Gen.iso19111.model.ProjectedCRS α)) (criterion : Gen.iso19111.equiv.Equivalence) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool := Id.run do
  if (Gen.iso19111.model.ProjectedCRS.is_equivalent_to_with (α := α) self other criterion) = true then
    return true
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return false
  let (Gen.iso19111.model.GeodeticCRS.Geographic left, Gen.iso19111.model.GeodeticCRS.Geographic right) := (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) self, Gen.iso19111.model.ProjectedCRS.base_crs (α := α) other)
    | return false
  return ((Gen.iso19111.model.GeographicCRS.is_equivalent_to_with_database (α := α) left right criterion db) && ((Gen.iso19111.equiv.projected_conversion_equivalent (α := α)) self other criterion)) && ((Gen.iso19111.equiv.cs_axes_match_for (α := α)) (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) self)) (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) other)) criterion)

@[nospecialize] def Gen.iso19111.model.Transformation.grids_known {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError Bool) := do
  let mut names : (Array String) := #[]
  for parameter in Gen.iso19111.model.Transformation.parameters' (α := α) self do
    match Gen.iso19111.model.Parameter.value' (α := α) parameter with
    | Gen.iso19111.model.ParameterValue.Filename text =>
      names := names ++ (Rs.split text (Rs.pChar ','))
    | _ =>
      pure ()
  if names.isEmpty = true then
    return false
  let mut known := true
  for name in names do
    let t'3 ← Gen.iso19111.factory.DatabaseContext.grid_lookup (α := α) db name Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable
    let grid := t'3.info
    known := known && (((!grid.package_name.isEmpty) || ((!grid.url.isEmpty) && grid.open_license)) || grid.available)
  return known

end ProjModel

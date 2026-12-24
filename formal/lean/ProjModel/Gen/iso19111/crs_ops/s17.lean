-- Written by formal/extract from src/iso19111/crs_ops.rs, src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.crs_ops.s04
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s16
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

mutual

partial def Gen.iso19111.crs_ops.demote_bound {α : Type} [Num α] (crs : (Gen.iso19111.model.BoundCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) := Id.run do
  let source := Gen.iso19111.model.Crs.demote_to_2d (α := α) crs.source db
  if ((Gen.iso19111.crs_ops.operation_has_towgs84 (α := α)) crs.transformation) = true then
    return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source (Gen.iso19111.model.Crs.demote_to_2d (α := α) crs.target db) ((Gen.iso19111.crs_ops.demote_operation (α := α)) crs.transformation db))
  else
    let mut bound := crs
    bound := ({ bound with source := source } : (Gen.iso19111.model.BoundCRS α))
    return Gen.iso19111.model.Crs.Bound bound

partial def Gen.iso19111.crs_ops.demote_derived_geographic {α : Type} [Num α] (crs : (Gen.iso19111.niche.DerivedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) := Id.run do
  let Gen.iso19111.model.CoordinateSystem.Ellipsoidal cs := crs.coordinate_system
    | return Gen.iso19111.model.Crs.Derived crs
  if (Int.ofNat cs.axes.size) ≠ (3 : Int) then
    return Gen.iso19111.model.Crs.Derived crs
  let mut coordinate_system := cs
  coordinate_system := ({ coordinate_system with axes := Rs.slice coordinate_system.axes 0 (2 : Int) } : (Gen.iso19111.model.EllipsoidalCS α))
  return Gen.iso19111.model.Crs.Derived ({ identified := (Gen.iso19111.model.Identified.named (α := α)) (Gen.iso19111.niche.DerivedCRS.name (α := α) crs), base := Gen.iso19111.model.Crs.demote_to_2d (α := α) (Gen.iso19111.niche.DerivedCRS.base_crs (α := α) crs) db, conversion := crs.conversion, coordinate_system := Gen.iso19111.model.CoordinateSystem.Ellipsoidal coordinate_system } : (Gen.iso19111.niche.DerivedCRS α))

partial def Gen.iso19111.crs_ops.demote_operation {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let Gen.iso19111.model.CoordinateOperation.Transformation transformation := operation
    | return operation
  let mut transformation'2 := transformation
  let t'3 := transformation'2.source
  transformation'2 := ({ transformation'2 with source := none } : (Gen.iso19111.model.Transformation α))
  match t'3 with
  | some source =>
    transformation'2 := ({ transformation'2 with source := some (Gen.iso19111.model.Crs.demote_to_2d (α := α) source db) } : (Gen.iso19111.model.Transformation α))
  | _ =>
    pure ()
  let t'6 := transformation'2.target
  transformation'2 := ({ transformation'2 with target := none } : (Gen.iso19111.model.Transformation α))
  match t'6 with
  | some target =>
    transformation'2 := ({ transformation'2 with target := some (Gen.iso19111.model.Crs.demote_to_2d (α := α) target db) } : (Gen.iso19111.model.Transformation α))
  | _ =>
    pure ()
  return Gen.iso19111.model.CoordinateOperation.Transformation transformation'2

partial def Gen.iso19111.model.Crs.demote_to_2d {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) :=
  (let t'1 := self; match t'1 with | Gen.iso19111.model.Crs.Geographic crs => Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) crs db) | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) => Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) crs db) | Gen.iso19111.model.Crs.Projected crs => Gen.iso19111.model.Crs.Projected (Gen.iso19111.model.ProjectedCRS.demote_to_2d (α := α) crs db) | Gen.iso19111.model.Crs.DerivedProjected crs => Gen.iso19111.model.Crs.DerivedProjected (Gen.iso19111.model.DerivedProjectedCRS.demote_to_2d (α := α) crs db) | Gen.iso19111.model.Crs.Derived crs => (if ((Gen.iso19111.niche.DerivedCRS.kind (α := α) crs) = Gen.iso19111.niche.DerivedKind.Geographic) then ((Gen.iso19111.crs_ops.demote_derived_geographic (α := α)) crs db) else (match t'1 with | Gen.iso19111.model.Crs.Bound crs => (Gen.iso19111.crs_ops.demote_bound (α := α)) crs db | Gen.iso19111.model.Crs.Engineering crs => Gen.iso19111.model.Crs.Engineering (Gen.iso19111.model.EngineeringCRS.demote_to_2d (α := α) crs) | Gen.iso19111.model.Crs.Compound crs => (Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) crs) 0).getD self | _ => self)) | _ => (match t'1 with | Gen.iso19111.model.Crs.Bound crs => (Gen.iso19111.crs_ops.demote_bound (α := α)) crs db | Gen.iso19111.model.Crs.Engineering crs => Gen.iso19111.model.Crs.Engineering (Gen.iso19111.model.EngineeringCRS.demote_to_2d (α := α) crs) | Gen.iso19111.model.Crs.Compound crs => (Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) crs) 0).getD self | _ => self))

end

end ProjModel

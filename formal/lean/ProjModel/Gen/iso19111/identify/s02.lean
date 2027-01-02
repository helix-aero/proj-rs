-- Written by formal/extract from src/iso19111/identify.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.identify.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.identify.promoted_properties {α : Type} [Num α] (source : (Gen.iso19111.model.Identified α)) : (Gen.iso19111.model.Identified α) := Id.run do
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) source.name
  identified := ({ identified with domains := (source.domains.filter (fun (domain : (Gen.iso19111.model.ObjectDomain α)) => (((domain.area.isSome || domain.south.isSome) || domain.west.isSome) || domain.north.isSome) || domain.east.isSome)).map (fun (domain : (Gen.iso19111.model.ObjectDomain α)) => ({ domain with scope := none } : (Gen.iso19111.model.ObjectDomain α))) } : (Gen.iso19111.model.Identified α))
  let mut t'1 : String := default
  let t'2 := source.identifiers
  let part__3 := t'2
  if ((part__3.size = 1)) then
    let identifier := Rs.idx part__3 0
    let mut remarks := "Promoted to 3D from " ++ (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) ++ ":" ++ (Gen.iso19111.model.Identifier.code' (α := α) identifier)
    if ¬ (source.remarks.isEmpty = true) then
      remarks := remarks ++ ". "
      remarks := remarks ++ source.remarks
    t'1 := remarks
  else
    match t'2 with
    | _ =>
      t'1 := source.remarks
  identified := ({ identified with remarks := t'1 } : (Gen.iso19111.model.Identified α))
  return identified

@[nospecialize] def Gen.iso19111.identify.as_geodetic {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeodeticCRS α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic crs'1 => some (Gen.iso19111.model.GeodeticCRS.Geographic crs'1) | Gen.iso19111.model.Crs.Geodetic crs'2 => some crs'2 | _ => none

@[nospecialize] def Gen.iso19111.identify.owning_frame {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) : (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) := Id.run do
  match Gen.iso19111.model.GeodeticCRS.datum (α := α) crs with
  | some datum =>
    return some datum
  | _ =>
    pure ()
  match (Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) crs).bind (Gen.iso19111.model.DatumEnsemble.as_datum (α := α)) with
  | some (Gen.iso19111.model.Datum.Geodetic frame) =>
    return some frame
  | _ =>
    return none

structure Gen.iso19111.identify.Hit (α : Type) where
  crs : (Gen.iso19111.model.GeodeticCRS α)
  confidence : Int
deriving Inhabited

@[nospecialize] def Gen.iso19111.identify.axis_order {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) : Gen.iso19111.equiv.IdentifyAxisOrder :=
  (let t'1 := crs; match t'1 with | Gen.iso19111.model.GeodeticCRS.Geographic crs'2 => (if (crs'2.implicit_cs = true) then Gen.iso19111.equiv.IdentifyAxisOrder.Implicit else (match t'1 with | _ => Gen.iso19111.equiv.IdentifyAxisOrder.Exact)) | _ => (match t'1 with | _ => Gen.iso19111.equiv.IdentifyAxisOrder.Exact))

@[nospecialize] def Gen.iso19111.identify.geodetic_type {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) : String :=
  (let t'1 := crs; match t'1 with | Gen.iso19111.model.GeodeticCRS.Geocentric _ => "geocentric" | Gen.iso19111.model.GeodeticCRS.Geographic crs'2 => (if ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs'2)).size) = (2 : Int)) then "geographic 2D" else (match t'1 with | Gen.iso19111.model.GeodeticCRS.Geographic _ => "geographic 3D" | Gen.iso19111.model.GeodeticCRS.Spherical _ => "" | _ => default)) | _ => (match t'1 with | Gen.iso19111.model.GeodeticCRS.Geographic _ => "geographic 3D" | Gen.iso19111.model.GeodeticCRS.Spherical _ => "" | _ => default))

@[nospecialize] def Gen.iso19111.identify.to_crs {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) : (Gen.iso19111.model.Crs α) :=
  match crs with | Gen.iso19111.model.GeodeticCRS.Geographic crs'1 => Gen.iso19111.model.Crs.Geographic crs'1 | other => Gen.iso19111.model.Crs.Geodetic other

@[nospecialize] def Gen.iso19111.identify.axis_list {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) : (Array (Gen.iso19111.model.Axis α)) :=
  Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.GeodeticCRS.coordinate_system (α := α) crs)

@[nospecialize] def Gen.iso19111.identify.ellipsoid_name_is_crs_name {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) : Bool :=
  (Option.map (fun (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) => (Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) (Gen.iso19111.model.Ellipsoid.name (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) frame)) (Gen.iso19111.model.GeodeticCRS.name (α := α) crs)) ((Gen.iso19111.identify.owning_frame (α := α)) crs)).getD false

@[nospecialize] def Gen.iso19111.identify.latitude_longitude_base {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) : (Option (Gen.iso19111.model.GeographicCRS α)) := Id.run do
  let axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs)
  if (((Int.ofNat axes.size) = (2 : Int)) ∧ ((Gen.iso19111.model.Axis.direction' (α := α) (Rs.idx axes (0 : Int))) = "east")) ∧ ((Gen.iso19111.model.Axis.direction' (α := α) (Rs.idx axes (1 : Int))) = "north") then
    return some ({ identified := (Gen.iso19111.model.Identified.named (α := α)) (Gen.iso19111.model.GeographicCRS.name (α := α) crs), datum := crs.datum, ensemble := crs.ensemble, coordinate_system := (Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude (α := α)) (Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx axes (0 : Int))), implicit_cs := false } : (Gen.iso19111.model.GeographicCRS α))
  return none

@[nospecialize] def Gen.iso19111.identify.has_implicit_cs {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  match crs with | Gen.iso19111.model.Crs.Geographic crs'1 | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs'1) => crs'1.implicit_cs | _ => false

@[nospecialize] def Gen.iso19111.identify.sort_compound_hits {α : Type} [Num α] (this_name : String) (hits : (Array ((Gen.iso19111.model.CompoundCRS α) × Int))) : (Array ((Gen.iso19111.model.CompoundCRS α) × Int)) := Id.run do
  let mut hits := hits
  hits := Rs.sortBy (fun ((left, left_confidence) : ((Gen.iso19111.model.CompoundCRS α) × Int)) ((right, right_confidence) : ((Gen.iso19111.model.CompoundCRS α) × Int)) => Ordering.then (Ordering.then (Rs.cmpI right_confidence left_confidence) ((Gen.iso19111.identify.prefer (α := α)) (decide ((Gen.iso19111.model.CompoundCRS.name (α := α) left) = this_name)) (decide ((Gen.iso19111.model.CompoundCRS.name (α := α) right) = this_name)))) (Rs.cmpS (Gen.iso19111.model.CompoundCRS.name (α := α) left) (Gen.iso19111.model.CompoundCRS.name (α := α) right))) hits
  return hits

@[nospecialize] def Gen.iso19111.identify.frame_name {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) : String :=
  (Option.map (fun (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) => Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame) ((Gen.iso19111.identify.owning_frame (α := α)) crs)).getD default

@[nospecialize] def Gen.iso19111.identify.sort_projected_hits {α : Type} [Num α] (this_name : String) (hits : (Array ((Gen.iso19111.model.ProjectedCRS α) × Int))) : (Array ((Gen.iso19111.model.ProjectedCRS α) × Int)) := Id.run do
  let mut hits := hits
  hits := Rs.sortBy (fun ((left, left_confidence) : ((Gen.iso19111.model.ProjectedCRS α) × Int)) ((right, right_confidence) : ((Gen.iso19111.model.ProjectedCRS α) × Int)) => Ordering.then (Ordering.then (Rs.cmpI right_confidence left_confidence) ((Gen.iso19111.identify.prefer (α := α)) (decide ((Gen.iso19111.model.ProjectedCRS.name (α := α) left) = this_name)) (decide ((Gen.iso19111.model.ProjectedCRS.name (α := α) right) = this_name)))) (Rs.cmpS (Gen.iso19111.model.ProjectedCRS.name (α := α) left) (Gen.iso19111.model.ProjectedCRS.name (α := α) right))) hits
  return hits

@[nospecialize] def Gen.iso19111.identify.easting_northing_metre {α : Type} [Num α] (cs : (Gen.iso19111.model.CartesianCS α)) : Bool :=
  (let axes := Gen.iso19111.model.CartesianCS.axes' (α := α) cs; (((((decide ((Int.ofNat axes.size) ≥ (2 : Int))) && (decide ((Gen.iso19111.model.Axis.direction' (α := α) (Rs.idx axes (0 : Int))) = "east"))) && (decide ((Gen.iso19111.model.Axis.direction' (α := α) (Rs.idx axes (1 : Int))) = "north"))) && (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx axes (0 : Int)))) = "metre"))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx axes (0 : Int)))) - (1.0 : α))) ≤ (1.0e-10 : α)))) && (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx axes (1 : Int)))) = "metre")))

end ProjModel

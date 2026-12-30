-- Written by formal/extract from src/iso19111/geodetic_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.geodetic_ops.coordinate_systems_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.GeographicCRS α)) (right : (Gen.iso19111.model.GeographicCRS α)) : Bool :=
  (let (left'1, right'2) := (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) left), Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) right)); (decide ((Int.ofNat left'1.size) = (Int.ofNat right'2.size))) && ((left'1.zip right'2).all (fun ((left'3, right'4) : ((Gen.iso19111.model.Axis α) × (Gen.iso19111.model.Axis α))) => ((decide ((Gen.iso19111.model.Axis.direction' (α := α) left'3) = (Gen.iso19111.model.Axis.direction' (α := α) right'4))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left'3)) - (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) right'4)))) < (1.0e-12 : α)))) && (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left'3)) = (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) right'4)))))))

@[nospecialize] def Gen.iso19111.geodetic_ops.latitude_first {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) : (Option Bool) :=
  (let directions := (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs)).map (Gen.iso19111.model.Axis.direction' (α := α)); (let t'1 := directions; (let part__2 := t'1; if (((part__2.size = 2) ∧ ((Rs.idx part__2 0) = "north") ∧ ((Rs.idx part__2 1) = "east")) ∨ ((part__2.size = 3) ∧ ((Rs.idx part__2 0) = "north") ∧ ((Rs.idx part__2 1) = "east") ∧ ((Rs.idx part__2 2) = "up"))) then (some true) else (let part__3 := t'1; if (((part__3.size = 2) ∧ ((Rs.idx part__3 0) = "east") ∧ ((Rs.idx part__3 1) = "north")) ∨ ((part__3.size = 3) ∧ ((Rs.idx part__3 0) = "east") ∧ ((Rs.idx part__3 1) = "north") ∧ ((Rs.idx part__3 2) = "up"))) then (some false) else (match t'1 with | _ => none)))))

@[nospecialize] def Gen.iso19111.geodetic_ops.axis_reversal_between {α : Type} [Num α] (left : (Gen.iso19111.model.GeographicCRS α)) (right : (Gen.iso19111.model.GeographicCRS α)) : Bool :=
  (!((Gen.iso19111.geodetic_ops.coordinate_systems_equivalent (α := α)) left right)) && (match ((Gen.iso19111.geodetic_ops.latitude_first (α := α)) left, (Gen.iso19111.geodetic_ops.latitude_first (α := α)) right) with | (some true, some false) | (some false, some true) => true | _ => false)

@[nospecialize] def Gen.iso19111.geodetic_ops.vertical_unit {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) : α :=
  (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs)) (2 : Int))).getD (1.0 : α)

@[nospecialize] def Gen.iso19111.geodetic_ops.is_geocentric {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  match crs with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false

@[nospecialize] def Gen.iso19111.geodetic_ops.is_spherical_planetocentric {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool := Id.run do
  let Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical spherical) := crs
    | return false
  return (let part__2 := Gen.iso19111.model.SphericalCS.axes' (α := α) spherical.coordinate_system; if ((part__2.size = 2)) ∧ (let first := Rs.idx part__2 0; let second := Rs.idx part__2 1; ((((Rs.eqIgnoreCase (Gen.iso19111.model.Axis.name' (α := α) first) "planetocentric latitude") = true) ∧ ((Rs.eqIgnoreCase (Gen.iso19111.model.Axis.name' (α := α) second) "planetocentric longitude") = true)) ∨ (((Rs.eqIgnoreCase (Gen.iso19111.model.Axis.name' (α := α) first) "planetocentric longitude") = true) ∧ ((Rs.eqIgnoreCase (Gen.iso19111.model.Axis.name' (α := α) second) "planetocentric latitude") = true)))) then (let first := Rs.idx part__2 0; let second := Rs.idx part__2 1; true) else (match Gen.iso19111.model.SphericalCS.axes' (α := α) spherical.coordinate_system with | _ => false))

end ProjModel

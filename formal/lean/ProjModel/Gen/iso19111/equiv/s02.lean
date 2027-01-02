-- Written by formal/extract from src/iso19111/equiv.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s01
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.equiv.extensions_compatible {α : Type} [Num α] (left : (Gen.iso19111.model.Identified α)) (right : (Gen.iso19111.model.Identified α)) : Bool :=
  decide (left.extension_proj4.isSome = right.extension_proj4.isSome)

@[nospecialize] def Gen.iso19111.equiv.ensemble_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.DatumEnsemble α)) (right : (Gen.iso19111.model.DatumEnsemble α)) : Bool :=
  (Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.DatumEnsemble.name (α := α) left) (Gen.iso19111.model.DatumEnsemble.name (α := α) right)

@[nospecialize] def Gen.iso19111.equiv.ellipsoid_equivalent_by {α : Type} [Num α] (left : (Gen.iso19111.model.Ellipsoid α)) (right : (Gen.iso19111.model.Ellipsoid α)) (names : (String → String → Bool)) : Bool :=
  (((names (Gen.iso19111.model.Ellipsoid.name (α := α) left) (Gen.iso19111.model.Ellipsoid.name (α := α) right)) && (decide (Num.eq (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) left)) (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) right))))) && (decide (Num.eq (Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) left) (Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) right)))) && (match (Gen.iso19111.model.Ellipsoid.semi_minor_axis (α := α) left, Gen.iso19111.model.Ellipsoid.semi_minor_axis (α := α) right) with | (some left'1, some right'2) => decide (Num.eq (Gen.iso19111.model.Measure.si_value (α := α) left'1) (Gen.iso19111.model.Measure.si_value (α := α) right'2)) | (none, none) => true | _ => false)

@[nospecialize] def Gen.iso19111.equiv.ellipsoid_equivalent_criterion {α : Type} [Num α] (left : (Gen.iso19111.model.Ellipsoid α)) (right : (Gen.iso19111.model.Ellipsoid α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  let strict := decide (criterion = Gen.iso19111.equiv.Equivalence.Strict)
  if (strict = true) ∧ (¬ (((Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.Ellipsoid.name (α := α) left) (Gen.iso19111.model.Ellipsoid.name (α := α) right)) = true)) then
    return false
  if (¬ (strict = true)) ∧ (((Gen.iso19111.model.Ellipsoid.name (α := α) left) = (Gen.iso19111.equiv.CLARKE_1880_MOD (α := α) : String)) ∨ ((Gen.iso19111.model.Ellipsoid.name (α := α) right) = (Gen.iso19111.equiv.CLARKE_1880_MOD (α := α) : String))) then
    let major := Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) left)
    let flattening := Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) left
    return ((Gen.iso19111.equiv.close_si (α := α)) major (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) right)) (1.0e-8 : α)) && ((Gen.iso19111.equiv.close_si (α := α)) flattening (Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) right) (1.0e-5 : α))
  if ¬ (((Gen.iso19111.equiv.measure_equivalent (α := α)) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) left) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) right) criterion) = true) then
    return false
  match (Gen.iso19111.model.Ellipsoid.semi_minor_axis (α := α) left, Gen.iso19111.model.Ellipsoid.semi_minor_axis (α := α) right) with
  | (some left_minor, some right_minor) =>
    if ¬ (((Gen.iso19111.equiv.measure_equivalent (α := α)) left_minor right_minor criterion) = true) then
      return false
  | _ =>
    pure ()
  match (Gen.iso19111.model.Ellipsoid.declared_inverse_flattening (α := α) left, Gen.iso19111.model.Ellipsoid.declared_inverse_flattening (α := α) right) with
  | (some left_rf, some right_rf) =>
    if ¬ (((Gen.iso19111.equiv.measure_equivalent (α := α)) ((Gen.iso19111.model.Measure.scale (α := α)) left_rf) ((Gen.iso19111.model.Measure.scale (α := α)) right_rf) criterion) = true) then
      return false
  | _ =>
    pure ()
  if strict = true then
    return (decide ((Gen.iso19111.model.Ellipsoid.semi_minor_axis (α := α) left).isSome = (Gen.iso19111.model.Ellipsoid.semi_minor_axis (α := α) right).isSome)) && (decide ((Gen.iso19111.model.Ellipsoid.declared_inverse_flattening (α := α) left).isSome = (Gen.iso19111.model.Ellipsoid.declared_inverse_flattening (α := α) right).isSome))
  else
    return (Gen.iso19111.equiv.measure_equivalent (α := α)) (Gen.iso19111.model.Ellipsoid.computed_semi_minor_axis (α := α) left) (Gen.iso19111.model.Ellipsoid.computed_semi_minor_axis (α := α) right) criterion

@[nospecialize] def Gen.iso19111.equiv.geodetic_motion {α : Type} [Num α] (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) : (Option String) :=
  Option.map (fun (_ : α) => (Gen.iso19111.model.GeodeticReferenceFrame.deformation_model' (α := α) frame).getD "") (Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch (α := α) frame)

@[nospecialize] def Gen.iso19111.equiv.meridian_equivalent_criterion {α : Type} [Num α] (left : (Gen.iso19111.model.PrimeMeridian α)) (right : (Gen.iso19111.model.PrimeMeridian α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  ((Gen.iso19111.equiv.object_name_equivalent (α := α)) (Gen.iso19111.model.PrimeMeridian.name (α := α) left) (Gen.iso19111.model.PrimeMeridian.name (α := α) right) criterion) && (if criterion = Gen.iso19111.equiv.Equivalence.Strict then (decide ((Num.abs ((Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) left)) - (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) right)))) ≤ (1.0e-12 : α))) else ((Gen.iso19111.equiv.close_si (α := α)) (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) left)) (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.PrimeMeridian.longitude' (α := α) right)) (1.0e-8 : α)))

@[nospecialize] def Gen.iso19111.equiv.shares_epsg_code {α : Type} [Num α] (left : (Gen.iso19111.model.GeodeticReferenceFrame α)) (right : (Gen.iso19111.model.GeodeticReferenceFrame α)) : Bool :=
  (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) left).any (fun (a : Gen.iso19111.model.Identifier) => (decide ((Gen.iso19111.model.Identifier.code_space' (α := α) a) = "EPSG")) && ((Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) right).any (fun (b : Gen.iso19111.model.Identifier) => (decide ((Gen.iso19111.model.Identifier.code_space' (α := α) b) = "EPSG")) && (decide ((Gen.iso19111.model.Identifier.code' (α := α) b) = (Gen.iso19111.model.Identifier.code' (α := α) a))))))

@[nospecialize] def Gen.iso19111.equiv.frame_equivalent_by {α : Type} [Num α] (left : (Gen.iso19111.model.GeodeticReferenceFrame α)) (right : (Gen.iso19111.model.GeodeticReferenceFrame α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  ((((((Gen.iso19111.equiv.datum_name_equivalent (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) right) criterion) || ((Gen.iso19111.equiv.shares_epsg_code (α := α)) left right)) && ((Gen.iso19111.equiv.epoch_equivalent (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch (α := α) right) criterion)) && ((Gen.iso19111.equiv.models_equivalent (α := α)) ((Gen.iso19111.equiv.geodetic_motion (α := α)) left) ((Gen.iso19111.equiv.geodetic_motion (α := α)) right))) && (if criterion = Gen.iso19111.equiv.Equivalence.Strict then ((Gen.iso19111.equiv.ellipsoid_equivalent_by (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) right) (Gen.iso19111.equiv.same_name (α := α))) else ((Gen.iso19111.equiv.ellipsoid_equivalent_criterion (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) right) criterion))) && ((Gen.iso19111.equiv.meridian_equivalent_criterion (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) left) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) right) criterion)

@[nospecialize] def Gen.iso19111.equiv.frame_of {α : Type} [Num α] (datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) (ensemble : (Option (Gen.iso19111.model.DatumEnsemble α))) : (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) := do
  match datum with
  | some datum'1 =>
    return (← some datum'1)
  | _ =>
    pure ()
  let t'4 ← ensemble
  let ensemble'5 := t'4
  let t'6 ← (Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble'5).findSome? (fun (member : (Gen.iso19111.model.Datum α)) => match member with | Gen.iso19111.model.Datum.Geodetic frame => some frame | _ => none)
  let member := t'6
  let name := ((Gen.iso19111.model.ensemble_name_as_datum (α := α)) (Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble'5)).getD (Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble'5)
  some ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, ellipsoid := Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) member, prime_meridian := Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) member, frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.GeodeticReferenceFrame α))

@[nospecialize] def Gen.iso19111.equiv.geodetic_anchor_equivalent {α : Type} [Num α] (left : ((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α)))) (right : ((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α)))) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if criterion ≠ Gen.iso19111.equiv.Equivalence.Strict then
    match ((Gen.iso19111.equiv.frame_of (α := α)) left.1 left.2, (Gen.iso19111.equiv.frame_of (α := α)) right.1 right.2) with
    | (some left'1, some right'2) =>
      return (Gen.iso19111.equiv.frame_equivalent_by (α := α)) left'1 right'2 Gen.iso19111.equiv.Equivalence.Equivalent
    | _ =>
      return false
  match (left, right) with
  | ((some left'3, _), (some right'4, _)) =>
    return (Gen.iso19111.equiv.frame_equivalent_by (α := α)) left'3 right'4 criterion
  | ((none, some left'5), (none, some right'6)) =>
    return (Gen.iso19111.equiv.ensemble_equivalent (α := α)) left'5 right'6
  | _ =>
    return false

@[nospecialize] def Gen.iso19111.equiv.datum_frame {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) : (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) :=
  (Gen.iso19111.equiv.frame_of (α := α)) (Gen.iso19111.model.GeographicCRS.datum' (α := α) crs) (Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) crs)

@[nospecialize] def Gen.iso19111.equiv.frame_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.GeodeticReferenceFrame α)) (right : (Gen.iso19111.model.GeodeticReferenceFrame α)) : Bool :=
  (Gen.iso19111.equiv.frame_equivalent_by (α := α)) left right Gen.iso19111.equiv.Equivalence.Strict

@[nospecialize] def Gen.iso19111.equiv.geographic_anchor {α : Type} [Num α] (left : (Gen.iso19111.model.GeographicCRS α)) (right : (Gen.iso19111.model.GeographicCRS α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if criterion ≠ Gen.iso19111.equiv.Equivalence.Strict then
    match ((Gen.iso19111.equiv.datum_frame (α := α)) left, (Gen.iso19111.equiv.datum_frame (α := α)) right) with
    | (some left'1, some right'2) =>
      return (Gen.iso19111.equiv.frame_equivalent_by (α := α)) left'1 right'2 Gen.iso19111.equiv.Equivalence.Equivalent
    | _ =>
      return false
  match (Gen.iso19111.model.GeographicCRS.datum' (α := α) left, Gen.iso19111.model.GeographicCRS.datum' (α := α) right, Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) left, Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) right) with
  | (some left'3, some right'4, _, _) =>
    return (Gen.iso19111.equiv.frame_equivalent (α := α)) left'3 right'4
  | (none, none, some left'5, some right'6) =>
    return (Gen.iso19111.equiv.ensemble_equivalent (α := α)) left'5 right'6
  | _ =>
    return false

@[nospecialize] def Gen.iso19111.equiv.geographic_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.GeographicCRS α)) (right : (Gen.iso19111.model.GeographicCRS α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if (criterion = Gen.iso19111.equiv.Equivalence.Strict) ∧ (¬ (((Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.GeographicCRS.name (α := α) left) (Gen.iso19111.model.GeographicCRS.name (α := α) right)) = true)) then
    return false
  if ((((Gen.iso19111.equiv.extensions_compatible (α := α)) left.identified right.identified) = true) ∧ (((Gen.iso19111.equiv.geographic_anchor (α := α)) left right criterion) = true)) ∧ (((Gen.iso19111.equiv.cs_axes_match_for (α := α)) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) left)) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) right)) criterion) = true) then
    return true
  if ((criterion ≠ Gen.iso19111.equiv.Equivalence.ExceptAxisOrder) ∨ (left.identified.extension_proj4.isSome = true)) ∨ (right.identified.extension_proj4.isSome = true) then
    return false
  let mut swapped := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) right)
  if (Int.ofNat swapped.size) = (2 : Int) then
    swapped := swapped.reverse
  else
    if (Int.ofNat swapped.size) = (3 : Int) then
      swapped := Rs.setIdx (Rs.setIdx swapped (0 : Int) (Rs.idx swapped (1 : Int))) (1 : Int) (Rs.idx swapped (0 : Int))
    else
      return false
  return ((Gen.iso19111.equiv.geographic_anchor (α := α)) left right criterion) && ((Gen.iso19111.equiv.cs_axes_match_for (α := α)) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) left)) swapped criterion)

@[nospecialize] def Gen.iso19111.equiv.geodetic_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.GeodeticCRS α)) (right : (Gen.iso19111.model.GeodeticCRS α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  match (left, right) with | (Gen.iso19111.model.GeodeticCRS.Geographic left'1, Gen.iso19111.model.GeodeticCRS.Geographic right'2) => (Gen.iso19111.equiv.geographic_equivalent (α := α)) left'1 right'2 criterion | (Gen.iso19111.model.GeodeticCRS.Geocentric left'3, Gen.iso19111.model.GeodeticCRS.Geocentric right'4) => ((((decide (criterion ≠ Gen.iso19111.equiv.Equivalence.Strict)) || ((Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.GeocentricCRS.name (α := α) left'3) (Gen.iso19111.model.GeocentricCRS.name (α := α) right'4))) && ((Gen.iso19111.equiv.extensions_compatible (α := α)) left'3.identified right'4.identified)) && ((Gen.iso19111.equiv.geodetic_anchor_equivalent (α := α)) (Gen.iso19111.model.GeocentricCRS.datum' (α := α) left'3, left'3.ensemble) (Gen.iso19111.model.GeocentricCRS.datum' (α := α) right'4, right'4.ensemble) criterion)) && ((Gen.iso19111.equiv.cs_axes_match_for (α := α)) (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.GeocentricCRS.coordinate_system' (α := α) left'3)) (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.GeocentricCRS.coordinate_system' (α := α) right'4)) criterion) | (Gen.iso19111.model.GeodeticCRS.Spherical left'5, Gen.iso19111.model.GeodeticCRS.Spherical right'6) => ((((decide (criterion ≠ Gen.iso19111.equiv.Equivalence.Strict)) || ((Gen.iso19111.equiv.same_name (α := α)) left'5.identified.name right'6.identified.name)) && ((Gen.iso19111.equiv.extensions_compatible (α := α)) left'5.identified right'6.identified)) && ((Gen.iso19111.equiv.geodetic_anchor_equivalent (α := α)) (left'5.datum, left'5.ensemble) (right'6.datum, right'6.ensemble) criterion)) && ((Gen.iso19111.equiv.cs_axes_match_for (α := α)) left'5.coordinate_system.axes right'6.coordinate_system.axes criterion) | _ => false

@[nospecialize] def Gen.iso19111.equiv.spherical_pair_parameters_match {α : Type} [Num α] (left : (Gen.iso19111.model.Conversion α)) (right : (Gen.iso19111.model.Conversion α)) : Bool :=
  (let covered := fun (from' : (Gen.iso19111.model.Conversion α)) (other : (Gen.iso19111.model.Conversion α)) => (Gen.iso19111.model.Conversion.parameters' (α := α) from').all (fun (parameter : (Gen.iso19111.model.Parameter α)) => match (Gen.iso19111.model.Conversion.parameters' (α := α) other).find? (fun (candidate : (Gen.iso19111.model.Parameter α)) => decide ((Gen.iso19111.model.Parameter.code' (α := α) candidate) = (Gen.iso19111.model.Parameter.code' (α := α) parameter))) with | some found => (Gen.iso19111.equiv.parameter_value_equivalent (α := α)) parameter found | none => (match Gen.iso19111.model.Parameter.value' (α := α) parameter with | Gen.iso19111.model.ParameterValue.Measure measure => (if (Num.eq (Gen.iso19111.model.Measure.value' (α := α) measure) (0.0 : α)) then true else (match Gen.iso19111.model.Parameter.value' (α := α) parameter with | _ => false)) | _ => (match Gen.iso19111.model.Parameter.value' (α := α) parameter with | _ => false))); (covered left right) && (covered right left))

@[nospecialize] def Gen.iso19111.equiv.coordinate_system_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.CoordinateSystem α)) (right : (Gen.iso19111.model.CoordinateSystem α)) : Bool :=
  (decide ((Int.ofNat (Gen.iso19111.model.CoordinateSystem.ctorIdx left)) = (Int.ofNat (Gen.iso19111.model.CoordinateSystem.ctorIdx right)))) && ((Gen.iso19111.equiv.cs_axes_match_refs (α := α)) (Gen.iso19111.model.CoordinateSystem.axes (α := α) left) (Gen.iso19111.model.CoordinateSystem.axes (α := α) right))

@[nospecialize] def Gen.iso19111.equiv.transformation_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Transformation α)) (right : (Gen.iso19111.model.Transformation α)) : Bool :=
  ((((Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.Transformation.name (α := α) left) (Gen.iso19111.model.Transformation.name (α := α) right)) && (decide ((Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) left)) = (Gen.iso19111.model.OperationMethod.code' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) right))))) && (decide ((Int.ofNat (Gen.iso19111.model.Transformation.parameters' (α := α) left).size) = (Int.ofNat (Gen.iso19111.model.Transformation.parameters' (α := α) right).size)))) && (((Gen.iso19111.model.Transformation.parameters' (α := α) left).zip (Gen.iso19111.model.Transformation.parameters' (α := α) right)).all (fun ((left'1, right'2) : ((Gen.iso19111.model.Parameter α) × (Gen.iso19111.model.Parameter α))) => (Gen.iso19111.equiv.parameter_equivalent (α := α)) left'1 right'2))

@[nospecialize] def Gen.iso19111.equiv.axes_direction_and_unit {α : Type} [Num α] (left : (Gen.iso19111.model.CoordinateSystem α)) (right : (Gen.iso19111.model.CoordinateSystem α)) : Bool :=
  (let left_axes := Gen.iso19111.model.CoordinateSystem.axes (α := α) left; let right_axes := Gen.iso19111.model.CoordinateSystem.axes (α := α) right; ((decide ((Int.ofNat (Gen.iso19111.model.CoordinateSystem.ctorIdx left)) = (Int.ofNat (Gen.iso19111.model.CoordinateSystem.ctorIdx right)))) && (decide ((Int.ofNat left_axes.size) = (Int.ofNat right_axes.size)))) && ((left_axes.zip right_axes).all (fun ((left'1, right'2) : ((Gen.iso19111.model.Axis α) × (Gen.iso19111.model.Axis α))) => (decide ((Gen.iso19111.model.Axis.direction' (α := α) left'1) = (Gen.iso19111.model.Axis.direction' (α := α) right'2))) && ((Gen.iso19111.equiv.close_si (α := α)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) left'1)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) right'2)) (1.0e-10 : α)))))

@[nospecialize] def Gen.iso19111.equiv.cartesian_xy_versus_en {α : Type} [Num α] (left : (Gen.iso19111.model.CoordinateSystem α)) (right : (Gen.iso19111.model.CoordinateSystem α)) : Bool := Id.run do
  let (Gen.iso19111.model.CoordinateSystem.Cartesian left'1, Gen.iso19111.model.CoordinateSystem.Cartesian right'2) := (left, right)
    | return false
  let left'3 := Gen.iso19111.model.CartesianCS.axes' (α := α) left'1
  let right'4 := Gen.iso19111.model.CartesianCS.axes' (α := α) right'2
  if ((Int.ofNat left'3.size) ≠ (2 : Int)) ∨ ((Int.ofNat right'4.size) ≠ (2 : Int)) then
    return false
  let unspecified := fun (axes : (Array (Gen.iso19111.model.Axis α))) => axes.all (fun (axis : (Gen.iso19111.model.Axis α)) => decide ((Gen.iso19111.model.Axis.direction' (α := α) axis) = "unspecified"))
  if (¬ ((unspecified left'3) = true)) ∧ (¬ ((unspecified right'4) = true)) then
    return false
  return ((((decide ((Gen.iso19111.model.Axis.name' (α := α) (Rs.idx left'3 (0 : Int))) = "X")) && (decide ((Gen.iso19111.model.Axis.name' (α := α) (Rs.idx right'4 (0 : Int))) = "Easting"))) && (decide ((Gen.iso19111.model.Axis.name' (α := α) (Rs.idx left'3 (1 : Int))) = "Y"))) && (decide ((Gen.iso19111.model.Axis.name' (α := α) (Rs.idx right'4 (1 : Int))) = "Northing"))) || ((((decide ((Gen.iso19111.model.Axis.name' (α := α) (Rs.idx right'4 (0 : Int))) = "X")) && (decide ((Gen.iso19111.model.Axis.name' (α := α) (Rs.idx left'3 (0 : Int))) = "Easting"))) && (decide ((Gen.iso19111.model.Axis.name' (α := α) (Rs.idx right'4 (1 : Int))) = "Y"))) && (decide ((Gen.iso19111.model.Axis.name' (α := α) (Rs.idx left'3 (1 : Int))) = "Northing")))

@[nospecialize] def Gen.iso19111.equiv.engineering_datum_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.EngineeringDatum α)) (right : (Gen.iso19111.model.EngineeringDatum α)) : Bool := Id.run do
  let unknown := fun (name : String) => name.isEmpty || (decide (name = "Unknown engineering datum"))
  if ((unknown (Gen.iso19111.model.EngineeringDatum.name (α := α) left)) = true) ∧ ((unknown (Gen.iso19111.model.EngineeringDatum.name (α := α) right)) = true) then
    return true
  return (Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.EngineeringDatum.name (α := α) left) (Gen.iso19111.model.EngineeringDatum.name (α := α) right)

@[nospecialize] def Gen.iso19111.equiv.vertical_motion {α : Type} [Num α] (frame : (Gen.iso19111.model.VerticalReferenceFrame α)) : (Option String) :=
  Option.map (fun (_ : α) => (Gen.iso19111.model.VerticalReferenceFrame.deformation_model' (α := α) frame).getD "") (Gen.iso19111.model.VerticalReferenceFrame.frame_reference_epoch (α := α) frame)

@[nospecialize] def Gen.iso19111.equiv.vertical_anchor {α : Type} [Num α] (left : (Gen.iso19111.model.VerticalCRS α)) (right : (Gen.iso19111.model.VerticalCRS α)) : Bool :=
  match (Gen.iso19111.model.VerticalCRS.datum' (α := α) left, Gen.iso19111.model.VerticalCRS.datum' (α := α) right, Gen.iso19111.model.VerticalCRS.datum_ensemble (α := α) left, Gen.iso19111.model.VerticalCRS.datum_ensemble (α := α) right) with | (some left'1, some right'2, _, _) => (((Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.VerticalReferenceFrame.name (α := α) left'1) (Gen.iso19111.model.VerticalReferenceFrame.name (α := α) right'2)) && ((Gen.iso19111.equiv.same_epoch (α := α)) (Gen.iso19111.model.VerticalReferenceFrame.frame_reference_epoch (α := α) left'1) (Gen.iso19111.model.VerticalReferenceFrame.frame_reference_epoch (α := α) right'2))) && ((Gen.iso19111.equiv.models_equivalent (α := α)) ((Gen.iso19111.equiv.vertical_motion (α := α)) left'1) ((Gen.iso19111.equiv.vertical_motion (α := α)) right'2)) | (none, none, some left'3, some right'4) => (Gen.iso19111.equiv.ensemble_equivalent (α := α)) left'3 right'4 | _ => false

@[nospecialize] def Gen.iso19111.equiv.meridian_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.PrimeMeridian α)) (right : (Gen.iso19111.model.PrimeMeridian α)) : Bool :=
  (Gen.iso19111.equiv.meridian_equivalent_criterion (α := α)) left right Gen.iso19111.equiv.Equivalence.Strict

@[nospecialize] def Gen.iso19111.equiv.geodetic_frame {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) :=
  match crs with | Gen.iso19111.model.Crs.Geographic crs'1 => (Gen.iso19111.equiv.datum_frame (α := α)) crs'1 | Gen.iso19111.model.Crs.Geodetic crs'2 => (Gen.iso19111.equiv.frame_of (α := α)) (Gen.iso19111.model.GeodeticCRS.datum (α := α) crs'2) (Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) crs'2) | _ => none

@[nospecialize] def Gen.iso19111.equiv.datum_equivalent_to_frame {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) : Bool :=
  (Option.map (fun (left : (Gen.iso19111.model.GeodeticReferenceFrame α)) => (Gen.iso19111.equiv.frame_equivalent_by (α := α)) left frame Gen.iso19111.equiv.Equivalence.Equivalent) ((Gen.iso19111.equiv.geodetic_frame (α := α)) crs)).getD false

@[nospecialize] def Gen.iso19111.equiv.ellipsoid_equivalent_loose {α : Type} [Num α] (left : (Gen.iso19111.model.Ellipsoid α)) (right : (Gen.iso19111.model.Ellipsoid α)) : Bool :=
  (Gen.iso19111.equiv.ellipsoid_equivalent_by (α := α)) left right (Gen.iso19111.equiv.equivalent_name (α := α))

@[nospecialize] def Gen.iso19111.equiv.same_geodetic_datum {α : Type} [Num α] (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) : Bool := Id.run do
  let (some left'1, some right'2) := ((Gen.iso19111.equiv.geodetic_frame (α := α)) left, (Gen.iso19111.equiv.geodetic_frame (α := α)) right)
    | return false
  if (decide (left'1.identified.name = "unknown")) ≠ (decide (right'2.identified.name = "unknown")) then
    return false
  return (Gen.iso19111.equiv.frame_equivalent (α := α)) left'1 right'2

@[nospecialize] def Gen.iso19111.equiv.geodetic_extensions_compatible {α : Type} [Num α] (left : (Gen.iso19111.model.GeodeticCRS α)) (right : (Gen.iso19111.model.GeodeticCRS α)) : Bool :=
  (let identified := fun (crs : (Gen.iso19111.model.GeodeticCRS α)) => match crs with | Gen.iso19111.model.GeodeticCRS.Geographic crs'1 => crs'1.identified.extension_proj4.isSome | Gen.iso19111.model.GeodeticCRS.Geocentric crs'2 => crs'2.identified.extension_proj4.isSome | Gen.iso19111.model.GeodeticCRS.Spherical crs'3 => crs'3.identified.extension_proj4.isSome; decide ((identified left) = (identified right)))

@[nospecialize] def Gen.iso19111.equiv.geographic_axes_for_identify {α : Type} [Num α] (left : (Gen.iso19111.model.GeographicCRS α)) (right : (Gen.iso19111.model.GeographicCRS α)) (axis_order : Gen.iso19111.equiv.IdentifyAxisOrder) : Bool := Id.run do
  let left_axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) left)
  let right_axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) right)
  if ((Gen.iso19111.equiv.directions_and_units (α := α)) left_axes right_axes) = true then
    return true
  return ((((decide (axis_order = Gen.iso19111.equiv.IdentifyAxisOrder.Implicit)) && (decide ((Int.ofNat left_axes.size) = (2 : Int)))) && (decide ((Int.ofNat right_axes.size) = (2 : Int)))) && ((Gen.iso19111.equiv.direction_and_unit (α := α)) (Rs.idx left_axes (0 : Int)) (Rs.idx right_axes (1 : Int)))) && ((Gen.iso19111.equiv.direction_and_unit (α := α)) (Rs.idx left_axes (1 : Int)) (Rs.idx right_axes (0 : Int)))

@[nospecialize] def Gen.iso19111.equiv.identify_axes_match {α : Type} [Num α] (this : (Gen.iso19111.model.GeodeticCRS α)) (candidate : (Gen.iso19111.model.GeodeticCRS α)) (axis_order : Gen.iso19111.equiv.IdentifyAxisOrder) : Bool :=
  match (this, candidate) with | (Gen.iso19111.model.GeodeticCRS.Geographic left, Gen.iso19111.model.GeodeticCRS.Geographic right) => (Gen.iso19111.equiv.geographic_axes_for_identify (α := α)) left right axis_order | (Gen.iso19111.model.GeodeticCRS.Geocentric left, Gen.iso19111.model.GeodeticCRS.Geocentric right) => (Gen.iso19111.equiv.directions_and_units (α := α)) (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.GeocentricCRS.coordinate_system' (α := α) left)) (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.GeocentricCRS.coordinate_system' (α := α) right)) | _ => false

@[nospecialize] def Gen.iso19111.equiv.identify_axes_swapped {α : Type} [Num α] (this : (Gen.iso19111.model.GeodeticCRS α)) (candidate : (Gen.iso19111.model.GeodeticCRS α)) : Bool := Id.run do
  let (Gen.iso19111.model.GeodeticCRS.Geographic left, Gen.iso19111.model.GeodeticCRS.Geographic right) := (this, candidate)
    | return false
  if right.identified.extension_proj4.isSome = true then
    return false
  let mut swapped := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) left)
  if ¬ ((decide ((2 : Int) ≤ (Int.ofNat swapped.size)) && decide ((Int.ofNat swapped.size) ≤ (3 : Int))) = true) then
    return false
  swapped := Rs.setIdx (Rs.setIdx swapped (0 : Int) (Rs.idx swapped (1 : Int))) (1 : Int) (Rs.idx swapped (0 : Int))
  return (Gen.iso19111.equiv.directions_and_units (α := α)) swapped (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) right))

@[nospecialize] def Gen.iso19111.equiv.ellipsoid_parameters_match {α : Type} [Num α] (left : (Gen.iso19111.model.Ellipsoid α)) (right : (Gen.iso19111.model.Ellipsoid α)) : Bool := Id.run do
  let major := Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) left)
  let other_major := Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) right)
  let flattening := Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) left
  let other := Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) right
  if ((Gen.iso19111.model.Ellipsoid.name (α := α) left) = "Clarke 1880 mod.") ∨ ((Gen.iso19111.model.Ellipsoid.name (α := α) right) = "Clarke 1880 mod.") then
    return ((Gen.iso19111.equiv.close_si (α := α)) major other_major (1.0e-8 : α)) && ((Gen.iso19111.equiv.close_si (α := α)) flattening other (1.0e-5 : α))
  if ¬ (((Gen.iso19111.equiv.close_si (α := α)) major other_major (1.0e-10 : α)) = true) then
    return false
  let scale := Num.max (Num.max (Num.abs flattening) (Num.abs other)) (1.0 : α)
  return decide ((Num.abs (flattening - other)) ≤ ((1.0e-10 : α) * scale))

@[nospecialize] def Gen.iso19111.equiv.vertical_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.VerticalReferenceFrame α)) (right : (Gen.iso19111.model.VerticalReferenceFrame α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  ((((Gen.iso19111.equiv.object_name_equivalent (α := α)) (Gen.iso19111.model.VerticalReferenceFrame.name (α := α) left) (Gen.iso19111.model.VerticalReferenceFrame.name (α := α) right) criterion) && (decide ((Gen.iso19111.model.VerticalReferenceFrame.realization_method' (α := α) left) = (Gen.iso19111.model.VerticalReferenceFrame.realization_method' (α := α) right)))) && ((Gen.iso19111.equiv.epoch_equivalent (α := α)) (Gen.iso19111.model.VerticalReferenceFrame.frame_reference_epoch (α := α) left) (Gen.iso19111.model.VerticalReferenceFrame.frame_reference_epoch (α := α) right) criterion)) && ((Gen.iso19111.equiv.models_equivalent (α := α)) ((Gen.iso19111.equiv.vertical_motion (α := α)) left) ((Gen.iso19111.equiv.vertical_motion (α := α)) right))

@[nospecialize] def Gen.iso19111.equiv.same_geographic_base {α : Type} [Num α] (left : (Gen.iso19111.model.GeographicCRS α)) (right : (Gen.iso19111.model.GeographicCRS α)) : Bool := Id.run do
  let (some left_frame, some right_frame) := ((Gen.iso19111.equiv.datum_frame (α := α)) left, (Gen.iso19111.equiv.datum_frame (α := α)) right)
    | return false
  if ¬ (((Gen.iso19111.equiv.frame_equivalent (α := α)) left_frame right_frame) = true) then
    return false
  match (Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) left)) 0), Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) right)) 0)) with
  | (some left_unit, some right_unit) =>
    return (decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) left_unit) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) right_unit))) && (decide (Num.eq left_unit.factor right_unit.factor))
  | _ =>
    return false

@[nospecialize] def Gen.iso19111.equiv.candidate_as_crs {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) : (Gen.iso19111.model.Crs α) :=
  match crs with | Gen.iso19111.model.GeodeticCRS.Geographic crs'1 => Gen.iso19111.model.Crs.Geographic crs'1 | other => Gen.iso19111.model.Crs.Geodetic other

@[nospecialize] def Gen.iso19111.equiv.identify_anchors {α : Type} [Num α] (this : (Gen.iso19111.model.GeodeticCRS α)) (candidate : (Gen.iso19111.model.GeodeticCRS α)) : Bool :=
  match (this, candidate) with | (Gen.iso19111.model.GeodeticCRS.Geographic left, Gen.iso19111.model.GeodeticCRS.Geographic right) => (Gen.iso19111.equiv.geographic_anchor (α := α)) left right Gen.iso19111.equiv.Equivalence.Strict | (Gen.iso19111.model.GeodeticCRS.Geocentric left, Gen.iso19111.model.GeodeticCRS.Geocentric right) => (match (Gen.iso19111.model.GeocentricCRS.datum' (α := α) left, Gen.iso19111.model.GeocentricCRS.datum' (α := α) right) with | (some left_datum, some right_datum) => (Gen.iso19111.equiv.frame_equivalent (α := α)) left_datum right_datum | _ => false) | _ => false

@[nospecialize] def Gen.iso19111.equiv.identify_equivalent {α : Type} [Num α] (this : (Gen.iso19111.model.GeodeticCRS α)) (candidate : (Gen.iso19111.model.GeodeticCRS α)) (axis_order : Gen.iso19111.equiv.IdentifyAxisOrder) : Bool :=
  ((Gen.iso19111.equiv.identify_anchors (α := α)) this candidate) && ((Gen.iso19111.equiv.identify_axes_match (α := α)) this candidate axis_order)

@[nospecialize] def Gen.iso19111.equiv.datum_equivalent {α : Type} [Num α] (left : (Gen.iso19111.model.Datum α)) (right : (Gen.iso19111.model.Datum α)) : Bool :=
  match (left, right) with | (Gen.iso19111.model.Datum.Geodetic left'1, Gen.iso19111.model.Datum.Geodetic right'2) => (Gen.iso19111.equiv.frame_equivalent (α := α)) left'1 right'2 | (Gen.iso19111.model.Datum.Vertical left'3, Gen.iso19111.model.Datum.Vertical right'4) => (Gen.iso19111.equiv.vertical_equivalent (α := α)) left'3 right'4 Gen.iso19111.equiv.Equivalence.Strict | (Gen.iso19111.model.Datum.Engineering left'5, Gen.iso19111.model.Datum.Engineering right'6) => (Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.EngineeringDatum.name (α := α) left'5) (Gen.iso19111.model.EngineeringDatum.name (α := α) right'6) | _ => false

end ProjModel

-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.buildop.s01
import ProjModel.Gen.iso19111.buildop.s02
import ProjModel.Gen.iso19111.buildop.transformations.s00
import ProjModel.Gen.iso19111.crs_ops.s01
import ProjModel.Gen.iso19111.crs_ops.s02
import ProjModel.Gen.iso19111.ctor.s01
import ProjModel.Gen.iso19111.ctor.s02
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s01
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.esri_parammap.s02
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.identify.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.normalize.s01
import ProjModel.Gen.iso19111.normalize.s02
import ProjModel.Gen.iso19111.parammap.s01
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.projfam.s01
import ProjModel.Gen.iso19111.projstring.s00
import ProjModel.Gen.iso19111.projstring.s01
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.property.s00
import ProjModel.Gen.iso19111.property.s01
import ProjModel.Gen.iso19111.property.s02
import ProjModel.Gen.iso19111.transform_export.s02
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.tmerc.s00

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.model.Crs.is_horizontal.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.iso19111.model.Crs α)), Bool) (self : (Gen.iso19111.model.Crs α)) : Bool :=
  match self with | Gen.iso19111.model.Crs.Vertical _ | Gen.iso19111.model.Crs.Temporal _ | Gen.iso19111.model.Crs.Parametric _ => false | Gen.iso19111.model.Crs.Derived crs => !(match Gen.iso19111.niche.DerivedCRS.kind (α := α) crs with | Gen.iso19111.niche.DerivedKind.Vertical | Gen.iso19111.niche.DerivedKind.Temporal | Gen.iso19111.niche.DerivedKind.Parametric => true | _ => false) | Gen.iso19111.model.Crs.Compound crs => crs.components.any (rec') | Gen.iso19111.model.Crs.Bound crs => rec' crs.source | _ => true

@[nospecialize] def Gen.iso19111.model.Crs.is_horizontal.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.iso19111.model.Crs α)), Bool :=
  match n with
  | 0 => fun self => default
  | n + 1 => fun self => Gen.iso19111.model.Crs.is_horizontal.once (α := α) (Gen.iso19111.model.Crs.is_horizontal.deep (α := α) n) self

@[nospecialize] def Gen.iso19111.model.Crs.is_horizontal {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : Bool :=
  Gen.iso19111.model.Crs.is_horizontal.once (α := α) (Gen.iso19111.model.Crs.is_horizontal.deep (α := α) Rs.loopFuel) self

@[nospecialize] def Gen.iso19111.model.Crs.name {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : String :=
  match self with | Gen.iso19111.model.Crs.Geographic crs => Gen.iso19111.model.GeographicCRS.name (α := α) crs | Gen.iso19111.model.Crs.Geodetic crs => Gen.iso19111.model.GeodeticCRS.name (α := α) crs | Gen.iso19111.model.Crs.Projected crs => Gen.iso19111.model.ProjectedCRS.name (α := α) crs | Gen.iso19111.model.Crs.Vertical crs => Gen.iso19111.model.VerticalCRS.name (α := α) crs | Gen.iso19111.model.Crs.Compound crs => Gen.iso19111.model.CompoundCRS.name (α := α) crs | Gen.iso19111.model.Crs.Bound crs => Gen.iso19111.model.BoundCRS.name (α := α) crs | Gen.iso19111.model.Crs.Engineering crs => Gen.iso19111.model.EngineeringCRS.name (α := α) crs | Gen.iso19111.model.Crs.DerivedProjected crs => Gen.iso19111.model.DerivedProjectedCRS.name (α := α) crs | Gen.iso19111.model.Crs.Temporal crs => Gen.iso19111.niche.TemporalCRS.name (α := α) crs | Gen.iso19111.model.Crs.Parametric crs => Gen.iso19111.niche.ParametricCRS.name (α := α) crs | Gen.iso19111.model.Crs.Derived crs => Gen.iso19111.niche.DerivedCRS.name (α := α) crs

@[nospecialize] def Gen.iso19111.model.CompoundCRS.create {α : Type} [Num α] (name : String) (components : (Array (Gen.iso19111.model.Crs α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CompoundCRS α)) := do
  if (Int.ofNat components.size) < (2 : Int) then
    throw (Gen.iso19111.model.FactoryError.Invalid "compound CRS should have at least 2 components")
  let horizontal := Int.ofNat (components.filter (fun (crs : (Gen.iso19111.model.Crs α)) => Gen.iso19111.model.Crs.is_horizontal (α := α) crs)).size
  if horizontal > (1 : Int) then
    throw (Gen.iso19111.model.FactoryError.Invalid "a compound CRS cannot contain two horizontal CRS")
  let geographic_3d := components.any (fun (crs : (Gen.iso19111.model.Crs α)) => match crs with | Gen.iso19111.model.Crs.Geographic g => (if ((Int.ofNat g.coordinate_system.axes.size) = (3 : Int)) then true else (match crs with | _ => false)) | _ => (match crs with | _ => false))
  let vertical := components.any (fun (crs : (Gen.iso19111.model.Crs α)) => match crs with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false)
  if (geographic_3d = true) ∧ (vertical = true) then
    throw (Gen.iso19111.model.FactoryError.Invalid "a 3D geographic CRS cannot be combined with a vertical CRS")
  let name'1 := name
  let name'2 := if name'1.isEmpty = true then (Rs.join (components.map (Gen.iso19111.model.Crs.name (α := α))) " + ") else name'1
  return ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name'2, components := components } : (Gen.iso19111.model.CompoundCRS α))

@[nospecialize] def Gen.iso19111.model.Conversion.measure_of_code {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (code : Int) : (Option (Gen.iso19111.model.Measure α)) := Id.run do
  let by_code := self.parameters.findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => if (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) parameter.code).toOption = (some code) then ((Gen.iso19111.buildop.measure_ref (α := α)) parameter.value) else none)
  if by_code.isSome = true then
    return by_code
  return self.parameters.findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => if ((Gen.iso19111.buildop.epsg_code_of_parameter_name (α := α)) parameter.name) = (some code) then ((Gen.iso19111.buildop.measure_ref (α := α)) parameter.value) else none)

@[nospecialize] def Gen.iso19111.model.Conversion.numeric_degrees {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (code : Int) : α :=
  (Option.map (fun (measure : (Gen.iso19111.model.Measure α)) => Gen.iso19111.model.Measure.convert_to (α := α) measure (Gen.iso19111.model.UnitOfMeasure.degree (α := α))) (Gen.iso19111.model.Conversion.measure_of_code (α := α) self code)).getD (0.0 : α)

@[nospecialize] def Gen.iso19111.model.Conversion.numeric_si {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (code : Int) : α :=
  (Option.map (Gen.iso19111.model.Measure.si_value (α := α)) (Gen.iso19111.model.Conversion.measure_of_code (α := α) self code)).getD (0.0 : α)

@[nospecialize] def Gen.iso19111.model.EngineeringCRS.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringCRS α)) (other : (Gen.iso19111.model.EngineeringCRS α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return (((Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.EngineeringCRS.name (α := α) self) (Gen.iso19111.model.EngineeringCRS.name (α := α) other)) && (Gen.iso19111.model.EngineeringDatum.is_equivalent_to (α := α) (Gen.iso19111.model.EngineeringCRS.datum' (α := α) self) (Gen.iso19111.model.EngineeringCRS.datum' (α := α) other))) && ((Gen.iso19111.equiv.coordinate_system_equivalent (α := α)) (Gen.iso19111.model.EngineeringCRS.coordinate_system' (α := α) self) (Gen.iso19111.model.EngineeringCRS.coordinate_system' (α := α) other))
  return ((Gen.iso19111.equiv.engineering_datum_equivalent (α := α)) (Gen.iso19111.model.EngineeringCRS.datum' (α := α) self) (Gen.iso19111.model.EngineeringCRS.datum' (α := α) other)) && (((Gen.iso19111.equiv.axes_direction_and_unit (α := α)) (Gen.iso19111.model.EngineeringCRS.coordinate_system' (α := α) self) (Gen.iso19111.model.EngineeringCRS.coordinate_system' (α := α) other)) || ((Gen.iso19111.equiv.cartesian_xy_versus_en (α := α)) (Gen.iso19111.model.EngineeringCRS.coordinate_system' (α := α) self) (Gen.iso19111.model.EngineeringCRS.coordinate_system' (α := α) other)))

@[nospecialize] def Gen.iso19111.model.EngineeringCRS.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringCRS α)) (other : (Gen.iso19111.model.EngineeringCRS α)) : Bool :=
  Gen.iso19111.model.EngineeringCRS.is_equivalent_to_with (α := α) self other Gen.iso19111.equiv.Equivalence.Strict

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) (other : (Gen.iso19111.model.GeodeticCRS α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  (Gen.iso19111.equiv.geodetic_equivalent (α := α)) self other criterion

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) (other : (Gen.iso19111.model.GeodeticCRS α)) : Bool :=
  Gen.iso19111.model.GeodeticCRS.is_equivalent_to_with (α := α) self other Gen.iso19111.equiv.Equivalence.Strict

@[nospecialize] def Gen.iso19111.model.GeographicCRS.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) (other : (Gen.iso19111.model.GeographicCRS α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  (Gen.iso19111.equiv.geographic_equivalent (α := α)) self other criterion

@[nospecialize] def Gen.iso19111.model.GeographicCRS.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) (other : (Gen.iso19111.model.GeographicCRS α)) : Bool :=
  Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) self other Gen.iso19111.equiv.Equivalence.Strict

@[nospecialize] def Gen.iso19111.model.Conversion.from_mapped {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (mapped : Gen.iso19111.parammap.MethodMap) (values : (Array (Gen.iso19111.model.ParameterValue α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  let t'1 ← (Gen.iso19111.buildop.mapped_method (α := α)) mapped values
  let (method, parameters) := t'1
  return ({ source_epoch := none, target_epoch := none, identified := (Gen.iso19111.buildop.identified_from (α := α)) props mapped.wkt2_name, method := method, parameters := parameters, source := none, target := none, version := none, inverted := false, interpolation := none } : (Gen.iso19111.model.Conversion α))

@[nospecialize] def Gen.iso19111.model.Conversion.from_code {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (code : Int) (values : (Array (Gen.iso19111.model.ParameterValue α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  let t'1 ← Rs.okOr ((Gen.iso19111.parammap.method_by_code (α := α)) code) (Gen.iso19111.model.FactoryError.Invalid ("unknown operation method EPSG:" ++ (toString code)))
  let mapped := t'1
  (Gen.iso19111.model.Conversion.from_mapped (α := α)) props mapped values

@[nospecialize] def Gen.iso19111.model.VerticalCRS.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) (other : (Gen.iso19111.model.VerticalCRS α)) : Bool :=
  (((Gen.iso19111.equiv.same_name (α := α)) (Gen.iso19111.model.VerticalCRS.name (α := α) self) (Gen.iso19111.model.VerticalCRS.name (α := α) other)) && ((Gen.iso19111.equiv.vertical_anchor (α := α)) self other)) && ((Gen.iso19111.equiv.cs_axes_match (α := α)) #[Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) self)] #[Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) other)])

@[nospecialize] def Gen.iso19111.model.CoordinateSystem.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateSystem α)) (other : (Gen.iso19111.model.CoordinateSystem α)) : Bool :=
  (Gen.iso19111.equiv.coordinate_system_equivalent (α := α)) self other

@[nospecialize] def Gen.iso19111.model.Conversion.create_axis_order_reversal {α : Type} [Num α] (kind : Gen.iso19111.buildop.AxisOrderReversal) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (let (code, name, id') := match kind with | Gen.iso19111.buildop.AxisOrderReversal.TwoD => ((9843 : Int), "axis order change (2D)", "15498") | Gen.iso19111.buildop.AxisOrderReversal.Geographic3d => ((9844 : Int), "axis order change (geographic3D horizontal)", "15499"); (Gen.iso19111.model.Conversion.from_code (α := α)) (Gen.iso19111.buildop.OpProps.identifier (α := α) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name) "EPSG" id') code #[])

@[nospecialize] def Gen.iso19111.model.Conversion.create_change_vertical_unit {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (factor : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (1069 : Int) #[(Gen.iso19111.model.ParameterValue.scale (α := α)) factor]

@[nospecialize] def Gen.iso19111.model.Conversion.create_change_vertical_unit_no_conv_factor {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (1104 : Int) #[]

@[nospecialize] def Gen.iso19111.model.Conversion.create_geographic_geocentric {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (9602 : Int) #[]

@[nospecialize] def Gen.iso19111.model.Conversion.create_height_depth_reversal {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (1068 : Int) #[]

@[nospecialize] def Gen.iso19111.model.VerticalCRS.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) (other : (Gen.iso19111.model.VerticalCRS α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return Gen.iso19111.model.VerticalCRS.is_equivalent_to (α := α) self other
  return (((Gen.iso19111.equiv.equivalent_name (α := α)) (Gen.iso19111.model.VerticalCRS.name (α := α) self) (Gen.iso19111.model.VerticalCRS.name (α := α) other)) && ((Gen.iso19111.equiv.vertical_anchor (α := α)) self other)) && ((Gen.iso19111.equiv.axes_direction_and_unit (α := α)) (Gen.iso19111.model.CoordinateSystem.Vertical (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) self)) (Gen.iso19111.model.CoordinateSystem.Vertical (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) other)))

@[nospecialize] def Gen.iso19111.model.BoundCRS.create {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (transformation : (Gen.iso19111.model.CoordinateOperation α)) : (Gen.iso19111.model.BoundCRS α) :=
  (let name := Gen.iso19111.model.Crs.name (α := α) source; ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, source := source, target := target, transformation := transformation } : (Gen.iso19111.model.BoundCRS α)))

@[nospecialize] def Gen.iso19111.model.Crs.geodetic_frame.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) (self : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) :=
  match self with | Gen.iso19111.model.Crs.Geographic crs => Gen.iso19111.model.GeographicCRS.datum' (α := α) crs | Gen.iso19111.model.Crs.Geodetic crs => Gen.iso19111.model.GeodeticCRS.datum (α := α) crs | Gen.iso19111.model.Crs.Projected crs => Gen.iso19111.model.GeodeticCRS.datum (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) crs) | Gen.iso19111.model.Crs.DerivedProjected crs => Gen.iso19111.model.GeodeticCRS.datum (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) (Gen.iso19111.model.DerivedProjectedCRS.base_crs (α := α) crs)) | Gen.iso19111.model.Crs.Derived crs => rec' (Gen.iso19111.niche.DerivedCRS.base_crs (α := α) crs) | Gen.iso19111.model.Crs.Compound crs => (Gen.iso19111.model.CompoundCRS.components' (α := α) crs).findSome? (rec') | Gen.iso19111.model.Crs.Bound crs => rec' (Gen.iso19111.model.BoundCRS.source_crs (α := α) crs) | Gen.iso19111.model.Crs.Vertical _ | Gen.iso19111.model.Crs.Engineering _ | Gen.iso19111.model.Crs.Temporal _ | Gen.iso19111.model.Crs.Parametric _ => none

@[nospecialize] def Gen.iso19111.model.Crs.geodetic_frame.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) :=
  match n with
  | 0 => fun self => default
  | n + 1 => fun self => Gen.iso19111.model.Crs.geodetic_frame.once (α := α) (Gen.iso19111.model.Crs.geodetic_frame.deep (α := α) n) self

@[nospecialize] def Gen.iso19111.model.Crs.geodetic_frame {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) :=
  Gen.iso19111.model.Crs.geodetic_frame.once (α := α) (Gen.iso19111.model.Crs.geodetic_frame.deep (α := α) Rs.loopFuel) self

@[nospecialize] def Gen.iso19111.model.Crs.vertical_frame.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.VerticalReferenceFrame α))) (self : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.VerticalReferenceFrame α)) :=
  match self with | Gen.iso19111.model.Crs.Vertical crs => Gen.iso19111.model.VerticalCRS.datum' (α := α) crs | Gen.iso19111.model.Crs.Compound crs => (Gen.iso19111.model.CompoundCRS.components' (α := α) crs).findSome? (rec') | Gen.iso19111.model.Crs.Bound crs => rec' (Gen.iso19111.model.BoundCRS.source_crs (α := α) crs) | Gen.iso19111.model.Crs.Derived crs => rec' (Gen.iso19111.niche.DerivedCRS.base_crs (α := α) crs) | _ => none

@[nospecialize] def Gen.iso19111.model.Crs.vertical_frame.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.VerticalReferenceFrame α)) :=
  match n with
  | 0 => fun self => default
  | n + 1 => fun self => Gen.iso19111.model.Crs.vertical_frame.once (α := α) (Gen.iso19111.model.Crs.vertical_frame.deep (α := α) n) self

@[nospecialize] def Gen.iso19111.model.Crs.vertical_frame {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.VerticalReferenceFrame α)) :=
  Gen.iso19111.model.Crs.vertical_frame.once (α := α) (Gen.iso19111.model.Crs.vertical_frame.deep (α := α) Rs.loopFuel) self

@[nospecialize] def Gen.iso19111.model.Crs.is_dynamic {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : Bool :=
  ((Option.map (fun (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) => (Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch (α := α) datum).isSome) (Gen.iso19111.model.Crs.geodetic_frame (α := α) self)).getD false) || ((Option.map (fun (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) => (Gen.iso19111.model.VerticalReferenceFrame.frame_reference_epoch (α := α) datum).isSome) (Gen.iso19111.model.Crs.vertical_frame (α := α) self)).getD false)

@[nospecialize] def Gen.iso19111.model.Transformation.create_gravity_related_height_to_geographic_3d {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (filename : String) (accuracy : (Option α)) : (Gen.iso19111.model.Transformation α) :=
  (let name := props.name.getD ((Gen.iso19111.buildop.transformations.transformation_name (α := α)) (Gen.iso19111.model.Crs.name (α := α) source) (Gen.iso19111.model.Crs.name (α := α) target)); ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, method := (Gen.iso19111.model.OperationMethod.create (α := α)) "GravityRelatedHeight to Geographic3D" #[], parameters := #[({ name := "Geoid (height correction) model file", code_space := "EPSG", code := "8666", value := (Gen.iso19111.model.ParameterValue.filename (α := α)) filename } : (Gen.iso19111.model.Parameter α))], source := some source, target := some target, interpolation := none, accuracy := accuracy, accuracy_text := none, version := none, point_motion := false, forward := none, ballpark := false, source_epoch := none, target_epoch := none, inverted := false } : (Gen.iso19111.model.Transformation α)))

@[nospecialize] def Gen.iso19111.model.part_kind {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.model.PartKind × Int) :=
  (let crs'1 := match crs with | Gen.iso19111.model.Crs.Bound bound => Gen.iso19111.model.BoundCRS.source_crs (α := α) bound | other => other; match crs'1 with | Gen.iso19111.model.Crs.Geographic geographic => (Gen.iso19111.model.PartKind.Horizontal, Int.ofNat geographic.coordinate_system.axes.size) | Gen.iso19111.model.Crs.Projected projected => (Gen.iso19111.model.PartKind.Horizontal, Int.ofNat projected.coordinate_system.axes.size) | Gen.iso19111.model.Crs.DerivedProjected derived => (Gen.iso19111.model.PartKind.Horizontal, Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) derived.coordinate_system).size) | Gen.iso19111.model.Crs.Engineering engineering => (Gen.iso19111.model.PartKind.Engineering, Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) engineering.coordinate_system).size) | Gen.iso19111.model.Crs.Derived derived => (let axes := Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) derived.coordinate_system).size; let kind := match Gen.iso19111.niche.DerivedCRS.base_crs (α := α) derived with | Gen.iso19111.model.Crs.Geographic _ => Gen.iso19111.model.PartKind.Horizontal | Gen.iso19111.model.Crs.Engineering _ => Gen.iso19111.model.PartKind.Engineering | Gen.iso19111.model.Crs.Vertical _ => Gen.iso19111.model.PartKind.Vertical | Gen.iso19111.model.Crs.Temporal _ => Gen.iso19111.model.PartKind.Temporal | Gen.iso19111.model.Crs.Parametric _ => Gen.iso19111.model.PartKind.Parametric | _ => Gen.iso19111.model.PartKind.Geodetic; (kind, axes)) | Gen.iso19111.model.Crs.Vertical _ => (Gen.iso19111.model.PartKind.Vertical, (1 : Int)) | Gen.iso19111.model.Crs.Temporal _ => (Gen.iso19111.model.PartKind.Temporal, (1 : Int)) | Gen.iso19111.model.Crs.Parametric _ => (Gen.iso19111.model.PartKind.Parametric, (1 : Int)) | Gen.iso19111.model.Crs.Geodetic _ | Gen.iso19111.model.Crs.Bound _ => (Gen.iso19111.model.PartKind.Geodetic, (3 : Int)) | Gen.iso19111.model.Crs.Compound _ => (Gen.iso19111.model.PartKind.Compound, (3 : Int)))

@[nospecialize] def Gen.iso19111.model.may_be_joined {α : Type} [Num α] (first : (Gen.iso19111.model.Crs α)) (second : (Gen.iso19111.model.Crs α)) : Bool :=
  (let (first'1, axes) := (Gen.iso19111.model.part_kind (α := α)) first; let (second'2, second_axes) := (Gen.iso19111.model.part_kind (α := α)) second; let is_height := (decide (second'2 = Gen.iso19111.model.PartKind.Vertical)) || ((decide (second'2 = Gen.iso19111.model.PartKind.Engineering)) && (decide (second_axes = (1 : Int)))); let is_spatial := match first'1 with | Gen.iso19111.model.PartKind.Horizontal | Gen.iso19111.model.PartKind.Geodetic | Gen.iso19111.model.PartKind.Engineering | Gen.iso19111.model.PartKind.Vertical => true | _ => false; ((((decide (first'1 = Gen.iso19111.model.PartKind.Horizontal)) && (decide (axes = (2 : Int)))) && is_height) || (((decide (first'1 = Gen.iso19111.model.PartKind.Engineering)) && (decide (axes ≤ (2 : Int)))) && (decide (second'2 = Gen.iso19111.model.PartKind.Vertical)))) || (is_spatial && (match second'2 with | Gen.iso19111.model.PartKind.Temporal | Gen.iso19111.model.PartKind.Parametric => true | _ => false)))

@[nospecialize] def Gen.iso19111.model.GeographicCRS.is_2d_part_of_3d {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) (other : (Gen.iso19111.model.GeographicCRS α)) : Bool := Id.run do
  let left := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) self)
  let right := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) other)
  if ((Int.ofNat left.size) ≠ (2 : Int)) ∨ ((Int.ofNat right.size) ≠ (3 : Int)) then
    return false
  return (((Gen.iso19111.equiv.axis_direction_unit (α := α)) (Rs.idx left (0 : Int)) (Rs.idx right (0 : Int))) && ((Gen.iso19111.equiv.axis_direction_unit (α := α)) (Rs.idx left (1 : Int)) (Rs.idx right (1 : Int)))) && (match ((Gen.iso19111.equiv.datum_frame (α := α)) self, (Gen.iso19111.equiv.datum_frame (α := α)) other) with | (some left'1, some right'2) => (Gen.iso19111.equiv.frame_equivalent (α := α)) left'1 right'2 | _ => false)

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.promote_with_base {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) (base : (Gen.iso19111.model.GeodeticCRS α)) : (Gen.iso19111.model.ProjectedCRS α) := Id.run do
  if (Int.ofNat self.coordinate_system.axes.size) ≠ (2 : Int) then
    return self
  let unit := Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx self.coordinate_system.axes (0 : Int))
  let mut coordinate_system := self.coordinate_system
  coordinate_system := ({ coordinate_system with axes := coordinate_system.axes.push ((Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" "up" unit) } : (Gen.iso19111.model.CartesianCS α))
  return ({ identified := (Gen.iso19111.identify.promoted_properties (α := α)) self.identified, base := base, conversion := self.conversion, coordinate_system := coordinate_system, implicit_cs := self.implicit_cs } : (Gen.iso19111.model.ProjectedCRS α))

@[nospecialize] def Gen.iso19111.model.EngineeringCRS.promote_to_3d_with_axis {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringCRS α)) (axis : (Gen.iso19111.model.Axis α)) : (Gen.iso19111.model.EngineeringCRS α) := Id.run do
  let t'1 := Rs.slice (Gen.iso19111.model.CoordinateSystem.axes (α := α) self.coordinate_system) (0 : Int) (Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) self.coordinate_system).size)
  if ¬ ((t'1.size = 2)) then
    return self
  let first := Rs.idx t'1 0
  let second := Rs.idx t'1 1
  return ({ identified := (Gen.iso19111.identify.promoted_properties (α := α)) self.identified, datum := self.datum, coordinate_system := Gen.iso19111.model.CoordinateSystem.Cartesian ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[first, second, axis] } : (Gen.iso19111.model.CartesianCS α)) } : (Gen.iso19111.model.EngineeringCRS α))

@[nospecialize] def Gen.iso19111.model.EngineeringCRS.promote_to_3d {α : Type} [Num α] (self : (Gen.iso19111.model.EngineeringCRS α)) : (Gen.iso19111.model.EngineeringCRS α) := Id.run do
  let t'1 := Rs.slice (Gen.iso19111.model.CoordinateSystem.axes (α := α) self.coordinate_system) (0 : Int) (Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) self.coordinate_system).size)
  if ¬ ((t'1.size = 2)) then
    return self
  let first := Rs.idx t'1 0
  return Gen.iso19111.model.EngineeringCRS.promote_to_3d_with_axis (α := α) self ((Gen.iso19111.model.Axis.new (α := α)) "Up" "Z" "up" (Gen.iso19111.model.Axis.unit' (α := α) first))

@[nospecialize] def Gen.iso19111.model.Ellipsoid.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.Ellipsoid α)) (other : (Gen.iso19111.model.Ellipsoid α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  (Gen.iso19111.equiv.ellipsoid_equivalent_criterion (α := α)) self other criterion

@[nospecialize] def Gen.iso19111.model.Ellipsoid.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.Ellipsoid α)) (other : (Gen.iso19111.model.Ellipsoid α)) : Bool :=
  Gen.iso19111.model.Ellipsoid.is_equivalent_to_with (α := α) self other Gen.iso19111.equiv.Equivalence.Strict

@[nospecialize] def Gen.iso19111.model.PrimeMeridian.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.PrimeMeridian α)) (other : (Gen.iso19111.model.PrimeMeridian α)) : Bool :=
  (Gen.iso19111.equiv.meridian_equivalent (α := α)) self other

@[nospecialize] def Gen.iso19111.model.DatumEnsemble.create {α : Type} [Num α] (name : String) (members : (Array (Gen.iso19111.model.Datum α))) (accuracy : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DatumEnsemble α)) := do
  if (Int.ofNat members.size) < (2 : Int) then
    throw (Gen.iso19111.model.FactoryError.Invalid "a datum ensemble needs at least two members")
  let kind := Int.ofNat (Gen.iso19111.model.Datum.ctorIdx (Rs.idx members (0 : Int)))
  if (members.any (fun (member : (Gen.iso19111.model.Datum α)) => decide ((Int.ofNat (Gen.iso19111.model.Datum.ctorIdx member)) ≠ kind))) = true then
    throw (Gen.iso19111.model.FactoryError.Invalid "datum ensemble members must share one datum type")
  match Rs.idx members (0 : Int) with
  | Gen.iso19111.model.Datum.Geodetic first =>
    for member in Rs.slice members (1 : Int) (Int.ofNat members.size) do
      let Gen.iso19111.model.Datum.Geodetic frame := member
        | continue
      if ¬ ((Gen.iso19111.model.Ellipsoid.is_equivalent_to (α := α) first.ellipsoid frame.ellipsoid) = true) then
        throw (Gen.iso19111.model.FactoryError.Invalid "datum ensemble members must have the same ellipsoid")
      if ¬ ((Gen.iso19111.model.PrimeMeridian.is_equivalent_to (α := α) first.prime_meridian frame.prime_meridian) = true) then
        throw (Gen.iso19111.model.FactoryError.Invalid "datum ensemble members must have the same prime meridian")
  | _ =>
    pure ()
  return ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, members := members, accuracy := accuracy, accuracy_text := none } : (Gen.iso19111.model.DatumEnsemble α))

@[nospecialize] def Gen.iso19111.model.Conversion.adams_square_ii_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : String := Id.run do
  let value := fun (name : String) (unit : (Gen.iso19111.model.UnitOfMeasure α)) => (Option.map (fun (measure : (Gen.iso19111.model.Measure α)) => Gen.iso19111.model.Measure.convert_to (α := α) measure unit) ((self.parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => Rs.eqIgnoreCase parameter.name name)).bind (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Gen.iso19111.buildop.measure_ref (α := α)) parameter.value))).getD (0.0 : α)
  let metre := Gen.iso19111.model.UnitOfMeasure.metre (α := α)
  let degree := Gen.iso19111.model.UnitOfMeasure.degree (α := α)
  let has_scale := self.parameters.any (fun (parameter : (Gen.iso19111.model.Parameter α)) => Rs.eqIgnoreCase parameter.name "Scale_Factor")
  let scale := if has_scale = true then (value "Scale_Factor" ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "unity" (1.0 : α) Gen.iso19111.model.UnitKind.Scale)) else (1.0 : α)
  let mut parts := #["+proj=spilhaus"]
  let t'2 := Gen.iso19111.buildop.push_number (α := α) parts "lat_0" (value "Latitude_Of_Center" degree)
  parts := t'2
  let t'4 := Gen.iso19111.buildop.push_number (α := α) parts "lon_0" (value "Longitude_Of_Center" degree)
  parts := t'4
  let t'6 := Gen.iso19111.buildop.push_number (α := α) parts "azi" (value "Azimuth" degree)
  parts := t'6
  let t'8 := Gen.iso19111.buildop.push_number (α := α) parts "k_0" ((Rs.sqrt2 : α) * scale)
  parts := t'8
  let t'10 := Gen.iso19111.buildop.push_number (α := α) parts "rot" (value "XY_Plane_Rotation" degree)
  parts := t'10
  let t'12 := Gen.iso19111.buildop.push_number (α := α) parts "x_0" (value "False_Easting" metre)
  parts := t'12
  let t'14 := Gen.iso19111.buildop.push_number (α := α) parts "y_0" (value "False_Northing" metre)
  parts := t'14
  return Rs.join parts " "

@[nospecialize] def Gen.iso19111.model.Conversion.affine_parametric_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Option String) := Id.run do
  let three_d := Rs.eqIgnoreCase (Gen.iso19111.model.OperationMethod.name' (α := α) self.method) "3D Affine parametric transformation"
  let two_d := (decide (self.method.code = "9624")) || (Rs.eqIgnoreCase (Gen.iso19111.model.OperationMethod.name' (α := α) self.method) "Affine parametric transformation")
  if (¬ (two_d = true)) ∧ (¬ (three_d = true)) then
    return none
  let raw := fun (code : Int) => (Option.map (Gen.iso19111.model.Measure.value' (α := α)) (Gen.iso19111.model.Conversion.measure_of_code (α := α) self code)).getD (0.0 : α)
  let named := fun (name : String) => (Option.map (Gen.iso19111.model.Measure.value' (α := α)) ((self.parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => Rs.eqIgnoreCase parameter.name name)).bind (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Gen.iso19111.buildop.measure_ref (α := α)) parameter.value))).getD (0.0 : α)
  let mut parts := #["+proj=affine"]
  let t'2 := Gen.iso19111.buildop.push_number (α := α) parts "xoff" (raw (8623 : Int))
  parts := t'2
  let t'4 := Gen.iso19111.buildop.push_number (α := α) parts "s11" (raw (8624 : Int))
  parts := t'4
  let t'6 := Gen.iso19111.buildop.push_number (α := α) parts "s12" (raw (8625 : Int))
  parts := t'6
  if three_d = true then
    let t'8 := Gen.iso19111.buildop.push_number (α := α) parts "s13" (named "A3")
    parts := t'8
  let t'10 := Gen.iso19111.buildop.push_number (α := α) parts "yoff" (raw (8639 : Int))
  parts := t'10
  let t'12 := Gen.iso19111.buildop.push_number (α := α) parts "s21" (raw (8640 : Int))
  parts := t'12
  let t'14 := Gen.iso19111.buildop.push_number (α := α) parts "s22" (raw (8641 : Int))
  parts := t'14
  if three_d = true then
    let t'16 := Gen.iso19111.buildop.push_number (α := α) parts "s23" (named "B3")
    parts := t'16
    let t'18 := Gen.iso19111.buildop.push_number (α := α) parts "zoff" (named "C0")
    parts := t'18
    let t'20 := Gen.iso19111.buildop.push_number (α := α) parts "s31" (named "C1")
    parts := t'20
    let t'22 := Gen.iso19111.buildop.push_number (α := α) parts "s32" (named "C2")
    parts := t'22
    let t'24 := Gen.iso19111.buildop.push_number (α := α) parts "s33" (named "C3")
    parts := t'24
  return some (Rs.join parts " ")

@[nospecialize] def Gen.iso19111.model.Conversion.measure_of {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (param : Gen.iso19111.parammap.ParamMap) : (Option (Gen.iso19111.model.Measure α)) := Id.run do
  if param.epsg_code ≠ (0 : Int) then
    match Gen.iso19111.model.Conversion.measure_of_code (α := α) self param.epsg_code with
    | some measure =>
      return some measure
    | _ =>
      pure ()
  let by_name := self.parameters.findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => if ((Gen.iso19111.buildop.names_match (α := α)) parameter.name param.wkt2_name) = true then (match parameter.value with | Gen.iso19111.model.ParameterValue.Measure measure => some measure | _ => none) else none)
  return by_name.or (self.parameters.findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => if ((Gen.iso19111.buildop.are_equivalent_parameters (α := α)) param.wkt2_name parameter.name) = true then ((Gen.iso19111.buildop.measure_ref (α := α)) parameter.value) else none))

@[nospecialize] def Gen.iso19111.model.Conversion.belgian_lambert_on {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) : (Option String) := Id.run do
  let TURN : α := (29.2985 : α) / (3600.0 : α)
  if (self.inverted = true) ∨ ((Gen.iso19111.model.OperationMethod.epsg_number (α := α) self.method) ≠ (9803 : Int)) then
    return none
  let es := (Gen.iso19111.esri_parammap.squared_eccentricity (α := α)) ellipsoid
  let e := Num.sqrt es
  let terms := fun (code : Int) => (let phi := Rs.toRadians (Gen.iso19111.model.Conversion.numeric_degrees (α := α) self code); let sine := Num.sin phi; let m := (Num.cos phi) / (Num.sqrt ((1.0 : α) - ((es * sine) * sine))); let half := Num.tan ((Rs.fracPi4 : α) - ((0.5 : α) * phi)); let t := half / (Num.powf (((1.0 : α) - (e * sine)) / ((1.0 : α) + (e * sine))) ((0.5 : α) * e)); (m, t))
  let (m1, t1) := terms (8823 : Int)
  let (m2, t2) := terms (8824 : Int)
  let cone := if (Num.abs (t1 - t2)) > (1.0e-12 : α) then ((Num.ln (m1 / m2)) / (Num.ln (t1 / t2))) else (Num.sin (Rs.toRadians (Gen.iso19111.model.Conversion.numeric_degrees (α := α) self (8823 : Int))))
  let mut parts := #["+proj=lcc"]
  let t'2 := Gen.iso19111.buildop.push_number (α := α) parts "lat_0" (Gen.iso19111.model.Conversion.numeric_degrees (α := α) self (8821 : Int))
  parts := t'2
  let t'4 := Gen.iso19111.buildop.push_number (α := α) parts "lon_0" ((Gen.iso19111.model.Conversion.numeric_degrees (α := α) self (8822 : Int)) + (TURN / cone))
  parts := t'4
  let t'6 := Gen.iso19111.buildop.push_number (α := α) parts "lat_1" (Gen.iso19111.model.Conversion.numeric_degrees (α := α) self (8823 : Int))
  parts := t'6
  let t'8 := Gen.iso19111.buildop.push_number (α := α) parts "lat_2" (Gen.iso19111.model.Conversion.numeric_degrees (α := α) self (8824 : Int))
  parts := t'8
  let t'10 := Gen.iso19111.buildop.push_number (α := α) parts "x_0" (Gen.iso19111.model.Conversion.numeric_si (α := α) self (8826 : Int))
  parts := t'10
  let t'12 := Gen.iso19111.buildop.push_number (α := α) parts "y_0" (Gen.iso19111.model.Conversion.numeric_si (α := α) self (8827 : Int))
  parts := t'12
  return some (Rs.join parts " ")

@[nospecialize] def Gen.iso19111.model.Conversion.polar_stereographic_c_on {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) : (Option String) := Id.run do
  if (self.inverted = true) ∨ ((Gen.iso19111.model.OperationMethod.epsg_number (α := α) self.method) ≠ (9830 : Int)) then
    return none
  let es := (Gen.iso19111.esri_parammap.squared_eccentricity (α := α)) ellipsoid
  let latitude := Gen.iso19111.model.Conversion.numeric_degrees (α := α) self (8832 : Int)
  let (sine, cosine) := (Num.sin (Rs.toRadians latitude), Num.cos (Rs.toRadians latitude))
  let radius := ((Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) ellipsoid)) * cosine) / (Num.sqrt ((1.0 : α) - ((es * sine) * sine)))
  let (pole, northing) := if latitude ≥ (0.0 : α) then ((90.0 : α), (Gen.iso19111.model.Conversion.numeric_si (α := α) self (8827 : Int)) + radius) else ((-90.0 : α), (Gen.iso19111.model.Conversion.numeric_si (α := α) self (8827 : Int)) - radius)
  let mut parts := #["+proj=stere"]
  let t'2 := Gen.iso19111.buildop.push_number (α := α) parts "lat_0" pole
  parts := t'2
  let t'4 := Gen.iso19111.buildop.push_number (α := α) parts "lat_ts" latitude
  parts := t'4
  let t'6 := Gen.iso19111.buildop.push_number (α := α) parts "lon_0" (Gen.iso19111.model.Conversion.numeric_degrees (α := α) self (8833 : Int))
  parts := t'6
  let t'8 := Gen.iso19111.buildop.push_number (α := α) parts "x_0" (Gen.iso19111.model.Conversion.numeric_si (α := α) self (8826 : Int))
  parts := t'8
  let t'10 := Gen.iso19111.buildop.push_number (α := α) parts "y_0" northing
  parts := t'10
  return some (Rs.join parts " ")

@[nospecialize] def Gen.iso19111.model.Conversion.on_ellipsoid {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) : (Option String) :=
  (Gen.iso19111.model.Conversion.belgian_lambert_on (α := α) self ellipsoid).or (Gen.iso19111.model.Conversion.polar_stereographic_c_on (α := α) self ellipsoid)

@[nospecialize] def Gen.iso19111.model.Conversion.pole_rotation_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Option String) := Id.run do
  let grib := Rs.eqIgnoreCase (Gen.iso19111.model.OperationMethod.name' (α := α) self.method) "Pole rotation (GRIB convention)"
  let netcdf := Rs.eqIgnoreCase (Gen.iso19111.model.OperationMethod.name' (α := α) self.method) "Pole rotation (netCDF CF convention)"
  if (¬ (grib = true)) ∧ (¬ (netcdf = true)) then
    return none
  let degrees := fun (name : String) => (Option.map (fun (measure : (Gen.iso19111.model.Measure α)) => Gen.iso19111.model.Measure.convert_to (α := α) measure (Gen.iso19111.model.UnitOfMeasure.degree (α := α))) ((self.parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => Rs.eqIgnoreCase parameter.name name)).bind (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Gen.iso19111.buildop.measure_ref (α := α)) parameter.value))).getD (0.0 : α)
  let (lon_p, lat_p, lon_0) := if grib = true then (-(degrees "Axis rotation (GRIB convention)"), -(degrees "Latitude of the southern pole (GRIB convention)"), degrees "Longitude of the southern pole (GRIB convention)") else (let grid_longitude := degrees "Grid north pole longitude (netCDF CF convention)"; (degrees "North pole grid longitude (netCDF CF convention)", degrees "Grid north pole latitude (netCDF CF convention)", (180.0 : α) + grid_longitude))
  let mut parts := #["+proj=ob_tran", "+o_proj=longlat"]
  let t'2 := Gen.iso19111.buildop.push_number (α := α) parts "o_lon_p" lon_p
  parts := t'2
  let t'4 := Gen.iso19111.buildop.push_number (α := α) parts "o_lat_p" lat_p
  parts := t'4
  let t'6 := Gen.iso19111.buildop.push_number (α := α) parts "lon_0" lon_0
  parts := t'6
  return some (Rs.join parts " ")

@[nospecialize] def Gen.iso19111.model.Conversion.proj_based_string {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Option String) := do
  let t'1 ← Rs.stripPrefix (Gen.iso19111.model.OperationMethod.name' (α := α) self.method) (Rs.pStr "PROJ ")
  let rest := t'1
  let mut words := (Rs.split rest (Rs.pChar ' ')).filter (fun (word : String) => !word.isEmpty)
  let t'2 := Rs.getO words 0
  words := Rs.slice words 1 (Int.ofNat words.size)
  let t'3 ← t'2
  let proj := t'3
  let mut parts := #["+proj=" ++ proj]
  parts := parts ++ (words.map (fun (word : String) => "+" ++ word))
  for parameter in self.parameters do
    let t'4 ← (Gen.iso19111.buildop.measure_ref (α := α)) parameter.value
    let measure := t'4
    let t'6 := Gen.iso19111.buildop.push_number (α := α) parts parameter.name (Gen.iso19111.model.Measure.value' (α := α) measure)
    parts := t'6
  some (Rs.join parts " ")

@[nospecialize] def Gen.iso19111.model.Conversion.proj_ob_tran_string {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Option String) := do
  let t'1 ← Rs.stripPrefix (Gen.iso19111.model.OperationMethod.name' (α := α) self.method) (Rs.pStr "PROJ ob_tran o_proj=")
  let rest := t'1
  let mut words := (Rs.split rest (Rs.pChar ' ')).filter (fun (word : String) => !word.isEmpty)
  let t'2 := Rs.getO words 0
  words := Rs.slice words 1 (Int.ofNat words.size)
  let t'3 ← t'2
  let rotated := t'3
  let mut parts := #["+proj=ob_tran +o_proj=" ++ rotated]
  parts := parts ++ (words.map (fun (word : String) => "+" ++ word))
  for parameter in self.parameters do
    let t'4 ← (Gen.iso19111.buildop.measure_ref (α := α)) parameter.value
    let measure := t'4
    let degrees := Gen.iso19111.model.Measure.convert_to (α := α) measure (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
    let t'6 := Gen.iso19111.buildop.push_number (α := α) parts parameter.name degrees
    parts := t'6
  some (Rs.join parts " ")

@[nospecialize] def Gen.iso19111.model.Conversion.proj_value {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (param : Gen.iso19111.parammap.ParamMap) : α := Id.run do
  let some measure := Gen.iso19111.model.Conversion.measure_of (α := α) self param
    | if param.epsg_code = (8805 : Int) then
        return (1.0 : α)
      return (0.0 : α)
  if param.unit = Gen.iso19111.model.UnitKind.Angular then
    return Gen.iso19111.model.Measure.convert_to (α := α) measure (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  else
    return Gen.iso19111.model.Measure.si_value (α := α) measure

@[nospecialize] def Gen.iso19111.model.Conversion.utm_zone {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Option (Int × Gen.iso19111.buildop.UtmHemisphere)) := do
  let is_tmerc := (decide (self.method.code = "9807")) || (self.method.code.isEmpty && ((Gen.iso19111.buildop.names_match (α := α)) ((Rs.stripSuffix self.method.name (Rs.pStr " (3D)")).getD self.method.name) "Transverse Mercator"))
  if ¬ (is_tmerc = true) then
    return (← none)
  let t'1 ← Gen.iso19111.model.Conversion.measure_of_code (α := α) self (8801 : Int)
  let latitude := t'1
  if (Num.abs (Gen.iso19111.model.Measure.value' (α := α) latitude)) ≥ (1.0e-10 : α) then
    return (← none)
  let t'2 ← (Gen.iso19111.model.Conversion.measure_of_code (α := α) self (8802 : Int)).or (Gen.iso19111.model.Conversion.measure_of_code (α := α) self (8833 : Int))
  let longitude := t'2
  if ¬ (((Gen.iso19111.buildop.is_degree (α := α)) (Gen.iso19111.model.Measure.unit' (α := α) longitude)) = true) then
    return (← none)
  let zone := ((Gen.iso19111.model.Measure.value' (α := α) longitude) + (183.0 : α)) / (6.0 : α)
  if (¬ ((decide ((0.9 : α) ≤ zone) && decide (zone < (60.1 : α))) = true)) ∨ ((Num.abs (zone - (Num.round zone))) ≥ (1.0e-10 : α)) then
    return (← none)
  let t'3 ← Gen.iso19111.model.Conversion.measure_of_code (α := α) self (8805 : Int)
  let scale := t'3
  if ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Measure.unit' (α := α) scale)) ≠ Gen.iso19111.model.UnitKind.Scale) ∨ ((Num.abs ((Gen.iso19111.model.Measure.value' (α := α) scale) - (0.9996 : α))) ≥ (1.0e-10 : α)) then
    return (← none)
  let t'4 ← Gen.iso19111.model.Conversion.measure_of_code (α := α) self (8806 : Int)
  let easting := t'4
  if (¬ Num.eq (Gen.iso19111.model.Measure.value' (α := α) easting) (500000.0 : α)) ∨ (¬ (((Gen.iso19111.buildop.is_metre (α := α)) (Gen.iso19111.model.Measure.unit' (α := α) easting)) = true)) then
    return (← none)
  let t'5 ← Gen.iso19111.model.Conversion.measure_of_code (α := α) self (8807 : Int)
  let northing := t'5
  if ¬ (((Gen.iso19111.buildop.is_metre (α := α)) (Gen.iso19111.model.Measure.unit' (α := α) northing)) = true) then
    return (← none)
  let mut t'6 : Gen.iso19111.buildop.UtmHemisphere := default
  if (Num.abs ((Gen.iso19111.model.Measure.value' (α := α) northing) - (0.0 : α))) < (1.0e-10 : α) then
    t'6 := Gen.iso19111.buildop.UtmHemisphere.North
  else
    if (Num.abs ((Gen.iso19111.model.Measure.value' (α := α) northing) - (10000000.0 : α))) < (1.0e-10 : α) then
      t'6 := Gen.iso19111.buildop.UtmHemisphere.South
    else
      return (← none)
  let hemisphere := t'6
  let t'7 ← (Rs.rangeI (1 : Int) ((60 : Int) + 1)).find? (fun (candidate : Int) => decide ((Num.abs ((Num.ofInt candidate : α) - zone)) < (1.0e-10 : α)))
  let zone_number := t'7
  some (zone_number, hemisphere)

@[nospecialize] def Gen.iso19111.model.Conversion.vertical_unit_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Option String) := do
  let code := Gen.iso19111.model.OperationMethod.epsg_number (α := α) self.method
  let mut formatter := (Gen.iso19111.pipeline.PipelineFormatter.with_grid_names (α := α)) #[]
  match code with
  | 1068 =>
    let t'3 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "axisswap"
    formatter := t'3
    let t'5 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "order" "1,2,-3"
    formatter := t'5
  | 1069 =>
    let t'7 ← (self.parameters.find? (fun (parameter : (Gen.iso19111.model.Parameter α)) => decide ((Gen.iso19111.model.Parameter.code' (α := α) parameter) = "1051"))).bind (fun (parameter : (Gen.iso19111.model.Parameter α)) => match Gen.iso19111.model.Parameter.value' (α := α) parameter with | Gen.iso19111.model.ParameterValue.Measure measure => some (Gen.iso19111.model.Measure.si_value (α := α) measure) | _ => none)
    let factor := t'7
    let t'9 := Gen.iso19111.transform_export.change_vertical_unit_by_factor (α := α) factor formatter
    formatter := t'9
  | _ =>
    return (← none)
  some (Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter Gen.iso19111.pipeline.ProjLines.Single)

@[nospecialize] def Gen.iso19111.model.Conversion.export_to_proj_inner.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.iso19111.model.Conversion α)) (approx_tmerc : Gen.iso19111.pipeline.TmercExport), (Except Gen.iso19111.model.FactoryError String)) (self : (Gen.iso19111.model.Conversion α)) (approx_tmerc : Gen.iso19111.pipeline.TmercExport) : (Except Gen.iso19111.model.FactoryError String) := do
  match Gen.iso19111.model.OperationMethod.proj_based_text (α := α) self.method with
  | some text =>
    let direction := if self.inverted = true then Gen.iso19111.buildop.ProjBasedDirection.Inverse else Gen.iso19111.buildop.ProjBasedDirection.Forward
    return (← (Gen.iso19111.buildop.export_proj_based_definition (α := α)) text direction)
  | _ =>
    pure ()
  if self.inverted = true then
    if ((Gen.iso19111.model.Conversion.source_crs (α := α) self).isSome = true) ∨ ((Gen.iso19111.model.Conversion.target_crs (α := α) self).isSome = true) then
      throw (Gen.iso19111.model.FactoryError.Format ("inverse conversion " ++ (Gen.iso19111.model.Conversion.name (α := α) self) ++ " has no PROJ string in this crate"))
    let mut forward := self
    forward := ({ forward with inverted := false } : (Gen.iso19111.model.Conversion α))
    let t'3 ← rec' forward approx_tmerc
    let forward_string := t'3
    let mut formatter := (Gen.iso19111.pipeline.PipelineFormatter.with_grid_names (α := α)) #[]
    let t'5 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'5
    let t'7 := Gen.iso19111.pipeline.PipelineFormatter.ingest_proj_string (α := α) formatter forward_string
    formatter := t'7
    let t'9 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'9
    return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter Gen.iso19111.pipeline.ProjLines.Single
  match Gen.iso19111.model.Conversion.vertical_unit_proj_string (α := α) self with
  | some text =>
    return text
  | _ =>
    pure ()
  if (Gen.iso19111.model.Conversion.is_popular_visualisation_mercator (α := α) self) = true then
    return if (Gen.iso19111.model.Conversion.source_crs (α := α) self).isSome = true then "+proj=webmerc +ellps=WGS84" else "+proj=webmerc"
  match Gen.iso19111.model.Conversion.proj_ob_tran_string (α := α) self with
  | some text =>
    return text
  | _ =>
    pure ()
  match Gen.iso19111.model.Conversion.proj_based_string (α := α) self with
  | some text =>
    return text
  | _ =>
    pure ()
  if (Rs.eqIgnoreCase self.method.name "Adams_Square_II") = true then
    return (Gen.iso19111.buildop.adams_square_ii_proj (α := α)) self
  if (Rs.eqIgnoreCase (Gen.iso19111.model.OperationMethod.name' (α := α) self.method) "Adams_Square_II") = true then
    return Gen.iso19111.model.Conversion.adams_square_ii_proj_string (α := α) self
  let t'16 ← Rs.okOr ((Gen.iso19111.buildop.lookup_method (α := α)) self.method) (Gen.iso19111.model.FactoryError.Format ("Unsupported conversion method: " ++ (Gen.iso19111.model.OperationMethod.name' (α := α) self.method)))
  let mapped := t'16
  let code := mapped.epsg_code
  if (code = (9843 : Int)) ∨ (code = (9844 : Int)) then
    return "+proj=axisswap +order=2,1"
  if (Rs.startsWith mapped.wkt2_name (Rs.pStr "Peirce Quincuncial")) = true then
    let t'17 ← (Gen.iso19111.projfam.check_peirce_q_export (α := α)) (Gen.iso19111.model.Conversion.numeric_si (α := α) self (8801 : Int)) (Gen.iso19111.model.Conversion.numeric_si (α := α) self (8805 : Int))
  if code = (9808 : Int) then
    let easting := Gen.iso19111.model.Conversion.numeric_si (α := α) self (8806 : Int)
    let northing := Gen.iso19111.model.Conversion.numeric_si (α := α) self (8807 : Int)
    if ¬ Num.eq easting (0.0 : α) then
      throw (Gen.iso19111.model.FactoryError.Format "Unsupported value for False easting")
    if ¬ Num.eq northing (0.0 : α) then
      throw (Gen.iso19111.model.FactoryError.Format "Unsupported value for False northing")
  if code = (9805 : Int) then
    match Gen.iso19111.model.Conversion.measure_of_code (α := α) self (8805 : Int) with
    | some scale =>
      if (Num.abs ((Gen.iso19111.model.Measure.si_value (α := α) scale) - (1.0 : α))) > (1.0e-10 : α) then
        throw (Gen.iso19111.model.FactoryError.Format "Unexpected presence of scale factor in Mercator (variant B)")
    | _ =>
      pure ()
  if (code = (9804 : Int)) ∨ (code = (9805 : Int)) then
    let latitude := Gen.iso19111.model.Conversion.numeric_degrees (α := α) self (8801 : Int)
    if ¬ Num.eq latitude (0.0 : α) then
      throw (Gen.iso19111.model.FactoryError.Format "Unsupported value for Latitude of natural origin")
  if (code = (1041 : Int)) ∨ (code = (1043 : Int)) then
    let colatitude := Gen.iso19111.model.Conversion.numeric_degrees (α := α) self (1036 : Int)
    let parallel := Gen.iso19111.model.Conversion.numeric_degrees (α := α) self (8818 : Int)
    if (Num.abs (colatitude - (30.2881397 : α))) > (1.0e-7 : α) then
      throw (Gen.iso19111.model.FactoryError.Format "Unsupported value for Co-latitude of cone axis")
    if (Num.abs (parallel - (78.5 : α))) > (1.0e-8 : α) then
      throw (Gen.iso19111.model.FactoryError.Format "Unsupported value for Latitude of pseudo standard parallel")
  if (decide ((code = (9812 : Int)) ∨ (code = (9815 : Int)))) = true then
    let azimuth := Gen.iso19111.model.Conversion.numeric_degrees (α := α) self (8813 : Int)
    let gamma := Gen.iso19111.model.Conversion.numeric_degrees (α := α) self (8814 : Int)
    if ((Num.abs (azimuth - (90.0 : α))) < (1.0e-4 : α)) ∧ ((Num.abs (gamma - (90.0 : α))) < (1.0e-4 : α)) then
      let mut parts := #["+proj=somerc"]
      let t'19 := Gen.iso19111.buildop.push_number (α := α) parts "lat_0" (Gen.iso19111.model.Conversion.numeric_degrees (α := α) self (8811 : Int))
      parts := t'19
      let t'21 := Gen.iso19111.buildop.push_number (α := α) parts "lon_0" (Gen.iso19111.model.Conversion.numeric_degrees (α := α) self (8812 : Int))
      parts := t'21
      let t'23 := Gen.iso19111.buildop.push_number (α := α) parts "k_0" (Gen.iso19111.model.Conversion.numeric_si (α := α) self (8815 : Int))
      parts := t'23
      let (x_code, y_code) := if code = (9812 : Int) then ((8806 : Int), (8807 : Int)) else ((8816 : Int), (8817 : Int))
      let t'25 := Gen.iso19111.buildop.push_number (α := α) parts "x_0" (Gen.iso19111.model.Conversion.numeric_si (α := α) self x_code)
      parts := t'25
      let t'27 := Gen.iso19111.buildop.push_number (α := α) parts "y_0" (Gen.iso19111.model.Conversion.numeric_si (α := α) self y_code)
      parts := t'27
      return Rs.join parts " "
  if (code = (9807 : Int)) ∨ ((code = (1111 : Int)) ∧ (self.method.code.isEmpty = true)) then
    match Gen.iso19111.model.Conversion.utm_zone (α := α) self with
    | some (zone, hemisphere) =>
      let mut parts := #["+proj=utm"]
      if approx_tmerc = Gen.iso19111.pipeline.TmercExport.Approximate then
        parts := parts.push "+approx"
      parts := parts.push ("+zone=" ++ (toString zone))
      if hemisphere = Gen.iso19111.buildop.UtmHemisphere.South then
        parts := parts.push "+south"
      return Rs.join parts " "
    | _ =>
      pure ()
  match Gen.iso19111.model.Conversion.affine_parametric_proj_string (α := α) self with
  | some text =>
    return text
  | _ =>
    pure ()
  match Gen.iso19111.model.Conversion.pole_rotation_proj_string (α := α) self with
  | some text =>
    return text
  | _ =>
    pure ()
  let some proj_name := mapped.proj_name
    | throw (Gen.iso19111.model.FactoryError.Format ("Unsupported conversion method: " ++ (Gen.iso19111.model.OperationMethod.name' (α := α) self.method)))
  if (decide ((code = (9803 : Int)) ∨ (code = (9830 : Int)))) = true then
    return (← Rs.okOr ((((Gen.iso19111.model.Conversion.source_crs (α := α) self).bind (Gen.iso19111.projstring.geographic_of (α := α))).bind (Gen.iso19111.model.GeographicCRS.ellipsoid (α := α))).bind (fun (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) => Gen.iso19111.model.Conversion.on_ellipsoid (α := α) self ellipsoid)) (Gen.iso19111.model.FactoryError.Format (mapped.wkt2_name ++ " needs the ellipsoid of its CRS")))
  let mut parts := #["+proj=" ++ proj_name]
  if (approx_tmerc = Gen.iso19111.pipeline.TmercExport.Approximate) ∧ ((code = (9807 : Int)) ∨ (code = (1111 : Int))) then
    parts := parts.push "+approx"
  match mapped.proj_aux with
  | some aux =>
    let t'36 := Gen.iso19111.buildop.push_aux (α := α) parts aux
    parts := t'36
  | _ =>
    pure ()
  if code = (9829 : Int) then
    let latitude := Gen.iso19111.model.Conversion.numeric_degrees (α := α) self (8832 : Int)
    let t'39 := Gen.iso19111.buildop.push_number (α := α) parts "lat_0" (if latitude ≥ (0.0 : α) then (90.0 : α) else (-90.0 : α))
    parts := t'39
  for param in mapped.params do
    let some proj_name'40 := param.proj_name
      | continue
    if ((param.epsg_code = (8814 : Int)) ∧ ((Gen.iso19111.model.Conversion.measure_of (α := α) self param).isNone = true)) ∧ ((decide ((code = (9812 : Int)) ∨ (code = (9815 : Int)))) = true) then
      continue
    let value := match (code, param.epsg_code) with | (9826, 8806) | (9828, 8806) | (9828, 8807) => (0.0 : α) - (Gen.iso19111.model.Conversion.proj_value (α := α) self param) | _ => Gen.iso19111.model.Conversion.proj_value (α := α) self param
    if (param.epsg_code = (8836 : Int)) ∧ (Num.eq value (0.0 : α)) then
      continue
    let t'43 := Gen.iso19111.buildop.push_number (α := α) parts proj_name'40 value
    parts := t'43
    if ((decide ((code = (9801 : Int)) ∨ (code = (9826 : Int)))) = true) ∧ (proj_name'40 = "lat_1") then
      let t'45 := Gen.iso19111.buildop.push_number (α := α) parts "lat_0" value
      parts := t'45
  return Rs.join parts " "

@[nospecialize] def Gen.iso19111.model.Conversion.export_to_proj_inner.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.iso19111.model.Conversion α)) (approx_tmerc : Gen.iso19111.pipeline.TmercExport), (Except Gen.iso19111.model.FactoryError String) :=
  match n with
  | 0 => fun self approx_tmerc => default
  | n + 1 => fun self approx_tmerc => Gen.iso19111.model.Conversion.export_to_proj_inner.once (α := α) (Gen.iso19111.model.Conversion.export_to_proj_inner.deep (α := α) n) self approx_tmerc

@[nospecialize] def Gen.iso19111.model.Conversion.export_to_proj_inner {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) (approx_tmerc : Gen.iso19111.pipeline.TmercExport) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.model.Conversion.export_to_proj_inner.once (α := α) (Gen.iso19111.model.Conversion.export_to_proj_inner.deep (α := α) Rs.loopFuel) self approx_tmerc

@[nospecialize] def Gen.iso19111.model.Conversion.export_to_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.model.Conversion.export_to_proj_inner (α := α) self Gen.iso19111.pipeline.TmercExport.Exact

@[nospecialize] def Gen.iso19111.model.Conversion.export_to_proj_string_approx_tmerc {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.model.Conversion.export_to_proj_inner (α := α) self Gen.iso19111.pipeline.TmercExport.Approximate

@[nospecialize] def Gen.iso19111.model.Conversion.with_positive_scale {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Option (Gen.iso19111.model.Conversion α)) := do
  let t'1 ← Gen.iso19111.model.Conversion.measure_of_code (α := α) self (8805 : Int)
  let scale := Gen.iso19111.model.Measure.si_value (α := α) t'1
  if ((((self.inverted = true) ∨ ((Gen.iso19111.model.OperationMethod.epsg_number (α := α) self.method) ≠ (9807 : Int))) ∨ (scale ≥ (0.0 : α))) ∨ (¬ Num.eq (Gen.iso19111.model.Conversion.numeric_si (α := α) self (8806 : Int)) (0.0 : α))) ∨ (¬ Num.eq (Gen.iso19111.model.Conversion.numeric_si (α := α) self (8807 : Int)) (0.0 : α)) then
    return (← none)
  let mut positive := self
  for t'3 in Rs.rangeI 0 (Int.ofNat positive.parameters.size) do
    let t'6 := t'3
    match (Rs.idx positive.parameters t'6).value with
    | Gen.iso19111.model.ParameterValue.Measure measure =>
      let mut measure := measure
      if measure.unit.kind = Gen.iso19111.model.UnitKind.Scale then
        measure := ({ measure with value := -measure.value } : (Gen.iso19111.model.Measure α))
        positive := ({ positive with parameters := Rs.setIdx positive.parameters t'6 ({ (Rs.idx positive.parameters t'6) with value := Gen.iso19111.model.ParameterValue.Measure measure } : (Gen.iso19111.model.Parameter α)) } : (Gen.iso19111.model.Conversion α))
    | _ =>
      pure ()
  some positive

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.conversion_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : (Except Gen.iso19111.model.FactoryError String) := do
  match Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) self) with
  | some ellipsoid =>
    match Gen.iso19111.model.Conversion.on_ellipsoid (α := α) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) self) ellipsoid with
    | some text =>
      return text
    | _ =>
      pure ()
  | _ =>
    pure ()
  let export' := fun (conversion : (Gen.iso19111.model.Conversion α)) => match self.conversion.identified.proj_method_override with | some ("tmerc approx") | some ("utm approx") => Gen.iso19111.model.Conversion.export_to_proj_string_approx_tmerc (α := α) conversion | _ => Gen.iso19111.model.Conversion.export_to_proj_string (α := α) conversion
  let axes := Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) self)
  let east_north := (let part__3 := axes; if ((2 ≤ part__3.size)) ∧ (let x := Rs.idx part__3 0; let y := Rs.idx part__3 1; (((Gen.iso19111.model.Axis.direction' (α := α) x) = "east") ∧ ((Gen.iso19111.model.Axis.direction' (α := α) y) = "north"))) then (let x := Rs.idx part__3 0; let y := Rs.idx part__3 1; true) else (match axes with | _ => false))
  let t'4 := Gen.iso19111.model.Conversion.with_positive_scale (α := α) self.conversion
  match t'4 with
  | some positive =>
    if (east_north = true) then
      let t'6 ← export' positive
      return Rs.join (Rs.splitn t'6 ((1 : Int) + 1) (Rs.pStr " +lat_0=")) " +axis=wsu +lat_0="
    else
      match t'4 with
      | _ =>
        export' self.conversion
  | _ =>
    match t'4 with
    | _ =>
      export' self.conversion

@[nospecialize] def Gen.iso19111.model.Transformation.create_from_code {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (code : Int) (values : (Array (Gen.iso19111.model.ParameterValue α))) (domain : (Gen.iso19111.model.ObjectDomain α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let t'1 ← Rs.okOr ((Gen.iso19111.parammap.method_by_code (α := α)) code) (Gen.iso19111.model.FactoryError.Invalid ("unknown operation method EPSG:" ++ (toString code)))
  let mapped := t'1
  let t'2 ← (Gen.iso19111.buildop.mapped_method (α := α)) mapped values
  let (method, parameters) := t'2
  let mut identified := (Gen.iso19111.buildop.identified_from (α := α)) props mapped.wkt2_name
  identified := ({ identified with domains := #[domain] } : (Gen.iso19111.model.Identified α))
  return ({ identified := identified, method := method, parameters := parameters, source := some (Gen.iso19111.model.Crs.share (α := α) source), target := some (Gen.iso19111.model.Crs.share (α := α) target), interpolation := none, accuracy := none, accuracy_text := none, version := none, point_motion := false, forward := none, ballpark := false, source_epoch := none, target_epoch := none, inverted := false } : (Gen.iso19111.model.Transformation α))

@[nospecialize] def Gen.iso19111.model.Crs.extract_geographic_crs.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.GeographicCRS α))) (self : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeographicCRS α)) :=
  (let t'1 := self; match t'1 with | Gen.iso19111.model.Crs.Geographic crs | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) => some crs | Gen.iso19111.model.Crs.Projected crs => (match Gen.iso19111.model.ProjectedCRS.base_crs (α := α) crs with | Gen.iso19111.model.GeodeticCRS.Geographic crs'2 => some crs'2 | _ => none) | Gen.iso19111.model.Crs.DerivedProjected crs => rec' (Gen.iso19111.model.Crs.Projected (Gen.iso19111.model.DerivedProjectedCRS.base_crs (α := α) crs)) | Gen.iso19111.model.Crs.Derived crs => (if ((Gen.iso19111.niche.DerivedCRS.kind (α := α) crs) = Gen.iso19111.niche.DerivedKind.Geographic) then (rec' (Gen.iso19111.niche.DerivedCRS.base_crs (α := α) crs)) else (match t'1 with | Gen.iso19111.model.Crs.Compound crs => (Gen.iso19111.model.CompoundCRS.components' (α := α) crs).findSome? (rec') | Gen.iso19111.model.Crs.Bound crs => rec' (Gen.iso19111.model.BoundCRS.source_crs (α := α) crs) | _ => none)) | _ => (match t'1 with | Gen.iso19111.model.Crs.Compound crs => (Gen.iso19111.model.CompoundCRS.components' (α := α) crs).findSome? (rec') | Gen.iso19111.model.Crs.Bound crs => rec' (Gen.iso19111.model.BoundCRS.source_crs (α := α) crs) | _ => none))

@[nospecialize] def Gen.iso19111.model.Crs.extract_geographic_crs.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.GeographicCRS α)) :=
  match n with
  | 0 => fun self => default
  | n + 1 => fun self => Gen.iso19111.model.Crs.extract_geographic_crs.once (α := α) (Gen.iso19111.model.Crs.extract_geographic_crs.deep (α := α) n) self

@[nospecialize] def Gen.iso19111.model.Crs.extract_geographic_crs {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.GeographicCRS α)) :=
  Gen.iso19111.model.Crs.extract_geographic_crs.once (α := α) (Gen.iso19111.model.Crs.extract_geographic_crs.deep (α := α) Rs.loopFuel) self

@[nospecialize] def Gen.iso19111.model.Transformation.create_shared {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (interpolation : (Option (Gen.iso19111.model.Crs α))) (method_name : String) (parameters : (Array (Gen.iso19111.model.OperationParameter α))) (values : (Array (Gen.iso19111.model.ParameterValue α))) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  if (Int.ofNat parameters.size) ≠ (Int.ofNat values.size) then
    throw (Gen.iso19111.model.FactoryError.Invalid "Inconsistent number of parameters and parameter values")
  let stored := (parameters.zip values).map (fun ((parameter, value) : ((Gen.iso19111.model.OperationParameter α) × (Gen.iso19111.model.ParameterValue α))) => (let (code_space, code) := (Option.map (fun (identifier : Gen.iso19111.model.Identifier) => (identifier.code_space, identifier.code)) (Rs.getO parameter.identified.identifiers 0)).getD ("", ""); ({ name := Gen.iso19111.model.OperationParameter.name (α := α) parameter, code_space := code_space, code := code, value := value } : (Gen.iso19111.model.Parameter α))))
  return ({ identified := (Gen.iso19111.buildop.identified_from (α := α)) props "", method := (Gen.iso19111.model.OperationMethod.create (α := α)) method_name parameters, parameters := stored, source := some source, target := some target, interpolation := interpolation, accuracy := accuracy, accuracy_text := none, version := none, point_motion := false, forward := none, ballpark := false, source_epoch := none, target_epoch := none, inverted := false } : (Gen.iso19111.model.Transformation α))

@[nospecialize] def Gen.iso19111.model.Crs.extract_vertical_crs.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.VerticalCRS α))) (self : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.VerticalCRS α)) :=
  (let t'1 := self; match t'1 with | Gen.iso19111.model.Crs.Vertical crs => some crs | Gen.iso19111.model.Crs.Derived crs => (if ((Gen.iso19111.niche.DerivedCRS.kind (α := α) crs) = Gen.iso19111.niche.DerivedKind.Vertical) then (rec' (Gen.iso19111.niche.DerivedCRS.base_crs (α := α) crs)) else (match t'1 with | Gen.iso19111.model.Crs.Compound crs => (Gen.iso19111.model.CompoundCRS.components' (α := α) crs).findSome? (rec') | Gen.iso19111.model.Crs.Bound crs => rec' (Gen.iso19111.model.BoundCRS.source_crs (α := α) crs) | _ => none)) | _ => (match t'1 with | Gen.iso19111.model.Crs.Compound crs => (Gen.iso19111.model.CompoundCRS.components' (α := α) crs).findSome? (rec') | Gen.iso19111.model.Crs.Bound crs => rec' (Gen.iso19111.model.BoundCRS.source_crs (α := α) crs) | _ => none))

@[nospecialize] def Gen.iso19111.model.Crs.extract_vertical_crs.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.VerticalCRS α)) :=
  match n with
  | 0 => fun self => default
  | n + 1 => fun self => Gen.iso19111.model.Crs.extract_vertical_crs.once (α := α) (Gen.iso19111.model.Crs.extract_vertical_crs.deep (α := α) n) self

@[nospecialize] def Gen.iso19111.model.Crs.extract_vertical_crs {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.VerticalCRS α)) :=
  Gen.iso19111.model.Crs.extract_vertical_crs.once (α := α) (Gen.iso19111.model.Crs.extract_vertical_crs.deep (α := α) Rs.loopFuel) self

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.is_equivalent_to_datum {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) (other : (Gen.iso19111.model.Datum α)) : Bool :=
  match other with | Gen.iso19111.model.Datum.Geodetic datum => (if (((Gen.iso19111.equiv.frame_equivalent (α := α)) self datum) = true) then true else (match other with | _ => false)) | _ => (match other with | _ => false)

@[nospecialize] def Gen.iso19111.model.Conversion.create_proj_based {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (proj_string : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  let t'1 ← (Gen.iso19111.buildop.reject_nested_pipeline (α := α)) proj_string
  return ({ source_epoch := none, target_epoch := none, identified := (Gen.iso19111.buildop.identified_from (α := α)) props "PROJ-based coordinate operation", method := (Gen.iso19111.model.OperationMethod.proj_based (α := α)) proj_string, parameters := #[], source := none, target := none, version := none, inverted := false, interpolation := none } : (Gen.iso19111.model.Conversion α))

@[nospecialize] def Gen.iso19111.model.GeocentricCRS.frame {α : Type} [Num α] (self : (Gen.iso19111.model.GeocentricCRS α)) : (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) :=
  self.datum.or (self.ensemble.bind (Gen.iso19111.projstring.geodetic_member (α := α)))

@[nospecialize] def Gen.iso19111.model.GeocentricCRS.ellipsoid_and_meridian_clauses {α : Type} [Num α] (self : (Gen.iso19111.model.GeocentricCRS α)) : (Array String) := Id.run do
  let some frame := Gen.iso19111.model.GeocentricCRS.frame (α := α) self
    | return #[]
  let mut clauses := #[(Gen.iso19111.projstring.ellipsoid_proj (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) frame)]
  clauses := clauses ++ ((Gen.iso19111.projstring.prime_meridian_proj (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) frame)).toArray
  return clauses

@[nospecialize] def Gen.iso19111.model.GeocentricCRS.export_to_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.GeocentricCRS α)) : (Except Gen.iso19111.model.FactoryError String) := do
  match (Gen.iso19111.projstring.extension_proj (α := α)) self.identified with
  | some text =>
    return text
  | _ =>
    pure ()
  let t'1 ← Rs.okOr (Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO (Gen.iso19111.model.CartesianCS.axes' (α := α) self.coordinate_system) 0)) (Gen.iso19111.model.FactoryError.Format "a geocentric CRS has no axis")
  let unit := t'1
  if (Gen.iso19111.model.UnitOfMeasure.name' (α := α) unit) ≠ "metre" then
    throw (Gen.iso19111.model.FactoryError.Format "geocentric CRS PROJ export requires a metre unit")
  let mut parts := #["+proj=geocent"]
  let token := (((Gen.iso19111.model.GeocentricCRS.datum' (α := α) self).bind (Gen.iso19111.projstring.datum_code_token (α := α))).or (self.ensemble.bind (Gen.iso19111.projstring.ensemble_code_token (α := α)))).or (self.ensemble.bind (Gen.iso19111.projstring.ensemble_as_datum_token (α := α)))
  match token with
  | some token'2 =>
    parts := parts.push ("+datum=" ++ token'2)
  | _ =>
    parts := parts ++ (Gen.iso19111.model.GeocentricCRS.ellipsoid_and_meridian_clauses (α := α) self)
  parts := parts.push "+units=m"
  parts := parts.push "+no_defs"
  parts := parts.push "+type=crs"
  return Rs.join parts " "

@[nospecialize] def Gen.iso19111.model.GeocentricCRS.export_with {α : Type} [Num α] (self : (Gen.iso19111.model.GeocentricCRS α)) (extras : (Gen.iso19111.projstring.ProjExtras α)) : (Except Gen.iso19111.model.FactoryError String) := do
  let some values := extras.towgs84
    | return (← Gen.iso19111.model.GeocentricCRS.export_to_proj_string (α := α) self)
  let t'2 ← Rs.okOr (Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO (Gen.iso19111.model.CartesianCS.axes' (α := α) self.coordinate_system) 0)) (Gen.iso19111.model.FactoryError.Format "a geocentric CRS has no axis")
  let unit := t'2
  if (Gen.iso19111.model.UnitOfMeasure.name' (α := α) unit) ≠ "metre" then
    throw (Gen.iso19111.model.FactoryError.Format "geocentric CRS PROJ export requires a metre unit")
  let mut parts := #["+proj=geocent"]
  parts := parts ++ (Gen.iso19111.model.GeocentricCRS.ellipsoid_and_meridian_clauses (α := α) self)
  parts := parts.push ((Gen.iso19111.projstring.towgs84_clause (α := α)) values)
  parts := parts.push "+units=m"
  parts := parts.push "+no_defs"
  parts := parts.push "+type=crs"
  return Rs.join parts " "

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.export_with {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) (extras : (Gen.iso19111.projstring.ProjExtras α)) : (Except Gen.iso19111.model.FactoryError String) :=
  match self with | Gen.iso19111.model.GeodeticCRS.Geographic crs => .ok ((Gen.iso19111.projstring.geographic_proj (α := α)) crs extras) | Gen.iso19111.model.GeodeticCRS.Geocentric crs => Gen.iso19111.model.GeocentricCRS.export_with (α := α) crs extras | Gen.iso19111.model.GeodeticCRS.Spherical _ => .error (Gen.iso19111.model.FactoryError.Format "GeodeticCRS::exportToPROJString() not supported on spherical planetocentric coordinate systems")

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.pseudo_mercator_proj {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : (Option String) := do
  let conversion := Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) self
  let method := Gen.iso19111.model.Conversion.method' (α := α) conversion
  let pseudo := decide ((Gen.iso19111.model.OperationMethod.epsg_number (α := α) method) = (1024 : Int))
  if (¬ (pseudo = true)) ∧ (¬ ((Rs.eqIgnoreCase (Gen.iso19111.model.Conversion.name (α := α) conversion) "Popular Visualisation Mercator") = true)) then
    return (← none)
  let t'1 ← Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) self)
  let radius := (Gen.iso19111.wkt.format_g (α := α)) (Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) t'1)) (15 : Int)
  let mut text := "+proj=merc +a=" ++ radius ++ " +b=" ++ radius ++ " +lat_ts=0 +lon_0=" ++ ((Gen.iso19111.wkt.format_g (α := α)) (Gen.iso19111.model.Conversion.numeric_degrees (α := α) conversion (8802 : Int)) (15 : Int)) ++ " +x_0=" ++ ((Gen.iso19111.wkt.format_g (α := α)) (Gen.iso19111.model.Conversion.numeric_si (α := α) conversion (8806 : Int)) (15 : Int)) ++ " +y_0=" ++ ((Gen.iso19111.wkt.format_g (α := α)) (Gen.iso19111.model.Conversion.numeric_si (α := α) conversion (8807 : Int)) (15 : Int)) ++ " +k=1"
  match Rs.getO (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) self)) 0 with
  | some axis =>
    text := text.push ' '
    text := text ++ ((Gen.iso19111.projstring.linear_unit_clause (α := α)) (Gen.iso19111.model.Axis.unit' (α := α) axis))
  | _ =>
    pure ()
  text := text ++ " +nadgrids=@null +wktext +no_defs +type=crs"
  some text

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.export_with {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) (extras : (Gen.iso19111.projstring.ProjExtras α)) : (Except Gen.iso19111.model.FactoryError String) := do
  match (Gen.iso19111.model.ProjectedCRS.pseudo_mercator_proj (α := α) self).filter (fun (_ : String) => !(Gen.iso19111.projstring.ProjExtras.has_shift (α := α) extras)) with
  | some text =>
    let mut text := text
    if self.identified.over = true then
      text := Rs.join (Rs.splitn text ((1 : Int) + 1) (Rs.pStr " +wktext")) " +over +wktext"
    return text
  | _ =>
    pure ()
  match (self.identified.extension_proj4.filter (fun (_ : String) => !(Gen.iso19111.projstring.ProjExtras.has_shift (α := α) extras))).filter (fun (text : String) => (Rs.words text).any (fun (term : String) => (Option.map (fun (key : String) => !(match key with | "proj" | "type" | "towgs84" => true | _ => false)) ((Rs.stripPrefix term (Rs.pChar '+')).bind (fun (term'1 : String) => Rs.getO (Rs.split term'1 (Rs.pChar '=')) 0))).getD false)) with
  | some text =>
    if (Rs.contains text (Rs.pStr "+type=crs")) = true then
      return text
    return text ++ " +type=crs"
  | _ =>
    pure ()
  let t'2 ← Gen.iso19111.model.ProjectedCRS.conversion_proj_string (α := α) self
  let mut text := t'2
  if (Gen.iso19111.model.ProjectedCRS.has_west_south_axes (α := α) self) = true then
    text := Rs.join (Rs.splitn text ((1 : Int) + 1) (Rs.pStr "+axis=swu")) "+czech"
  if ((Option.map (Gen.iso19111.model.Ellipsoid.is_sphere (α := α)) (Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) self))).getD false) = true then
    text := Rs.join ((Rs.split text (Rs.pChar ' ')).filter (fun (token : String) => !(match token with | "+R_A" | "+f=0" => true | _ => false))) " "
  if (¬ ((Rs.contains text (Rs.pStr " +axis=")) = true)) ∧ (¬ ((Rs.contains text (Rs.pStr " +czech")) = true)) then
    match (Gen.iso19111.projstring.reversed_axes (α := α)) (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) self)) with
    | some axis =>
      let end' := (Rs.find text (Rs.pStr " +")).getD (Rs.slen text)
      text := Rs.sliceStr text 0 end' ++ (" +axis=" ++ axis) ++ Rs.sliceStr text end' (Rs.slen text)
    | _ =>
      pure ()
  text := text.push ' '
  text := text ++ ((Gen.iso19111.projstring.crs_datum_clause (α := α)) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) self) extras)
  match Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) self)) 0) with
  | some unit =>
    text := text.push ' '
    text := text ++ ((Gen.iso19111.projstring.linear_unit_clause (α := α)) unit)
  | _ =>
    pure ()
  if self.identified.over = true then
    text := text ++ " +over"
  text := text ++ " +no_defs +type=crs"
  return text

@[nospecialize] def Gen.iso19111.model.Conversion.create_utm_hemisphere {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (zone : Int) (hemisphere : Gen.iso19111.buildop.UtmHemisphere) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  if ¬ ((decide ((1 : Int) ≤ zone) && decide (zone ≤ (60 : Int))) = true) then
    throw (Gen.iso19111.model.FactoryError.Invalid "Invalid zone number")
  let mut props'1 := props
  if props'1.name.isNone = true then
    let letter := match hemisphere with | Gen.iso19111.buildop.UtmHemisphere.North => 'N' | Gen.iso19111.buildop.UtmHemisphere.South => 'S'
    let base := match hemisphere with | Gen.iso19111.buildop.UtmHemisphere.North => (16000 : Int) | Gen.iso19111.buildop.UtmHemisphere.South => (16100 : Int)
    props'1 := ({ props'1 with name := some ("UTM zone " ++ (toString zone) ++ (String.singleton letter)) } : Gen.iso19111.buildop.OpProps)
    props'1 := ({ props'1 with code_space := some "EPSG" } : Gen.iso19111.buildop.OpProps)
    props'1 := ({ props'1 with code := some (toString (base + zone)) } : Gen.iso19111.buildop.OpProps)
  let longitude := ((Num.ofInt zone : α) * (6.0 : α)) - (183.0 : α)
  let northing := match hemisphere with | Gen.iso19111.buildop.UtmHemisphere.North => (0.0 : α) | Gen.iso19111.buildop.UtmHemisphere.South => (10000000.0 : α)
  (Gen.iso19111.model.Conversion.from_code (α := α)) props'1 (9807 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) (0.0 : α), (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.scale (α := α)) (0.9996 : α), (Gen.iso19111.model.ParameterValue.length (α := α)) (500000.0 : α), (Gen.iso19111.model.ParameterValue.length (α := α)) northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_utm_north {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (zone : Int) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.create_utm_hemisphere (α := α)) props zone Gen.iso19111.buildop.UtmHemisphere.North

@[nospecialize] def Gen.iso19111.model.Conversion.create_utm_south {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (zone : Int) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.create_utm_hemisphere (α := α)) props zone Gen.iso19111.buildop.UtmHemisphere.South

@[nospecialize] def Gen.iso19111.model.Conversion.create_popular_visualisation_pseudo_mercator {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (1024 : Int) ((Gen.iso19111.buildop.angles_lengths (α := α)) latitude longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.from_name {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (name : String) (values : (Array (Gen.iso19111.model.ParameterValue α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  let t'1 ← Rs.okOr ((Gen.iso19111.parammap.method_by_name (α := α)) name) (Gen.iso19111.model.FactoryError.Invalid ("unknown operation method " ++ name))
  let mapped := t'1
  (Gen.iso19111.model.Conversion.from_mapped (α := α)) props mapped values

@[nospecialize] def Gen.iso19111.model.Conversion.create_equidistant_cylindrical {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Equidistant Cylindrical" #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) (0.0 : α), (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_mollweide {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Mollweide" ((Gen.iso19111.buildop.long_lengths (α := α)) longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_orthographic {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Orthographic" ((Gen.iso19111.buildop.angles_lengths (α := α)) latitude longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_transverse_mercator {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (scale : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (9807 : Int) ((Gen.iso19111.buildop.angles_scale_lengths (α := α)) latitude longitude scale false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.CompoundCRS.of_text {α : Type} [Num α] (name : String) (components : (Array (Gen.iso19111.model.Crs α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CompoundCRS α)) := do
  let t'1 := components
  let part__2 := t'1
  if ((2 ≤ part__2.size)) then
    let first := Rs.idx part__2 0
    let second := Rs.idx part__2 1
    if ¬ (((Gen.iso19111.model.may_be_joined (α := α)) first second) = true) then
      throw (Gen.iso19111.model.FactoryError.Invalid (Gen.iso19111.model.NOT_ALLOWED_PARTS (α := α) : String))
  else
    match t'1 with
    | _ =>
      pure ()
  (Gen.iso19111.model.CompoundCRS.create (α := α)) name components

@[nospecialize] def Gen.iso19111.model.Conversion.create_mercator_variant_b {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (9805 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.identify {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) : (Array ((Gen.iso19111.model.Crs α) × Int)) := Id.run do
  let name := Gen.iso19111.model.GeodeticCRS.name (α := α) self
  let axis_order := (let t'1 := self; match t'1 with | Gen.iso19111.model.GeodeticCRS.Geographic crs => (if (crs.implicit_cs = true) then Gen.iso19111.equiv.IdentifyAxisOrder.Implicit else (match t'1 with | _ => Gen.iso19111.equiv.IdentifyAxisOrder.Exact)) | _ => (match t'1 with | _ => Gen.iso19111.equiv.IdentifyAxisOrder.Exact))
  let candidates := #[Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α)), Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4267 (α := α)), Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4269 (α := α))]
  for candidate in candidates do
    let candidate_name := Gen.iso19111.model.GeodeticCRS.name (α := α) candidate
    let name_equal := decide (name = candidate_name)
    let name_equivalent := (Gen.iso19111.equiv.equivalent_name (α := α)) name candidate_name
    let equivalent := (Gen.iso19111.equiv.identify_equivalent (α := α)) self candidate axis_order
    let mut t'2 : Int := default
    if (name_equivalent = true) ∧ (equivalent = true) then
      if name_equal = true then
        t'2 := (100 : Int)
      else
        t'2 := (90 : Int)
    else
      if (name_equal = true) ∧ (¬ (equivalent = true)) then
        t'2 := (25 : Int)
      else
        if equivalent = true then
          t'2 := (70 : Int)
        else
          continue
    let confidence := t'2
    return #[((Gen.iso19111.equiv.candidate_as_crs (α := α)) candidate, confidence)]
  return #[]

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.wkt1_extension_proj4 {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : (Option String) := do
  let suffix := " +type=crs"
  match Gen.iso19111.model.ProjectedCRS.pseudo_mercator_proj (α := α) self with
  | some text =>
    return (← Option.map (fun (x__ : String) => x__) (Rs.stripSuffix text (Rs.pStr suffix)))
  | _ =>
    pure ()
  if (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) self))) = "Geostationary Satellite (Sweep X)" then
    let t'3 ← (Gen.iso19111.model.ProjectedCRS.export_with (α := α) self (default : (Gen.iso19111.projstring.ProjExtras α))).toOption
    let text := t'3
    return (← Option.map (fun (x__ : String) => x__) (Rs.stripSuffix text (Rs.pStr suffix)))
  none

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.export_to_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.model.ProjectedCRS.export_with (α := α) self (default : (Gen.iso19111.projstring.ProjExtras α))

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.axis_order {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : (Option (Array Int)) := do
  let t'1 ← (Gen.iso19111.projstring.projected_axis_order (α := α)) self
  let order := t'1
  let t'2 ← Rs.splitOnce order (Rs.pChar ',')
  let (first, second) := t'2
  let t'3 ← (Rs.parseInt (-(2 ^ 7)) (2 ^ 7 - 1) first).toOption
  let t'4 ← (Rs.parseInt (-(2 ^ 7)) (2 ^ 7 - 1) second).toOption
  some #[t'3, t'4]

@[nospecialize] def Gen.iso19111.model.Ellipsoid.export_to_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.Ellipsoid α)) : String :=
  (Gen.iso19111.projstring.ellipsoid_proj (α := α)) self

@[nospecialize] def Gen.iso19111.model.DatumEnsemble.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.DatumEnsemble α)) (other : (Gen.iso19111.model.DatumEnsemble α)) : Bool :=
  (Gen.iso19111.equiv.ensemble_equivalent (α := α)) self other

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) (other : (Gen.iso19111.model.GeodeticReferenceFrame α)) : Bool :=
  (Gen.iso19111.equiv.frame_equivalent (α := α)) self other

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) (other : (Gen.iso19111.model.VerticalReferenceFrame α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  (Gen.iso19111.equiv.vertical_equivalent (α := α)) self other criterion

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) (other : (Gen.iso19111.model.VerticalReferenceFrame α)) : Bool :=
  Gen.iso19111.model.VerticalReferenceFrame.is_equivalent_to_with (α := α) self other Gen.iso19111.equiv.Equivalence.Strict

@[nospecialize] def Gen.iso19111.model.Conversion.create {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (method_name : String) (parameters : (Array (Gen.iso19111.model.OperationParameter α))) (values : (Array (Gen.iso19111.model.ParameterValue α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  if (Int.ofNat parameters.size) ≠ (Int.ofNat values.size) then
    throw (Gen.iso19111.model.FactoryError.Invalid "Inconsistent number of parameters and parameter values")
  let stored := (parameters.zip values).map (fun ((parameter, value) : ((Gen.iso19111.model.OperationParameter α) × (Gen.iso19111.model.ParameterValue α))) => ({ name := Gen.iso19111.model.OperationParameter.name (α := α) parameter, code_space := "", code := "", value := value } : (Gen.iso19111.model.Parameter α)))
  return ({ source_epoch := none, target_epoch := none, identified := (Gen.iso19111.buildop.identified_from (α := α)) props "", method := (Gen.iso19111.model.OperationMethod.create (α := α)) method_name parameters, parameters := stored, source := none, target := none, version := none, inverted := false, interpolation := none } : (Gen.iso19111.model.Conversion α))

@[nospecialize] def Gen.iso19111.model.Conversion.create_albers_equal_area {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude_origin : α) (longitude_origin : α) (latitude_1 : α) (latitude_2 : α) (easting : α) (northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (9822 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_origin, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude_origin, (Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_1, (Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_2, (Gen.iso19111.model.ParameterValue.length (α := α)) easting, (Gen.iso19111.model.ParameterValue.length (α := α)) northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_american_polyconic {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "American Polyconic" ((Gen.iso19111.buildop.angles_lengths (α := α)) latitude longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_azimuthal_equidistant {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Azimuthal Equidistant" ((Gen.iso19111.buildop.angles_lengths (α := α)) latitude longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_bonne {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Bonne" ((Gen.iso19111.buildop.angles_lengths (α := α)) latitude longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_by_name {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (name : String) (values : (Array (Gen.iso19111.model.ParameterValue α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props name values

@[nospecialize] def Gen.iso19111.model.Conversion.create_cassini_soldner {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Cassini-Soldner" ((Gen.iso19111.buildop.angles_lengths (α := α)) latitude longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_eckert {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (which : Int) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  let mut t'1 : String := default
  match which with
  | 1 =>
    t'1 := "Eckert I"
  | 2 =>
    t'1 := "Eckert II"
  | 3 =>
    t'1 := "Eckert III"
  | 4 =>
    t'1 := "Eckert IV"
  | 5 =>
    t'1 := "Eckert V"
  | 6 =>
    t'1 := "Eckert VI"
  | _ =>
    throw (Gen.iso19111.model.FactoryError.Invalid "Eckert projection number must be 1 to 6")
  let name := t'1
  (Gen.iso19111.model.Conversion.from_name (α := α)) props name #[(Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_equal_earth {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Equal Earth" ((Gen.iso19111.buildop.long_lengths (α := α)) longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_equidistant_conic {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude_origin : α) (longitude_origin : α) (latitude_1 : α) (latitude_2 : α) (easting : α) (northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Equidistant Conic" #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_origin, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude_origin, (Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_1, (Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_2, (Gen.iso19111.model.ParameterValue.length (α := α)) easting, (Gen.iso19111.model.ParameterValue.length (α := α)) northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_equidistant_cylindrical_spherical {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Equidistant Cylindrical (Spherical)" #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) (0.0 : α), (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_gall {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Gall Stereographic" ((Gen.iso19111.buildop.long_lengths (α := α)) longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_gauss_schreiber_transverse_mercator {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (scale : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Gauss Schreiber Transverse Mercator" ((Gen.iso19111.buildop.angles_scale_lengths (α := α)) latitude longitude scale false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_geostationary_satellite_sweep_x {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (height : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Geostationary Satellite (Sweep X)" #[(Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.length (α := α)) height, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_geostationary_satellite_sweep_y {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (height : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Geostationary Satellite (Sweep Y)" #[(Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.length (α := α)) height, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_gnomonic {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Gnomonic" ((Gen.iso19111.buildop.angles_lengths (α := α)) latitude longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_goode_homolosine {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Goode Homolosine" ((Gen.iso19111.buildop.long_lengths (α := α)) longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_guam_projection {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Guam Projection" ((Gen.iso19111.buildop.angles_lengths (α := α)) latitude longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_hotine_oblique_mercator_two_point_natural_origin {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude_centre : α) (latitude_1 : α) (longitude_1 : α) (latitude_2 : α) (longitude_2 : α) (scale : α) (easting : α) (northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Hotine Oblique Mercator Two Point Natural Origin" #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_centre, (Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_1, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude_1, (Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_2, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude_2, (Gen.iso19111.model.ParameterValue.scale (α := α)) scale, (Gen.iso19111.model.ParameterValue.length (α := α)) easting, (Gen.iso19111.model.ParameterValue.length (α := α)) northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_hotine_oblique_mercator_variant_a {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (azimuth : α) (gamma : α) (scale : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (9812 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) azimuth, (Gen.iso19111.model.ParameterValue.angle (α := α)) gamma, (Gen.iso19111.model.ParameterValue.scale (α := α)) scale, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_hotine_oblique_mercator_variant_b {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (azimuth : α) (gamma : α) (scale : α) (easting : α) (northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (9815 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) azimuth, (Gen.iso19111.model.ParameterValue.angle (α := α)) gamma, (Gen.iso19111.model.ParameterValue.scale (α := α)) scale, (Gen.iso19111.model.ParameterValue.length (α := α)) easting, (Gen.iso19111.model.ParameterValue.length (α := α)) northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_identified {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (method_name : String) (method_code_space : String) (method_code : String) (specs : (Array (Gen.iso19111.ctor.ParameterSpec α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  let (parameters, values) := (Gen.iso19111.ctor.parameters_of (α := α)) specs
  let t'1 ← (Gen.iso19111.model.Conversion.create (α := α)) props method_name parameters values
  let mut conversion := t'1
  let (t'3, t'4) := Gen.iso19111.ctor.identify (α := α) conversion.parameters conversion.method specs method_code_space method_code
  conversion := ({ conversion with parameters := t'3 } : (Gen.iso19111.model.Conversion α))
  conversion := ({ conversion with method := t'4 } : (Gen.iso19111.model.Conversion α))
  return conversion

@[nospecialize] def Gen.iso19111.model.Conversion.create_international_map_world_polyconic {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (latitude_1 : α) (latitude_2 : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "International Map of the World Polyconic" #[(Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_1, (Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_2, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_interrupted_goode_homolosine {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Interrupted Goode Homolosine" ((Gen.iso19111.buildop.long_lengths (α := α)) longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_krovak {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (colatitude : α) (pseudo_parallel : α) (scale : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (9819 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) colatitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) pseudo_parallel, (Gen.iso19111.model.ParameterValue.scale (α := α)) scale, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_krovak_north_oriented {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (colatitude : α) (pseudo_parallel : α) (scale : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (1041 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) colatitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) pseudo_parallel, (Gen.iso19111.model.ParameterValue.scale (α := α)) scale, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_laborde_oblique_mercator {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (azimuth : α) (scale : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (9813 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) azimuth, (Gen.iso19111.model.ParameterValue.scale (α := α)) scale, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_lambert_azimuthal_equal_area {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Lambert Azimuthal Equal Area" ((Gen.iso19111.buildop.angles_lengths (α := α)) latitude longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_lambert_conic_conformal_1sp {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (scale : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (9801 : Int) ((Gen.iso19111.buildop.angles_scale_lengths (α := α)) latitude longitude scale false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_lambert_conic_conformal_1sp_variant_b {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (scale : α) (latitude_false : α) (longitude_false : α) (easting : α) (northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (1102 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.scale (α := α)) scale, (Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_false, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude_false, (Gen.iso19111.model.ParameterValue.length (α := α)) easting, (Gen.iso19111.model.ParameterValue.length (α := α)) northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_lambert_conic_conformal_2sp {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude_origin : α) (longitude_origin : α) (latitude_1 : α) (latitude_2 : α) (easting : α) (northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (9802 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_origin, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude_origin, (Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_1, (Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_2, (Gen.iso19111.model.ParameterValue.length (α := α)) easting, (Gen.iso19111.model.ParameterValue.length (α := α)) northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_lambert_conic_conformal_2sp_belgium {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude_origin : α) (longitude_origin : α) (latitude_1 : α) (latitude_2 : α) (easting : α) (northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (9803 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_origin, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude_origin, (Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_1, (Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_2, (Gen.iso19111.model.ParameterValue.length (α := α)) easting, (Gen.iso19111.model.ParameterValue.length (α := α)) northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_lambert_conic_conformal_2sp_michigan {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude_origin : α) (longitude_origin : α) (latitude_1 : α) (latitude_2 : α) (easting : α) (northing : α) (ellipsoid_scale : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (1051 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_origin, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude_origin, (Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_1, (Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_2, (Gen.iso19111.model.ParameterValue.length (α := α)) easting, (Gen.iso19111.model.ParameterValue.length (α := α)) northing, (Gen.iso19111.model.ParameterValue.scale (α := α)) ellipsoid_scale]

@[nospecialize] def Gen.iso19111.model.Conversion.create_lambert_cylindrical_equal_area {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Lambert Cylindrical Equal Area" ((Gen.iso19111.buildop.angles_lengths (α := α)) latitude longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_lambert_cylindrical_equal_area_spherical {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Lambert Cylindrical Equal Area (Spherical)" ((Gen.iso19111.buildop.angles_lengths (α := α)) latitude longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_local_orthographic {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (azimuth : α) (scale : α) (easting : α) (northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Local Orthographic" #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) azimuth, (Gen.iso19111.model.ParameterValue.scale (α := α)) scale, (Gen.iso19111.model.ParameterValue.length (α := α)) easting, (Gen.iso19111.model.ParameterValue.length (α := α)) northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_mercator_spherical {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (1026 : Int) ((Gen.iso19111.buildop.angles_lengths (α := α)) latitude longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_mercator_variant_a {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (scale : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (9804 : Int) ((Gen.iso19111.buildop.angles_scale_lengths (α := α)) latitude longitude scale false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_miller_cylindrical {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Miller Cylindrical" ((Gen.iso19111.buildop.long_lengths (α := α)) longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_new_zealand_mapping_grid {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "New Zealand Map Grid" ((Gen.iso19111.buildop.angles_lengths (α := α)) latitude longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_oblique_stereographic {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (scale : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Oblique Stereographic" ((Gen.iso19111.buildop.angles_scale_lengths (α := α)) latitude longitude scale false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_polar_stereographic_variant_a {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (scale : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (9810 : Int) ((Gen.iso19111.buildop.angles_scale_lengths (α := α)) latitude longitude scale false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_polar_stereographic_variant_b {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (9829 : Int) #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_quadrilateralized_spherical_cube {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Quadrilateralized Spherical Cube" ((Gen.iso19111.buildop.angles_lengths (α := α)) latitude longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_robinson {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Robinson" ((Gen.iso19111.buildop.long_lengths (α := α)) longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_sinusoidal {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Sinusoidal" ((Gen.iso19111.buildop.long_lengths (α := α)) longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_spherical_cross_track_height {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (peg_latitude : α) (peg_longitude : α) (peg_heading : α) (peg_height : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Spherical Cross-Track Height" #[(Gen.iso19111.model.ParameterValue.angle (α := α)) peg_latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) peg_longitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) peg_heading, (Gen.iso19111.model.ParameterValue.length (α := α)) peg_height]

@[nospecialize] def Gen.iso19111.model.Conversion.create_stereographic {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (scale : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Stereographic" ((Gen.iso19111.buildop.angles_scale_lengths (α := α)) latitude longitude scale false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_transverse_mercator_south_oriented {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (scale : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (9808 : Int) ((Gen.iso19111.buildop.angles_scale_lengths (α := α)) latitude longitude scale false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_tunisia_mining_grid {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_code (α := α)) props (9816 : Int) ((Gen.iso19111.buildop.angles_lengths (α := α)) latitude longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_two_point_equidistant {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude_1 : α) (longitude_1 : α) (latitude_2 : α) (longitude_2 : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Two Point Equidistant" #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_1, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude_1, (Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_2, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude_2, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_van_der_grinten {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Van Der Grinten" ((Gen.iso19111.buildop.long_lengths (α := α)) longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_vertical_perspective {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude : α) (longitude : α) (topocentric_height : α) (viewpoint_height : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Vertical Perspective" #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.length (α := α)) topocentric_height, (Gen.iso19111.model.ParameterValue.length (α := α)) viewpoint_height, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_wagner_i {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Wagner I" ((Gen.iso19111.buildop.long_lengths (α := α)) longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_wagner_ii {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Wagner II" ((Gen.iso19111.buildop.long_lengths (α := α)) longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_wagner_iii {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (latitude_true_scale : α) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Wagner III" #[(Gen.iso19111.model.ParameterValue.angle (α := α)) latitude_true_scale, (Gen.iso19111.model.ParameterValue.angle (α := α)) longitude, (Gen.iso19111.model.ParameterValue.length (α := α)) false_easting, (Gen.iso19111.model.ParameterValue.length (α := α)) false_northing]

@[nospecialize] def Gen.iso19111.model.Conversion.create_wagner_iv {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Wagner IV" ((Gen.iso19111.buildop.long_lengths (α := α)) longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_wagner_v {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Wagner V" ((Gen.iso19111.buildop.long_lengths (α := α)) longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_wagner_vi {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Wagner VI" ((Gen.iso19111.buildop.long_lengths (α := α)) longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.create_wagner_vii {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (longitude : α) (false_easting : α) (false_northing : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  (Gen.iso19111.model.Conversion.from_name (α := α)) props "Wagner VII" ((Gen.iso19111.buildop.long_lengths (α := α)) longitude false_easting false_northing)

@[nospecialize] def Gen.iso19111.model.Conversion.is_utm {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Option (Int × Gen.tmerc.Hemisphere)) :=
  Option.map (fun ((zone, hemisphere) : (Int × Gen.iso19111.buildop.UtmHemisphere)) => (let hemisphere'1 := match hemisphere with | Gen.iso19111.buildop.UtmHemisphere.North => Gen.tmerc.Hemisphere.North | Gen.iso19111.buildop.UtmHemisphere.South => Gen.tmerc.Hemisphere.South; (zone, hemisphere'1))) (Gen.iso19111.model.Conversion.utm_zone (α := α) self)

@[nospecialize] def Gen.iso19111.model.Conversion.validate_parameters {α : Type} [Num α] (self : (Gen.iso19111.model.Conversion α)) : (Array String) :=
  (Gen.iso19111.buildop.validate_method_parameters (α := α)) self.method self.parameters

@[nospecialize] def Gen.iso19111.model.Crs.add_horizontal_derived_conversion.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.iso19111.model.Crs α)) (name : String) (conversion : (Gen.iso19111.model.Conversion α)) (coordinate_system : (Gen.iso19111.model.CoordinateSystem α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))) (self : (Gen.iso19111.model.Crs α)) (name : String) (conversion : (Gen.iso19111.model.Conversion α)) (coordinate_system : (Gen.iso19111.model.CoordinateSystem α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let name'1 := name
  match self with
  | Gen.iso19111.model.Crs.Projected base =>
    return Gen.iso19111.model.Crs.DerivedProjected ((Gen.iso19111.model.DerivedProjectedCRS.create (α := α)) name'1 base conversion coordinate_system)
  | Gen.iso19111.model.Crs.Compound compound =>
    let mut components : (Array (Gen.iso19111.model.Crs α)) := #[]
    let mut replaced := false
    for component in compound.components do
      if (¬ (replaced = true)) ∧ ((match component with | Gen.iso19111.model.Crs.Projected _ | Gen.iso19111.model.Crs.Bound _ => true | _ => false) = true) then
        let t'4 ← rec' component name'1 conversion coordinate_system
        components := components.push t'4
        replaced := true
      else
        components := components.push component
    if ¬ (replaced = true) then
      throw (Gen.iso19111.model.FactoryError.Invalid "the compound CRS has no projected component")
    let t'5 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) "" components
    return Gen.iso19111.model.Crs.Compound t'5
  | Gen.iso19111.model.Crs.Bound bound =>
    let t'7 ← rec' bound.source name'1 conversion coordinate_system
    let source := t'7
    let mut identified := (Gen.iso19111.model.Identified.named (α := α)) (Gen.iso19111.model.Crs.name (α := α) source)
    identified := ({ identified with identifiers := bound.identified.identifiers } : (Gen.iso19111.model.Identified α))
    identified := ({ identified with domains := bound.identified.domains } : (Gen.iso19111.model.Identified α))
    identified := ({ identified with remarks := bound.identified.remarks } : (Gen.iso19111.model.Identified α))
    return Gen.iso19111.model.Crs.Bound ({ identified := identified, source := source, target := bound.target, transformation := bound.transformation } : (Gen.iso19111.model.BoundCRS α))
  | _ =>
    throw (Gen.iso19111.model.FactoryError.Invalid "a horizontal derived conversion applies to a projected CRS")

@[nospecialize] def Gen.iso19111.model.Crs.add_horizontal_derived_conversion.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.iso19111.model.Crs α)) (name : String) (conversion : (Gen.iso19111.model.Conversion α)) (coordinate_system : (Gen.iso19111.model.CoordinateSystem α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  match n with
  | 0 => fun self name conversion coordinate_system => default
  | n + 1 => fun self name conversion coordinate_system => Gen.iso19111.model.Crs.add_horizontal_derived_conversion.once (α := α) (Gen.iso19111.model.Crs.add_horizontal_derived_conversion.deep (α := α) n) self name conversion coordinate_system

@[nospecialize] def Gen.iso19111.model.Crs.add_horizontal_derived_conversion {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (name : String) (conversion : (Gen.iso19111.model.Conversion α)) (coordinate_system : (Gen.iso19111.model.CoordinateSystem α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.model.Crs.add_horizontal_derived_conversion.once (α := α) (Gen.iso19111.model.Crs.add_horizontal_derived_conversion.deep (α := α) Rs.loopFuel) self name conversion coordinate_system

@[nospecialize] def Gen.iso19111.model.Crs.alter_cs_angular_unit {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.Crs α) :=
  match self with | Gen.iso19111.model.Crs.Geographic crs => Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.crs_ops.geographic_angular_unit (α := α)) crs unit) | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) => Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.crs_ops.geographic_angular_unit (α := α)) crs unit) | _ => self

@[nospecialize] def Gen.iso19111.model.Crs.alter_cs_linear_unit.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.iso19111.model.Crs α)) (unit : (Gen.iso19111.model.UnitOfMeasure α)), (Gen.iso19111.model.Crs α)) (self : (Gen.iso19111.model.Crs α)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.Crs α) := Id.run do
  let t'1 := self
  match t'1 with
  | Gen.iso19111.model.Crs.Projected crs =>
    let mut projected := crs
    projected := ({ projected with coordinate_system := (Gen.iso19111.crs_ops.cartesian_with_unit (α := α)) projected.coordinate_system unit } : (Gen.iso19111.model.ProjectedCRS α))
    projected := ({ projected with identified := ({ projected.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ProjectedCRS α))
    return Gen.iso19111.model.Crs.Projected projected
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs) =>
    let mut geocentric := crs
    geocentric := ({ geocentric with coordinate_system := (Gen.iso19111.crs_ops.cartesian_with_unit (α := α)) geocentric.coordinate_system unit } : (Gen.iso19111.model.GeocentricCRS α))
    geocentric := ({ geocentric with identified := ({ geocentric.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeocentricCRS α))
    return Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric geocentric)
  | Gen.iso19111.model.Crs.Geographic crs =>
    if ((Int.ofNat crs.coordinate_system.axes.size) = (3 : Int)) then
      return Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.crs_ops.geographic_linear_unit (α := α)) crs unit)
    else
      match t'1 with
      | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) =>
        if ((Int.ofNat crs.coordinate_system.axes.size) = (3 : Int)) then
          return Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.crs_ops.geographic_linear_unit (α := α)) crs unit)
        else
          match t'1 with
          | Gen.iso19111.model.Crs.Vertical crs =>
            let mut vertical := crs
            let t'8 := Gen.iso19111.crs_ops.replace_linear_axis (α := α) vertical.coordinate_system.axis unit
            vertical := ({ vertical with coordinate_system := ({ vertical.coordinate_system with axis := t'8 } : (Gen.iso19111.model.VerticalCS α)) } : (Gen.iso19111.model.VerticalCRS α))
            vertical := ({ vertical with identified := ({ vertical.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.VerticalCRS α))
            return Gen.iso19111.model.Crs.Vertical vertical
          | Gen.iso19111.model.Crs.Engineering crs =>
            return (Gen.iso19111.crs_ops.engineering_linear_unit (α := α)) crs unit
          | Gen.iso19111.model.Crs.DerivedProjected crs =>
            let mut derived := crs
            match derived.coordinate_system with
            | Gen.iso19111.model.CoordinateSystem.Cartesian cs =>
              let mut cs := cs
              cs := (Gen.iso19111.crs_ops.cartesian_with_unit (α := α)) cs unit
              derived := ({ derived with coordinate_system := Gen.iso19111.model.CoordinateSystem.Cartesian cs } : (Gen.iso19111.model.DerivedProjectedCRS α))
            | _ =>
              pure ()
            derived := ({ derived with identified := ({ derived.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.DerivedProjectedCRS α))
            return Gen.iso19111.model.Crs.DerivedProjected derived
          | Gen.iso19111.model.Crs.Compound crs =>
            let components := (Gen.iso19111.model.CompoundCRS.components' (α := α) crs).map (fun (component : (Gen.iso19111.model.Crs α)) => rec' component unit)
            let .ok created := (Gen.iso19111.model.CompoundCRS.create (α := α)) (Gen.iso19111.model.CompoundCRS.name (α := α) crs) components
              | return self
            let mut created := created
            created := ({ created with identified := ({ created.identified with deprecated := crs.identified.deprecated } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.CompoundCRS α))
            return Gen.iso19111.model.Crs.Compound created
          | Gen.iso19111.model.Crs.Bound crs =>
            let mut bound := crs
            bound := ({ bound with source := rec' crs.source unit } : (Gen.iso19111.model.BoundCRS α))
            return Gen.iso19111.model.Crs.Bound bound
          | _ =>
            return self
      | _ =>
        match t'1 with
        | Gen.iso19111.model.Crs.Vertical crs =>
          let mut vertical := crs
          let t'18 := Gen.iso19111.crs_ops.replace_linear_axis (α := α) vertical.coordinate_system.axis unit
          vertical := ({ vertical with coordinate_system := ({ vertical.coordinate_system with axis := t'18 } : (Gen.iso19111.model.VerticalCS α)) } : (Gen.iso19111.model.VerticalCRS α))
          vertical := ({ vertical with identified := ({ vertical.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.VerticalCRS α))
          return Gen.iso19111.model.Crs.Vertical vertical
        | Gen.iso19111.model.Crs.Engineering crs =>
          return (Gen.iso19111.crs_ops.engineering_linear_unit (α := α)) crs unit
        | Gen.iso19111.model.Crs.DerivedProjected crs =>
          let mut derived := crs
          match derived.coordinate_system with
          | Gen.iso19111.model.CoordinateSystem.Cartesian cs =>
            let mut cs := cs
            cs := (Gen.iso19111.crs_ops.cartesian_with_unit (α := α)) cs unit
            derived := ({ derived with coordinate_system := Gen.iso19111.model.CoordinateSystem.Cartesian cs } : (Gen.iso19111.model.DerivedProjectedCRS α))
          | _ =>
            pure ()
          derived := ({ derived with identified := ({ derived.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.DerivedProjectedCRS α))
          return Gen.iso19111.model.Crs.DerivedProjected derived
        | Gen.iso19111.model.Crs.Compound crs =>
          let components := (Gen.iso19111.model.CompoundCRS.components' (α := α) crs).map (fun (component : (Gen.iso19111.model.Crs α)) => rec' component unit)
          let .ok created := (Gen.iso19111.model.CompoundCRS.create (α := α)) (Gen.iso19111.model.CompoundCRS.name (α := α) crs) components
            | return self
          let mut created := created
          created := ({ created with identified := ({ created.identified with deprecated := crs.identified.deprecated } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.CompoundCRS α))
          return Gen.iso19111.model.Crs.Compound created
        | Gen.iso19111.model.Crs.Bound crs =>
          let mut bound := crs
          bound := ({ bound with source := rec' crs.source unit } : (Gen.iso19111.model.BoundCRS α))
          return Gen.iso19111.model.Crs.Bound bound
        | _ =>
          return self
  | _ =>
    match t'1 with
    | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) =>
      if ((Int.ofNat crs.coordinate_system.axes.size) = (3 : Int)) then
        return Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.crs_ops.geographic_linear_unit (α := α)) crs unit)
      else
        match t'1 with
        | Gen.iso19111.model.Crs.Vertical crs =>
          let mut vertical := crs
          let t'29 := Gen.iso19111.crs_ops.replace_linear_axis (α := α) vertical.coordinate_system.axis unit
          vertical := ({ vertical with coordinate_system := ({ vertical.coordinate_system with axis := t'29 } : (Gen.iso19111.model.VerticalCS α)) } : (Gen.iso19111.model.VerticalCRS α))
          vertical := ({ vertical with identified := ({ vertical.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.VerticalCRS α))
          return Gen.iso19111.model.Crs.Vertical vertical
        | Gen.iso19111.model.Crs.Engineering crs =>
          return (Gen.iso19111.crs_ops.engineering_linear_unit (α := α)) crs unit
        | Gen.iso19111.model.Crs.DerivedProjected crs =>
          let mut derived := crs
          match derived.coordinate_system with
          | Gen.iso19111.model.CoordinateSystem.Cartesian cs =>
            let mut cs := cs
            cs := (Gen.iso19111.crs_ops.cartesian_with_unit (α := α)) cs unit
            derived := ({ derived with coordinate_system := Gen.iso19111.model.CoordinateSystem.Cartesian cs } : (Gen.iso19111.model.DerivedProjectedCRS α))
          | _ =>
            pure ()
          derived := ({ derived with identified := ({ derived.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.DerivedProjectedCRS α))
          return Gen.iso19111.model.Crs.DerivedProjected derived
        | Gen.iso19111.model.Crs.Compound crs =>
          let components := (Gen.iso19111.model.CompoundCRS.components' (α := α) crs).map (fun (component : (Gen.iso19111.model.Crs α)) => rec' component unit)
          let .ok created := (Gen.iso19111.model.CompoundCRS.create (α := α)) (Gen.iso19111.model.CompoundCRS.name (α := α) crs) components
            | return self
          let mut created := created
          created := ({ created with identified := ({ created.identified with deprecated := crs.identified.deprecated } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.CompoundCRS α))
          return Gen.iso19111.model.Crs.Compound created
        | Gen.iso19111.model.Crs.Bound crs =>
          let mut bound := crs
          bound := ({ bound with source := rec' crs.source unit } : (Gen.iso19111.model.BoundCRS α))
          return Gen.iso19111.model.Crs.Bound bound
        | _ =>
          return self
    | _ =>
      match t'1 with
      | Gen.iso19111.model.Crs.Vertical crs =>
        let mut vertical := crs
        let t'39 := Gen.iso19111.crs_ops.replace_linear_axis (α := α) vertical.coordinate_system.axis unit
        vertical := ({ vertical with coordinate_system := ({ vertical.coordinate_system with axis := t'39 } : (Gen.iso19111.model.VerticalCS α)) } : (Gen.iso19111.model.VerticalCRS α))
        vertical := ({ vertical with identified := ({ vertical.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.VerticalCRS α))
        return Gen.iso19111.model.Crs.Vertical vertical
      | Gen.iso19111.model.Crs.Engineering crs =>
        return (Gen.iso19111.crs_ops.engineering_linear_unit (α := α)) crs unit
      | Gen.iso19111.model.Crs.DerivedProjected crs =>
        let mut derived := crs
        match derived.coordinate_system with
        | Gen.iso19111.model.CoordinateSystem.Cartesian cs =>
          let mut cs := cs
          cs := (Gen.iso19111.crs_ops.cartesian_with_unit (α := α)) cs unit
          derived := ({ derived with coordinate_system := Gen.iso19111.model.CoordinateSystem.Cartesian cs } : (Gen.iso19111.model.DerivedProjectedCRS α))
        | _ =>
          pure ()
        derived := ({ derived with identified := ({ derived.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.DerivedProjectedCRS α))
        return Gen.iso19111.model.Crs.DerivedProjected derived
      | Gen.iso19111.model.Crs.Compound crs =>
        let components := (Gen.iso19111.model.CompoundCRS.components' (α := α) crs).map (fun (component : (Gen.iso19111.model.Crs α)) => rec' component unit)
        let .ok created := (Gen.iso19111.model.CompoundCRS.create (α := α)) (Gen.iso19111.model.CompoundCRS.name (α := α) crs) components
          | return self
        let mut created := created
        created := ({ created with identified := ({ created.identified with deprecated := crs.identified.deprecated } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.CompoundCRS α))
        return Gen.iso19111.model.Crs.Compound created
      | Gen.iso19111.model.Crs.Bound crs =>
        let mut bound := crs
        bound := ({ bound with source := rec' crs.source unit } : (Gen.iso19111.model.BoundCRS α))
        return Gen.iso19111.model.Crs.Bound bound
      | _ =>
        return self

@[nospecialize] def Gen.iso19111.model.Crs.alter_cs_linear_unit.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.iso19111.model.Crs α)) (unit : (Gen.iso19111.model.UnitOfMeasure α)), (Gen.iso19111.model.Crs α) :=
  match n with
  | 0 => fun self unit => default
  | n + 1 => fun self unit => Gen.iso19111.model.Crs.alter_cs_linear_unit.once (α := α) (Gen.iso19111.model.Crs.alter_cs_linear_unit.deep (α := α) n) self unit

@[nospecialize] def Gen.iso19111.model.Crs.alter_cs_linear_unit {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.model.Crs.alter_cs_linear_unit.once (α := α) (Gen.iso19111.model.Crs.alter_cs_linear_unit.deep (α := α) Rs.loopFuel) self unit

@[nospecialize] def Gen.iso19111.model.Crs.alter_geodetic_crs.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.iso19111.model.Crs α)) (new_geodetic : (Gen.iso19111.model.GeodeticCRS α)), (Gen.iso19111.model.Crs α)) (self : (Gen.iso19111.model.Crs α)) (new_geodetic : (Gen.iso19111.model.GeodeticCRS α)) : (Gen.iso19111.model.Crs α) := Id.run do
  match self with
  | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic _ =>
    return Gen.iso19111.model.Crs.from_GeodeticCRS (α := α) new_geodetic
  | Gen.iso19111.model.Crs.Projected crs =>
    let mut projected := crs
    projected := ({ projected with base := new_geodetic } : (Gen.iso19111.model.ProjectedCRS α))
    projected := ({ projected with identified := ({ projected.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ProjectedCRS α))
    return Gen.iso19111.model.Crs.Projected projected
  | Gen.iso19111.model.Crs.DerivedProjected crs =>
    let base := rec' (Gen.iso19111.model.Crs.Projected crs.base) new_geodetic
    let Gen.iso19111.model.Crs.Projected base'4 := base
      | return self
    let mut derived := crs
    derived := ({ derived with base := base'4 } : (Gen.iso19111.model.DerivedProjectedCRS α))
    derived := ({ derived with identified := ({ derived.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.DerivedProjectedCRS α))
    return Gen.iso19111.model.Crs.DerivedProjected derived
  | Gen.iso19111.model.Crs.Compound crs =>
    let components := (Gen.iso19111.model.CompoundCRS.components' (α := α) crs).map (fun (component : (Gen.iso19111.model.Crs α)) => rec' component new_geodetic)
    let .ok created := (Gen.iso19111.model.CompoundCRS.create (α := α)) (Gen.iso19111.model.CompoundCRS.name (α := α) crs) components
      | return self
    let mut created := created
    created := ({ created with identified := ({ created.identified with deprecated := crs.identified.deprecated } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.CompoundCRS α))
    return Gen.iso19111.model.Crs.Compound created
  | _ =>
    return self

@[nospecialize] def Gen.iso19111.model.Crs.alter_geodetic_crs.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.iso19111.model.Crs α)) (new_geodetic : (Gen.iso19111.model.GeodeticCRS α)), (Gen.iso19111.model.Crs α) :=
  match n with
  | 0 => fun self new_geodetic => default
  | n + 1 => fun self new_geodetic => Gen.iso19111.model.Crs.alter_geodetic_crs.once (α := α) (Gen.iso19111.model.Crs.alter_geodetic_crs.deep (α := α) n) self new_geodetic

@[nospecialize] def Gen.iso19111.model.Crs.alter_geodetic_crs {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (new_geodetic : (Gen.iso19111.model.GeodeticCRS α)) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.model.Crs.alter_geodetic_crs.once (α := α) (Gen.iso19111.model.Crs.alter_geodetic_crs.deep (α := α) Rs.loopFuel) self new_geodetic

@[nospecialize] def Gen.iso19111.model.Datum.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.Datum α)) (other : (Gen.iso19111.model.Datum α)) : Bool :=
  (Gen.iso19111.equiv.datum_equivalent (α := α)) self other

@[nospecialize] def Gen.iso19111.model.DerivedProjectedCRS.normalize_for_visualization {α : Type} [Num α] (self : (Gen.iso19111.model.DerivedProjectedCRS α)) : (Gen.iso19111.model.DerivedProjectedCRS α) :=
  (let t'1 := Gen.iso19111.model.DerivedProjectedCRS.coordinate_system' (α := α) self; match t'1 with | Gen.iso19111.model.CoordinateSystem.Cartesian cs => (if (((Gen.iso19111.normalize.axes_are_switched (α := α)) (Gen.iso19111.model.CartesianCS.axes' (α := α) cs)) = true) then ((Gen.iso19111.normalize.reversed_derived_projected (α := α)) self) else (match t'1 with | _ => self)) | _ => (match t'1 with | _ => self))

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.class' {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) : Int :=
  (Gen.iso19111.factory.geodetic_class (α := α)) self

@[nospecialize] def Gen.iso19111.model.GeodeticCRS.export_to_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticCRS α)) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.model.GeodeticCRS.export_with (α := α) self (default : (Gen.iso19111.projstring.ProjExtras α))

@[nospecialize] def Gen.iso19111.model.GeodeticReferenceFrame.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.GeodeticReferenceFrame α)) (other : (Gen.iso19111.model.GeodeticReferenceFrame α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  (Gen.iso19111.equiv.frame_equivalent_by (α := α)) self other criterion

@[nospecialize] def Gen.iso19111.model.GeographicCRS.export_to_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) : String :=
  (Gen.iso19111.projstring.geographic_proj (α := α)) self (default : (Gen.iso19111.projstring.ProjExtras α))

@[nospecialize] def Gen.iso19111.model.GeographicCRS.is_equivalent_to_geographic {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) (other : (Option (Gen.iso19111.model.GeographicCRS α))) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  (Option.map (fun (other'1 : (Gen.iso19111.model.GeographicCRS α)) => Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) self other'1 criterion) other).getD false

@[nospecialize] def Gen.iso19111.model.GeographicCRS.normalize_for_visualization {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) : (Gen.iso19111.model.GeographicCRS α) :=
  if ((Gen.iso19111.normalize.axes_are_switched (α := α)) (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) self))) = true then ((Gen.iso19111.normalize.reversed_geographic (α := α)) self) else self

@[nospecialize] def Gen.iso19111.model.OperationParameter.create_from_properties {α : Type} [Num α] (properties : Gen.iso19111.property.PropertyMap) : (Except Gen.iso19111.property.InvalidValueTypeError (Gen.iso19111.model.OperationParameter α)) := do
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) ""
  let t'2 ← Gen.iso19111.property.set_identified_properties (α := α) identified properties
  identified := t'2
  return ({ identified := identified } : (Gen.iso19111.model.OperationParameter α))

@[nospecialize] def Gen.iso19111.model.PrimeMeridian.export_to_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.PrimeMeridian α)) : String :=
  ((Gen.iso19111.projstring.prime_meridian_proj (α := α)) self).getD "+proj=noop"

@[nospecialize] def Gen.iso19111.model.PrimeMeridian.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.PrimeMeridian α)) (other : (Gen.iso19111.model.PrimeMeridian α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool :=
  (Gen.iso19111.equiv.meridian_equivalent_criterion (α := α)) self other criterion

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.normalize_for_visualization {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) : (Gen.iso19111.model.ProjectedCRS α) :=
  if ((Gen.iso19111.normalize.axes_are_switched (α := α)) (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) self))) = true then ((Gen.iso19111.normalize.reversed_projected (α := α)) self) else self

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.promote_to_3d_on {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) (base : (Gen.iso19111.model.GeographicCRS α)) : (Gen.iso19111.model.ProjectedCRS α) :=
  Gen.iso19111.model.ProjectedCRS.promote_with_base (α := α) self (Gen.iso19111.model.GeodeticCRS.Geographic base)

@[nospecialize] def Gen.iso19111.model.Transformation.create {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (interpolation : (Option (Gen.iso19111.model.Crs α))) (method_name : String) (parameters : (Array (Gen.iso19111.model.OperationParameter α))) (values : (Array (Gen.iso19111.model.ParameterValue α))) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) :=
  (Gen.iso19111.model.Transformation.create_shared (α := α)) props source target (Option.map (fun x => x) interpolation) method_name parameters values accuracy

@[nospecialize] def Gen.iso19111.model.Transformation.create_identified {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (interpolation : (Option (Gen.iso19111.model.Crs α))) (method_name : String) (method_code_space : String) (method_code : String) (specs : (Array (Gen.iso19111.ctor.ParameterSpec α))) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let (parameters, values) := (Gen.iso19111.ctor.parameters_of (α := α)) specs
  let t'1 ← (Gen.iso19111.model.Transformation.create (α := α)) props source target interpolation method_name parameters values accuracy
  let mut transformation := t'1
  let (t'3, t'4) := Gen.iso19111.ctor.identify (α := α) transformation.parameters transformation.method specs method_code_space method_code
  transformation := ({ transformation with parameters := t'3 } : (Gen.iso19111.model.Transformation α))
  transformation := ({ transformation with method := t'4 } : (Gen.iso19111.model.Transformation α))
  return transformation

@[nospecialize] def Gen.iso19111.model.Transformation.create_with_operation_method {α : Type} [Num α] (props : Gen.iso19111.buildop.OpProps) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (interpolation : (Option (Gen.iso19111.model.Crs α))) (method : (Gen.iso19111.model.OperationMethod α)) (values : (Array (Gen.iso19111.model.ParameterValue α))) (accuracy : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let t'1 ← (Gen.iso19111.model.Transformation.create (α := α)) props source target interpolation method.name method.parameters values accuracy
  let mut transformation := t'1
  transformation := ({ transformation with method := method } : (Gen.iso19111.model.Transformation α))
  return transformation

@[nospecialize] def Gen.iso19111.model.Transformation.validate_parameters {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Array String) :=
  (Gen.iso19111.buildop.validate_method_parameters (α := α)) self.method self.parameters

@[nospecialize] def Gen.iso19111.model.VerticalReferenceFrame.is_equivalent_to_datum {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalReferenceFrame α)) (other : (Gen.iso19111.model.Datum α)) : Bool :=
  match other with | Gen.iso19111.model.Datum.Vertical datum => (if (((Gen.iso19111.equiv.vertical_equivalent (α := α)) self datum Gen.iso19111.equiv.Equivalence.Strict) = true) then true else (match other with | _ => false)) | _ => (match other with | _ => false)

end ProjModel

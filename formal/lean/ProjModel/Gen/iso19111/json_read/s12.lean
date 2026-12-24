-- Written by formal/extract from src/iso19111/json_read.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs_text
import ProjModel.Gen.iso19111.buildop.s11
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json_read.s00
import ProjModel.Gen.iso19111.json_read.s01
import ProjModel.Gen.iso19111.json_read.s02
import ProjModel.Gen.iso19111.json_read.s04
import ProjModel.Gen.iso19111.json_read.s05
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.niche.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

mutual

partial def Gen.iso19111.json_read.Reader.build_bound_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.BoundCRS α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "source_crs"
  let (t'2, t'3) ← Gen.iso19111.json_read.Reader.build_crs (α := α) self (Gen.crs_text.Value.Object t'1)
  self := t'3
  let source := t'2
  let t'4 ← (Gen.iso19111.json_read.get_object (α := α)) object "target_crs"
  let (t'5, t'6) ← Gen.iso19111.json_read.Reader.build_crs (α := α) self (Gen.crs_text.Value.Object t'4)
  self := t'6
  let target := t'5
  let t'7 ← (Gen.iso19111.json_read.get_object (α := α)) object "transformation"
  let transformation := t'7
  let t'8 ← (Gen.iso19111.json_read.get_object (α := α)) transformation "method"
  let method := t'8
  let mut parameters : (Array (Gen.iso19111.model.Parameter α)) := #[]
  let t'9 ← (Gen.iso19111.json_read.get_array (α := α)) transformation "parameters"
  for parameter in t'9 do
    let Gen.crs_text.Value.Object parameter'11 := parameter
      | let t'10 ← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for a \"parameters\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.BoundCRS α)))
        return (t'10, self)
    let t'13 ← Gen.iso19111.json_read.Reader.build_parameter (α := α) self parameter'11
    parameters := parameters.push t'13
  let mut t'14 : (Option (Gen.iso19111.model.Crs α)) := default
  if ((Gen.iso19111.json_read.contains (α := α)) transformation "source_crs") = true then
    let t'15 ← (Gen.iso19111.json_read.get_object (α := α)) transformation "source_crs"
    let object'16 := t'15
    let (t'17, t'18) ← Gen.iso19111.json_read.Reader.build_crs (α := α) self (Gen.crs_text.Value.Object object'16)
    self := t'18
    t'14 := some t'17
  else
    t'14 := none
  let operation_source := t'14
  let t'19 ← Gen.iso19111.json_read.Reader.properties (α := α) self transformation false
  let identified := t'19
  let t'20 ← Gen.iso19111.json_read.Reader.properties (α := α) self method false
  let method_properties := t'20
  let (code_space, code) := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')) (Rs.getO method_properties.identifiers 0)).getD default
  let mut conversion := (Gen.iso19111.model.Conversion.create_with_method (α := α)) method_properties.name code_space code parameters
  conversion := ({ conversion with identified := identified } : (Gen.iso19111.model.Conversion α))
  let operation := Gen.iso19111.model.CoordinateOperation.Transformation ({ identified := conversion.identified, method := conversion.method, parameters := conversion.parameters, source := operation_source, target := none, interpolation := none, accuracy := none, accuracy_text := none, version := none, point_motion := false, forward := none, ballpark := false, source_epoch := none, target_epoch := none, inverted := false } : (Gen.iso19111.model.Transformation α))
  let mut bound := (Gen.iso19111.model.BoundCRS.create (α := α)) source target operation
  let t'21 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  bound := ({ bound with identified := t'21 } : (Gen.iso19111.model.BoundCRS α))
  return (bound, self)

partial def Gen.iso19111.json_read.Reader.build_compound_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.CompoundCRS α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let mut components : (Array (Gen.iso19111.model.Crs α)) := #[]
  let t'1 ← (Gen.iso19111.json_read.get_array (α := α)) object "components"
  for component in t'1 do
    if ¬ ((match component with | Gen.crs_text.Value.Object _ => true | _ => false) = true) then
      let t'2 ← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for a \"components\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CompoundCRS α)))
      return (t'2, self)
    let (t'3, t'4) ← Gen.iso19111.json_read.Reader.build_crs (α := α) self component
    self := t'4
    components := components.push t'3
  let t'5 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'5
  let t'6 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) identified.name components
  let mut crs := t'6
  crs := ({ crs with identified := identified } : (Gen.iso19111.model.CompoundCRS α))
  return (crs, self)

partial def Gen.iso19111.json_read.Reader.build_concatenated {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.ConcatenatedOperation α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "source_crs"
  let (t'2, t'3) ← Gen.iso19111.json_read.Reader.build_crs (α := α) self (Gen.crs_text.Value.Object t'1)
  self := t'3
  let source := t'2
  let t'4 ← (Gen.iso19111.json_read.get_object (α := α)) object "target_crs"
  let (t'5, t'6) ← Gen.iso19111.json_read.Reader.build_crs (α := α) self (Gen.crs_text.Value.Object t'4)
  self := t'6
  let target := t'5
  let mut steps : (Array (Gen.iso19111.model.ConcatenatedStep α)) := #[]
  let t'7 ← (Gen.iso19111.json_read.get_array (α := α)) object "steps"
  for step in t'7 do
    let Gen.crs_text.Value.Object step'9 := step
      | let t'8 ← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for a \"steps\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ConcatenatedOperation α)))
        return (t'8, self)
    let mut t'11 : (Gen.iso19111.model.CoordinateOperation α) := default
    let (t'12, t'13) ← Gen.iso19111.json_read.Reader.create (α := α) self (Gen.crs_text.Value.Object step'9)
    self := t'13
    match t'12 with
    | Gen.iso19111.json_read.JsonObject.Conversion conversion =>
      t'11 := Gen.iso19111.model.CoordinateOperation.Conversion conversion
    | Gen.iso19111.json_read.JsonObject.Transformation transformation =>
      t'11 := Gen.iso19111.model.CoordinateOperation.Transformation transformation
    | Gen.iso19111.json_read.JsonObject.Concatenated operation =>
      t'11 := Gen.iso19111.model.CoordinateOperation.Concatenated operation
    | _ =>
      let t'14 ← ((Gen.iso19111.json_read.invalid (α := α)) "Invalid content in a \"steps\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ConcatenatedOperation α)))
      return (t'14, self)
    let operation := t'11
    steps := steps.push ({ operation := operation, reverse := false } : (Gen.iso19111.model.ConcatenatedStep α))
  if (Int.ofNat steps.size) < (2 : Int) then
    let t'15 ← ((Gen.iso19111.json_read.invalid (α := α)) "a concatenated operation needs at least two steps" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ConcatenatedOperation α)))
    return (t'15, self)
  let t'16 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'16
  let t'17 ← (Gen.iso19111.json_read.accuracy_of (α := α)) object
  let (accuracy, accuracy_text) := t'17
  let interpolation := (Gen.iso19111.buildop.concatenation_interpolation_of_steps (α := α)) steps
  return (({ identified := identified, steps := steps, source := some source, target := some target, accuracy := accuracy, accuracy_text := accuracy_text, version := none, computed_name := false, source_epoch := none, target_epoch := none, proj_based := none, interpolation := interpolation } : (Gen.iso19111.model.ConcatenatedOperation α)), self)

partial def Gen.iso19111.json_read.Reader.build_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (value : (Gen.crs_text.Value α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Crs α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.json_read.Reader.create (α := α) self value
  self := t'2
  match t'1 with
  | Gen.iso19111.json_read.JsonObject.Crs crs =>
    return (crs, self)
  | _ =>
    let t'3 ← ((Gen.iso19111.json_read.invalid (α := α)) "Object is not a CRS" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)))
    return (t'3, self)

partial def Gen.iso19111.json_read.Reader.build_derived_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.niche.DerivedCRS α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "base_crs"
  let (t'2, t'3) ← Gen.iso19111.json_read.Reader.build_crs (α := α) self (Gen.crs_text.Value.Object t'1)
  self := t'3
  let base := t'2
  let t'4 ← (Gen.iso19111.json_read.get_object (α := α)) object "coordinate_system"
  let t'5 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'4
  let coordinate_system := t'5
  let t'6 ← (Gen.iso19111.json_read.get_object (α := α)) object "conversion"
  let t'7 ← Gen.iso19111.json_read.Reader.build_conversion (α := α) self t'6
  let conversion := t'7
  let t'8 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'8
  let t'9 ← (Gen.iso19111.niche.DerivedCRS.create (α := α)) identified.name base conversion coordinate_system
  let mut crs := t'9
  crs := ({ crs with identified := identified } : (Gen.iso19111.niche.DerivedCRS α))
  return (crs, self)

partial def Gen.iso19111.json_read.Reader.build_derived_projected_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.DerivedProjectedCRS α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "base_crs"
  let base_object := t'1
  let t'2 ← (Gen.iso19111.json_read.get_string (α := α)) base_object "type"
  if t'2 ≠ "ProjectedCRS" then
    let t'3 ← ((Gen.iso19111.json_read.invalid (α := α)) "base_crs of a DerivedProjectedCRS is not a ProjectedCRS" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α)))
    return (t'3, self)
  let (t'4, t'5) ← Gen.iso19111.json_read.Reader.build_projected_crs (α := α) self base_object
  self := t'5
  let base := t'4
  let t'6 ← (Gen.iso19111.json_read.get_object (α := α)) object "coordinate_system"
  let t'7 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'6
  let coordinate_system := t'7
  let t'8 ← (Gen.iso19111.json_read.get_object (α := α)) object "conversion"
  let t'9 ← Gen.iso19111.json_read.Reader.build_conversion (α := α) self t'8
  let conversion := t'9
  let t'10 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'10
  let mut crs := (Gen.iso19111.model.DerivedProjectedCRS.create (α := α)) identified.name base conversion coordinate_system
  crs := ({ crs with identified := identified } : (Gen.iso19111.model.DerivedProjectedCRS α))
  return (crs, self)

partial def Gen.iso19111.json_read.Reader.build_geodetic_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.GeodeticCRS α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.json_read.Reader.build_geodetic_datum_or_ensemble (α := α) self object
  self := t'2
  let (datum, ensemble) := t'1
  let t'3 ← (Gen.iso19111.json_read.get_object (α := α)) object "coordinate_system"
  let t'4 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'3
  let cs := t'4
  let t'5 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'5
  match cs with
  | Gen.iso19111.model.CoordinateSystem.Cartesian cartesian =>
    if (Int.ofNat (Gen.iso19111.model.CartesianCS.axes' (α := α) cartesian).size) ≠ (3 : Int) then
      let t'7 ← ((Gen.iso19111.json_read.invalid (α := α)) "Cartesian CS for a GeodeticCRS should have 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)))
      return (t'7, self)
  | Gen.iso19111.model.CoordinateSystem.Spherical _ =>
    pure ()
  | _ =>
    let t'10 ← ((Gen.iso19111.json_read.invalid (α := α)) "expected a Cartesian or spherical CS" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)))
    return (t'10, self)
  let t'11 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.iso19111.model.FactoryError.Invalid ("buildGeodeticCRS: " ++ ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD ""))) ((Gen.iso19111.model.GeodeticCRS.create (α := α)) identified.name datum ensemble cs)
  let mut crs := t'11
  let t'13 := Gen.iso19111.json_read.set_geodetic_identified (α := α) crs identified
  crs := t'13
  return (crs, self)

partial def Gen.iso19111.json_read.Reader.build_geodetic_datum_or_ensemble {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α))) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  if ((Gen.iso19111.json_read.contains (α := α)) object "datum") = true then
    let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "datum"
    let datum := t'1
    if ((Gen.iso19111.json_read.contains (α := α)) object "deformation_models") = true then
      let t'2 ← (Gen.iso19111.json_read.get_array (α := α)) object "deformation_models"
      match Rs.getO t'2 0 with
      | some (Gen.crs_text.Value.Object first) =>
        let t'3 ← (Gen.iso19111.json_read.get_string (α := α)) first "name"
        self := ({ self with deformation_model := some t'3 } : (Gen.iso19111.json_read.Reader α))
      | _ =>
        pure ()
    let (t'4, t'5) ← Gen.iso19111.json_read.Reader.create (α := α) self (Gen.crs_text.Value.Object datum)
    self := t'5
    let built := t'4
    self := ({ self with deformation_model := none } : (Gen.iso19111.json_read.Reader α))
    match built with
    | Gen.iso19111.json_read.JsonObject.GeodeticReferenceFrame frame =>
      return ((some frame, none), self)
    | _ =>
      let t'8 ← ((Gen.iso19111.json_read.invalid (α := α)) "datum of wrong type" : (Except Gen.iso19111.model.FactoryError ((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α)))))
      return (t'8, self)
  else
    let t'9 ← (Gen.iso19111.json_read.get_object (α := α)) object "datum_ensemble"
    let t'10 ← Gen.iso19111.json_read.Reader.build_ensemble (α := α) self t'9
    return ((none, some t'10), self)

partial def Gen.iso19111.json_read.Reader.build_geographic_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.GeographicCRS α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.json_read.Reader.build_geodetic_datum_or_ensemble (α := α) self object
  self := t'2
  let (datum, ensemble) := t'1
  let t'3 ← (Gen.iso19111.json_read.get_object (α := α)) object "coordinate_system"
  let t'4 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'3
  let Gen.iso19111.model.CoordinateSystem.Ellipsoidal coordinate_system := t'4
    | let t'5 ← ((Gen.iso19111.json_read.invalid (α := α)) "expected an ellipsoidal CS" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeographicCRS α)))
      return (t'5, self)
  let t'6 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'6
  let t'7 ← (Gen.iso19111.model.GeographicCRS.create (α := α)) identified.name datum ensemble coordinate_system
  let mut crs := t'7
  crs := ({ crs with identified := identified } : (Gen.iso19111.model.GeographicCRS α))
  return (crs, self)

partial def Gen.iso19111.json_read.Reader.build_geoid_model {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.GeoidModel α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let t'1 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'1
  let mut t'2 : (Option (Gen.iso19111.model.Crs α)) := default
  if ((Gen.iso19111.json_read.contains (α := α)) object "interpolation_crs") = true then
    let t'3 ← (Gen.iso19111.json_read.get_object (α := α)) object "interpolation_crs"
    let crs := t'3
    let (t'4, t'5) ← Gen.iso19111.json_read.Reader.build_crs (α := α) self (Gen.crs_text.Value.Object crs)
    self := t'5
    t'2 := some t'4
  else
    t'2 := none
  let interpolation_crs := t'2
  return (({ name := identified.name, identifiers := identified.identifiers, interpolation_crs := interpolation_crs, accuracy := none } : (Gen.iso19111.model.GeoidModel α)), self)

partial def Gen.iso19111.json_read.Reader.build_projected_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.ProjectedCRS α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "base_crs"
  let base := t'1
  let t'2 ← (Gen.iso19111.json_read.get_object (α := α)) base "coordinate_system"
  let t'3 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'2
  let base_cs := t'3
  let mut t'4 : (Gen.iso19111.model.GeodeticCRS α) := default
  if (match base_cs with | Gen.iso19111.model.CoordinateSystem.Ellipsoidal _ => true | _ => false) = true then
    let (t'5, t'6) ← Gen.iso19111.json_read.Reader.build_geographic_crs (α := α) self base
    self := t'6
    t'4 := Gen.iso19111.model.GeodeticCRS.Geographic t'5
  else
    let (t'7, t'8) ← Gen.iso19111.json_read.Reader.build_geodetic_crs (α := α) self base
    self := t'8
    t'4 := t'7
  let base_crs := t'4
  let t'9 ← (Gen.iso19111.json_read.get_object (α := α)) object "coordinate_system"
  let t'10 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'9
  let Gen.iso19111.model.CoordinateSystem.Cartesian cartesian := t'10
    | let t'11 ← ((Gen.iso19111.json_read.invalid (α := α)) "expected a Cartesian CS" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)))
      return (t'11, self)
  let t'12 ← (Gen.iso19111.json_read.get_object (α := α)) object "conversion"
  let t'13 ← Gen.iso19111.json_read.Reader.build_conversion (α := α) self t'12
  let conversion := t'13
  let t'14 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'14
  let mut crs := (Gen.iso19111.model.ProjectedCRS.create (α := α)) identified.name base_crs conversion cartesian
  crs := ({ crs with identified := identified } : (Gen.iso19111.model.ProjectedCRS α))
  return (crs, self)

partial def Gen.iso19111.json_read.Reader.build_transformation {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) (motion : Gen.iso19111.json_read.Motion) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Transformation α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let point_motion := decide (motion = Gen.iso19111.json_read.Motion.Point)
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "source_crs"
  let (t'2, t'3) ← Gen.iso19111.json_read.Reader.build_crs (α := α) self (Gen.crs_text.Value.Object t'1)
  self := t'3
  let source := t'2
  let mut t'4 : (Option (Gen.iso19111.model.Crs α)) := default
  if point_motion = true then
    t'4 := none
  else
    let t'5 ← (Gen.iso19111.json_read.get_object (α := α)) object "target_crs"
    let (t'6, t'7) ← Gen.iso19111.json_read.Reader.build_crs (α := α) self (Gen.crs_text.Value.Object t'5)
    self := t'7
    t'4 := some t'6
  let target := t'4
  let mut t'8 : (Option (Gen.iso19111.model.Crs α)) := default
  if (¬ (point_motion = true)) ∧ (((Gen.iso19111.json_read.contains (α := α)) object "interpolation_crs") = true) then
    let t'9 ← (Gen.iso19111.json_read.get_object (α := α)) object "interpolation_crs"
    let (t'10, t'11) ← Gen.iso19111.json_read.Reader.build_crs (α := α) self (Gen.crs_text.Value.Object t'9)
    self := t'11
    t'8 := some t'10
  else
    t'8 := none
  let interpolation := t'8
  let t'12 ← (Gen.iso19111.json_read.get_object (α := α)) object "method"
  let method := t'12
  let mut parameters : (Array (Gen.iso19111.model.Parameter α)) := #[]
  let t'13 ← (Gen.iso19111.json_read.get_array (α := α)) object "parameters"
  for parameter in t'13 do
    let Gen.crs_text.Value.Object parameter'15 := parameter
      | let t'14 ← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for a \"parameters\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)))
        return (t'14, self)
    let t'17 ← Gen.iso19111.json_read.Reader.build_parameter (α := α) self parameter'15
    parameters := parameters.push t'17
  let t'18 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'18
  let t'19 ← Gen.iso19111.json_read.Reader.properties (α := α) self method false
  let method_properties := t'19
  let (code_space, code) := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')) (Rs.getO method_properties.identifiers 0)).getD default
  let mut conversion := (Gen.iso19111.model.Conversion.create_with_method (α := α)) method_properties.name code_space code parameters
  conversion := ({ conversion with identified := identified } : (Gen.iso19111.model.Conversion α))
  let t'20 ← (Gen.iso19111.json_read.accuracy_of (α := α)) object
  let (accuracy, accuracy_text) := t'20
  return (({ identified := conversion.identified, method := conversion.method, parameters := conversion.parameters, source := some source, target := target, interpolation := interpolation, accuracy := accuracy, accuracy_text := accuracy_text, version := none, point_motion := point_motion, forward := none, inverted := false, source_epoch := none, target_epoch := none, ballpark := false } : (Gen.iso19111.model.Transformation α)), self)

partial def Gen.iso19111.json_read.Reader.build_vertical_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.VerticalCRS α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let mut t'1 : ((Option (Gen.iso19111.model.VerticalReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α))) := default
  if ((Gen.iso19111.json_read.contains (α := α)) object "datum") = true then
    let t'2 ← (Gen.iso19111.json_read.get_object (α := α)) object "datum"
    let datum := t'2
    if ((Gen.iso19111.json_read.contains (α := α)) object "deformation_models") = true then
      let t'3 ← (Gen.iso19111.json_read.get_array (α := α)) object "deformation_models"
      match Rs.getO t'3 0 with
      | some (Gen.crs_text.Value.Object first) =>
        let t'4 ← (Gen.iso19111.json_read.get_string (α := α)) first "name"
        self := ({ self with deformation_model := some t'4 } : (Gen.iso19111.json_read.Reader α))
      | _ =>
        pure ()
    let (t'5, t'6) ← Gen.iso19111.json_read.Reader.create (α := α) self (Gen.crs_text.Value.Object datum)
    self := t'6
    let built := t'5
    match built with
    | Gen.iso19111.json_read.JsonObject.VerticalReferenceFrame frame =>
      t'1 := (some frame, none)
    | _ =>
      let t'9 ← ((Gen.iso19111.json_read.invalid (α := α)) "datum of wrong type" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.VerticalCRS α)))
      return (t'9, self)
  else
    let t'10 ← (Gen.iso19111.json_read.get_object (α := α)) object "datum_ensemble"
    let t'11 ← Gen.iso19111.json_read.Reader.build_ensemble (α := α) self t'10
    t'1 := (none, some t'11)
  let (datum, ensemble) := t'1
  let t'12 ← (Gen.iso19111.json_read.get_object (α := α)) object "coordinate_system"
  let t'13 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'12
  let Gen.iso19111.model.CoordinateSystem.Vertical coordinate_system := t'13
    | let t'14 ← ((Gen.iso19111.json_read.invalid (α := α)) "expected a vertical CS" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.VerticalCRS α)))
      return (t'14, self)
  let mut geoid_models : (Array (Gen.iso19111.model.GeoidModel α)) := #[]
  if ((Gen.iso19111.json_read.contains (α := α)) object "geoid_model") = true then
    let t'15 ← (Gen.iso19111.json_read.get_object (α := α)) object "geoid_model"
    let (t'16, t'17) ← Gen.iso19111.json_read.Reader.build_geoid_model (α := α) self t'15
    self := t'17
    geoid_models := geoid_models.push t'16
  else
    if ((Gen.iso19111.json_read.contains (α := α)) object "geoid_models") = true then
      let t'18 ← (Gen.iso19111.json_read.get_array (α := α)) object "geoid_models"
      for model in t'18 do
        let Gen.crs_text.Value.Object model'20 := model
          | let t'19 ← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of \"geoid_models\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.VerticalCRS α)))
            return (t'19, self)
        let (t'22, t'23) ← Gen.iso19111.json_read.Reader.build_geoid_model (α := α) self model'20
        self := t'23
        geoid_models := geoid_models.push t'22
  let t'24 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'24
  return (({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system, geoid_models := geoid_models } : (Gen.iso19111.model.VerticalCRS α)), self)

partial def Gen.iso19111.json_read.Reader.create {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (value : (Gen.crs_text.Value α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.json_read.JsonObject α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let Gen.crs_text.Value.Object object := value
    | let t'1 ← ((Gen.iso19111.json_read.invalid (α := α)) "JSON object expected" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json_read.JsonObject α)))
      return (t'1, self)
  let t'3 ← (Gen.iso19111.json_read.get_string (α := α)) object "type"
  let kind := t'3
  let mut t'4 : (Gen.iso19111.json_read.JsonObject α) := default
  match kind with
  | "GeographicCRS" =>
    let (t'6, t'7) ← Gen.iso19111.json_read.Reader.build_geographic_crs (α := α) self object
    self := t'7
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.Geographic t'6)
  | "GeodeticCRS" =>
    let (t'9, t'10) ← Gen.iso19111.json_read.Reader.build_geodetic_crs (α := α) self object
    self := t'10
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.Geodetic t'9)
  | "ProjectedCRS" =>
    let (t'12, t'13) ← Gen.iso19111.json_read.Reader.build_projected_crs (α := α) self object
    self := t'13
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.Projected t'12)
  | "DerivedGeographicCRS" =>
    let (t'15, t'16) ← Gen.iso19111.json_read.Reader.build_derived_crs (α := α) self object
    self := t'16
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.Derived t'15)
  | "DerivedProjectedCRS" =>
    let (t'18, t'19) ← Gen.iso19111.json_read.Reader.build_derived_projected_crs (α := α) self object
    self := t'19
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.DerivedProjected t'18)
  | "VerticalCRS" =>
    let (t'21, t'22) ← Gen.iso19111.json_read.Reader.build_vertical_crs (α := α) self object
    self := t'22
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.Vertical t'21)
  | "CompoundCRS" =>
    let (t'24, t'25) ← Gen.iso19111.json_read.Reader.build_compound_crs (α := α) self object
    self := t'25
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.Compound t'24)
  | "BoundCRS" =>
    let (t'27, t'28) ← Gen.iso19111.json_read.Reader.build_bound_crs (α := α) self object
    self := t'28
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.Bound t'27)
  | "DatumEnsemble" =>
    let t'30 ← Gen.iso19111.json_read.Reader.build_ensemble (α := α) self object
    t'4 := Gen.iso19111.json_read.JsonObject.DatumEnsemble t'30
  | "GeodeticReferenceFrame" =>
    let t'32 ← Gen.iso19111.json_read.Reader.build_geodetic_frame (α := α) self object false
    t'4 := Gen.iso19111.json_read.JsonObject.GeodeticReferenceFrame t'32
  | "DynamicGeodeticReferenceFrame" =>
    let t'34 ← Gen.iso19111.json_read.Reader.build_geodetic_frame (α := α) self object true
    t'4 := Gen.iso19111.json_read.JsonObject.GeodeticReferenceFrame t'34
  | "VerticalReferenceFrame" =>
    let t'36 ← Gen.iso19111.json_read.Reader.build_vertical_frame (α := α) self object false
    t'4 := Gen.iso19111.json_read.JsonObject.VerticalReferenceFrame t'36
  | "DynamicVerticalReferenceFrame" =>
    let t'38 ← Gen.iso19111.json_read.Reader.build_vertical_frame (α := α) self object true
    t'4 := Gen.iso19111.json_read.JsonObject.VerticalReferenceFrame t'38
  | "Ellipsoid" =>
    let t'40 ← Gen.iso19111.json_read.Reader.build_ellipsoid (α := α) self object
    t'4 := Gen.iso19111.json_read.JsonObject.Ellipsoid t'40
  | "PrimeMeridian" =>
    let t'42 ← Gen.iso19111.json_read.Reader.build_prime_meridian (α := α) self object
    t'4 := Gen.iso19111.json_read.JsonObject.PrimeMeridian t'42
  | "Axis" =>
    let t'44 ← Gen.iso19111.json_read.Reader.build_axis (α := α) self object
    t'4 := Gen.iso19111.json_read.JsonObject.Axis t'44
  | "Conversion" =>
    let t'46 ← Gen.iso19111.json_read.Reader.build_conversion (α := α) self object
    t'4 := Gen.iso19111.json_read.JsonObject.Conversion t'46
  | "Transformation" =>
    let (t'48, t'49) ← Gen.iso19111.json_read.Reader.build_transformation (α := α) self object Gen.iso19111.json_read.Motion.Stationary
    self := t'49
    t'4 := Gen.iso19111.json_read.JsonObject.Transformation t'48
  | "PointMotionOperation" =>
    let (t'51, t'52) ← Gen.iso19111.json_read.Reader.build_transformation (α := α) self object Gen.iso19111.json_read.Motion.Point
    self := t'52
    t'4 := Gen.iso19111.json_read.JsonObject.Transformation t'51
  | "ConcatenatedOperation" =>
    let (t'54, t'55) ← Gen.iso19111.json_read.Reader.build_concatenated (α := α) self object
    self := t'55
    t'4 := Gen.iso19111.json_read.JsonObject.Concatenated t'54
  | _ =>
    let t'57 ← ((Gen.iso19111.json_read.invalid (α := α)) "Unsupported value of \"type\"" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json_read.JsonObject α)))
    return (t'57, self)
  return (t'4, self)

end

def Gen.iso19111.json_read.read_crs_value {α : Type} [Num α] (value : (Gen.crs_text.Value α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (Gen.iso19111.model.Crs α)) := Id.run do
  let mut reader := ({ db := some db, deformation_model := none } : (Gen.iso19111.json_read.Reader α))
  let t'3 := Gen.iso19111.json_read.Reader.create (α := α) reader value
  match t'3 with
  | .ok (t'1, t'2) =>
    reader := t'2
  | .error _ => pure ()
  match Except.map (fun x => x.1) t'3 with
  | .ok (Gen.iso19111.json_read.JsonObject.Crs crs) =>
    return some crs
  | _ =>
    return none

def Gen.iso19111.json_read.create_object_from_json {α : Type} [Num α] (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json_read.JsonObject α)) := do
  let t'1 ← Except.mapError (fun (error : String) => Gen.iso19111.model.FactoryError.Invalid ("PROJJSON: " ++ error)) ((Gen.crs_text.parse_json (α := α)) text)
  let value := t'1
  let mut reader := ({ db := db, deformation_model := none } : (Gen.iso19111.json_read.Reader α))
  let t'4 := Gen.iso19111.json_read.Reader.create (α := α) reader value
  match t'4 with
  | .ok (t'2, t'3) =>
    reader := t'3
  | .error _ => pure ()
  Except.map (fun x => x.1) t'4

end ProjModel

-- Written by formal/extract from src/iso19111/model.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound.s00
import ProjModel.Gen.iso19111.bound.s02
import ProjModel.Gen.iso19111.bound.s03
import ProjModel.Gen.iso19111.buildop.s01
import ProjModel.Gen.iso19111.buildop.s03
import ProjModel.Gen.iso19111.crs_ops.s00
import ProjModel.Gen.iso19111.crs_ops.s03
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.transform_export.s00
import ProjModel.Gen.iso19111.transform_export.s01
import ProjModel.Gen.iso19111.transform_export.s02
import ProjModel.Gen.iso19111.transform_export.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.model.OperationMethod.is_equivalent_to_with {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) (other : (Gen.iso19111.model.OperationMethod α)) (criterion : Gen.iso19111.equiv.Equivalence) : Bool := Id.run do
  if ¬ (((Gen.iso19111.buildop.identified_names_match (α := α)) self.name other.name criterion) = true) then
    return false
  if (Int.ofNat self.parameters.size) ≠ (Int.ofNat other.parameters.size) then
    return false
  if criterion = Gen.iso19111.equiv.Equivalence.Strict then
    return (self.parameters.zip other.parameters).all (fun ((left, right) : ((Gen.iso19111.model.OperationParameter α) × (Gen.iso19111.model.OperationParameter α))) => Gen.iso19111.model.OperationParameter.is_equivalent_to_with (α := α) left right criterion)
  return ((Gen.iso19111.buildop.each_parameter_is_in (α := α)) self.parameters other.parameters criterion) && ((Gen.iso19111.buildop.each_parameter_is_in (α := α)) other.parameters self.parameters criterion)

@[nospecialize] def Gen.iso19111.model.Transformation.approximate_inverse {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Option (Gen.iso19111.model.Transformation α)) := do
  if ¬ (self.inverted = true) then
    return (← none)
  let t'1 ← (Gen.iso19111.transform_export.helmert_kind (α := α)) self
  let kind := t'1
  if kind.params = Gen.iso19111.transform_export.HelmertParams.Three then
    return (← none)
  let mut approximate := self
  approximate := ({ approximate with inverted := false } : (Gen.iso19111.model.Transformation α))
  approximate := ({ approximate with version := none } : (Gen.iso19111.model.Transformation α))
  let mut exact' := true
  for t'3 in Rs.rangeI 0 (Int.ofNat approximate.parameters.size) do
    let t'6 := t'3
    let code := (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Rs.idx approximate.parameters t'6).code).toOption.getD (0 : Int)
    let some (to_si, unit) := (Gen.iso19111.transform_export.approximate_unit (α := α)) code
      | continue
    let value := (0.0 : α) - ((Gen.iso19111.transform_export.numeric (α := α)) self code to_si)
    exact' := exact' && ((!(decide (((8608 : Int) ≤ code ∧ code ≤ (8611 : Int)) ∨ ((1043 : Int) ≤ code ∧ code ≤ (1046 : Int))))) || (decide (Num.eq value (0.0 : α))))
    approximate := ({ approximate with parameters := Rs.setIdx approximate.parameters t'6 ({ (Rs.idx approximate.parameters t'6) with value := Gen.iso19111.model.ParameterValue.Measure ((Gen.iso19111.model.Measure.new (α := α)) value unit) } : (Gen.iso19111.model.Parameter α)) } : (Gen.iso19111.model.Transformation α))
  if ¬ (exact' = true) then
    approximate := ({ approximate with identified := ({ approximate.identified with name := approximate.identified.name ++ " (approx. inversion)" } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Transformation α))
  some approximate

@[nospecialize] def Gen.iso19111.model.Transformation.towgs84_strict.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.iso19111.model.Transformation α)), (Except Gen.iso19111.model.FactoryError (Option (Array α)))) (self : (Gen.iso19111.model.Transformation α)) : (Except Gen.iso19111.model.FactoryError (Option (Array α))) := do
  if self.inverted = true then
    return (← (Option.map (fun (approximate : (Gen.iso19111.model.Transformation α)) => rec' approximate) (Gen.iso19111.model.Transformation.approximate_inverse (α := α) self)).getD ((fun (_ : Unit) => .error (Gen.iso19111.model.FactoryError.Format "Transformation cannot be formatted as WKT1 TOWGS84 parameters")) ()))
  let some kind := (Gen.iso19111.bound.helmert_kind (α := α)) self
    | return none
  let seven := decide (kind ≠ Gen.iso19111.bound.Helmert.Translation)
  let rotation_sign := if kind = Gen.iso19111.bound.Helmert.CoordinateFrame then (-1.0 : α) else (1.0 : α)
  let mut params := Array.replicate (Int.toNat (7 : Int)) (0.0 : α)
  let mut found := Array.replicate (Int.toNat (7 : Int)) false
  for parameter in Gen.iso19111.model.Transformation.parameters' (α := α) self do
    let Gen.iso19111.model.ParameterValue.Measure measure := Gen.iso19111.model.Parameter.value' (α := α) parameter
      | continue
    let some slot := (Gen.iso19111.bound.towgs84_slot (α := α)) parameter
      | continue
    if (slot ≥ (3 : Int)) ∧ (¬ (seven = true)) then
      continue
    params := Rs.setIdx params slot (let t'2 := slot; (let part__3 := t'2; if ((0 : Int) ≤ part__3 ∧ part__3 ≤ (2 : Int)) then (Gen.iso19111.model.Measure.si_value (α := α) measure) else (let part__4 := t'2; if ((3 : Int) ≤ part__4 ∧ part__4 ≤ (5 : Int)) then ((Gen.iso19111.bound.fix_negative_zero (α := α)) (rotation_sign * ((Gen.iso19111.model.Measure.si_value (α := α) measure) / ((Num.pi : α) / (648000.0 : α))))) else (match t'2 with | _ => (Gen.iso19111.model.Measure.si_value (α := α) measure) / (1.0e-6 : α)))))
    found := Rs.setIdx found slot true
  let translations := (Rs.slice found (0 : Int) (3 : Int)).all (fun (value : Bool) => value)
  let complete := translations && ((!seven) || ((Rs.slice found (3 : Int) (Int.ofNat found.size)).all (fun (value : Bool) => value)))
  if complete = true then
    return some params
  else
    throw (Gen.iso19111.model.FactoryError.Format "Missing required parameter values in transformation")

@[nospecialize] def Gen.iso19111.model.Transformation.towgs84_strict.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.iso19111.model.Transformation α)), (Except Gen.iso19111.model.FactoryError (Option (Array α))) :=
  match n with
  | 0 => fun self => default
  | n + 1 => fun self => Gen.iso19111.model.Transformation.towgs84_strict.once (α := α) (Gen.iso19111.model.Transformation.towgs84_strict.deep (α := α) n) self

@[nospecialize] def Gen.iso19111.model.Transformation.towgs84_strict {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Except Gen.iso19111.model.FactoryError (Option (Array α))) :=
  Gen.iso19111.model.Transformation.towgs84_strict.once (α := α) (Gen.iso19111.model.Transformation.towgs84_strict.deep (α := α) Rs.loopFuel) self

@[nospecialize] def Gen.iso19111.model.Crs.is_dynamic_with {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (wgs84 : Gen.iso19111.crs_ops.Wgs84Dynamic) : Bool := Id.run do
  if (wgs84 = Gen.iso19111.crs_ops.Wgs84Dynamic.TreatAsDynamic) ∧ (((Gen.iso19111.crs_ops.named_wgs84 (α := α)) self) = true) then
    return true
  return Gen.iso19111.model.Crs.is_dynamic (α := α) self

@[nospecialize] def Gen.iso19111.model.Transformation.towgs84_lenient {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Option (Array α)) :=
  (Gen.iso19111.model.Transformation.towgs84_strict (α := α) self).toOption.join

@[nospecialize] def Gen.iso19111.model.VerticalCRS.datum_non_null {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (Gen.iso19111.model.VerticalReferenceFrame α)) := do
  match Gen.iso19111.model.VerticalCRS.datum' (α := α) self with
  | some datum =>
    return (← some datum)
  | _ =>
    pure ()
  let t'3 ← Gen.iso19111.model.VerticalCRS.datum_ensemble (α := α) self
  let ensemble := t'3
  let registered := (Rs.getO (Gen.iso19111.model.DatumEnsemble.identifiers (α := α) ensemble) 0).bind (fun (id' : Gen.iso19111.model.Identifier) => (Gen.iso19111.factory.AuthorityFactory.create_vertical_datum (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) id')) (Gen.iso19111.model.Identifier.code' (α := α) id')).toOption)
  some (registered.getD ((Gen.iso19111.model.VerticalReferenceFrame.named (α := α)) (Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble)))

@[nospecialize] def Gen.iso19111.model.VerticalCRS.same_datum {α : Type} [Num α] (self : (Gen.iso19111.model.VerticalCRS α)) (other : (Gen.iso19111.model.VerticalCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : Bool :=
  match (Gen.iso19111.model.VerticalCRS.datum_non_null (α := α) self db, Gen.iso19111.model.VerticalCRS.datum_non_null (α := α) other db) with | (some left, some right) => (Gen.iso19111.equiv.vertical_equivalent (α := α)) left right Gen.iso19111.equiv.Equivalence.Equivalent | _ => false

@[nospecialize] def Gen.iso19111.model.Transformation.nadgrids_filename {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Option String) := Id.run do
  let file := fun (code : String) => (Gen.iso19111.model.Transformation.parameters' (α := α) self).findSome? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (let t'1 := Gen.iso19111.model.Parameter.value' (α := α) parameter; match t'1 with | Gen.iso19111.model.ParameterValue.Filename name => (if ((toString (Gen.iso19111.model.Parameter.epsg_code (α := α) parameter)) = code) then (some name) else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none)))
  if ((Gen.iso19111.bound.epsg_method_code (α := α)) self) = (Gen.iso19111.bound.METHOD_NTV2 (α := α) : Int) then
    match file (Gen.iso19111.bound.NTV2_FILE_PARAMETER (α := α) : String) with
    | some grid =>
      return some grid
    | _ =>
      pure ()
  if (((Gen.iso19111.bound.epsg_method_code (α := α)) self) = (Gen.iso19111.bound.METHOD_NADCON (α := α) : Int)) ∧ ((file (Gen.iso19111.bound.NADCON_LONGITUDE_FILE_PARAMETER (α := α) : String)).isSome = true) then
    match file (Gen.iso19111.bound.NADCON_LATITUDE_FILE_PARAMETER (α := α) : String) with
    | some grid =>
      return some grid
    | _ =>
      pure ()
  if (Rs.eqIgnoreCase (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) self)) (Gen.iso19111.bound.HORIZONTAL_SHIFT_GTIFF (α := α) : String)) = true then
    return file (Gen.iso19111.bound.NTV2_FILE_PARAMETER (α := α) : String)
  return none

@[nospecialize] def Gen.iso19111.model.Transformation.height_to_geographic_3d_filename {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Option String) := Id.run do
  let proj_method := Rs.eqIgnoreCase (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) self)) (Gen.iso19111.bound.HEIGHT_TO_GEOG3D_METHOD (α := α) : String)
  if (¬ (proj_method = true)) ∧ (¬ (((Gen.iso19111.bound.is_gravity_related_height (α := α)) self) = true)) then
    return none
  return (Gen.iso19111.bound.geoid_file_parameter (α := α)) self

@[nospecialize] def Gen.iso19111.model.Transformation.with_proj_grid_names {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let mut self := self
  for t'2 in Rs.rangeI 0 (Int.ofNat self.parameters.size) do
    let t'5 := t'2
    match (Rs.idx self.parameters t'5).value with
    | Gen.iso19111.model.ParameterValue.Filename name =>
      let t'6 ← Gen.iso19111.factory.DatabaseContext.proj_grid_name (α := α) db name
      match t'6 with
      | some proj_name =>
        self := ({ self with parameters := Rs.setIdx self.parameters t'5 ({ (Rs.idx self.parameters t'5) with value := Gen.iso19111.model.ParameterValue.Filename proj_name } : (Gen.iso19111.model.Parameter α)) } : (Gen.iso19111.model.Transformation α))
      | _ =>
        pure ()
    | _ =>
      pure ()
  return self

@[nospecialize] def Gen.iso19111.model.OperationMethod.is_equivalent_to {α : Type} [Num α] (self : (Gen.iso19111.model.OperationMethod α)) (other : (Gen.iso19111.model.OperationMethod α)) : Bool :=
  Gen.iso19111.model.OperationMethod.is_equivalent_to_with (α := α) self other Gen.iso19111.equiv.Equivalence.Strict

@[nospecialize] def Gen.iso19111.model.Transformation.towgs84_parameters {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) : (Except Gen.iso19111.model.FactoryError (Option (Array α))) :=
  Gen.iso19111.model.Transformation.towgs84_strict (α := α) self

end ProjModel

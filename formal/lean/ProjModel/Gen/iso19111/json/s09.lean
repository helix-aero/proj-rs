-- Written by formal/extract from src/iso19111/json.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s01
import ProjModel.Gen.iso19111.json.s02
import ProjModel.Gen.iso19111.json.s03
import ProjModel.Gen.iso19111.json.s04
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.model.s08
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.wkt.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.json.bound_source_to_write {α : Type} [Num α] (crs : (Gen.iso19111.model.BoundCRS α)) (transformation : (Gen.iso19111.model.Transformation α)) : (Option (Gen.iso19111.model.Crs α)) := Id.run do
  let source := Gen.iso19111.model.BoundCRS.source_crs (α := α) crs
  let operation_source := (Gen.iso19111.model.Transformation.source_crs (α := α) transformation).getD source
  if (Gen.iso19111.model.Crs.is_equivalent_to (α := α) source operation_source) = true then
    return none
  let write := match source with | Gen.iso19111.model.Crs.Projected projected => (let target_is_geographic := match Gen.iso19111.model.BoundCRS.target_crs (α := α) crs with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic _) => true | _ => false; let base := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected); target_is_geographic && (!(Gen.iso19111.model.Crs.is_equivalent_to (α := α) base operation_source))) | _ => true
  return if write then some operation_source else none

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.iso19111.json.write_abridged_transformation.Cycle (α : Type) [Num α] where
  iso19111_json_write_abridged_transformation : ∀ (writer : Gen.iso19111.json.Writer) (transformation : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) (source_to_write : (Option (Gen.iso19111.model.Crs α))), (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer)
  iso19111_json_write_bound : ∀ (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.BoundCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place), (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer)
  iso19111_json_write_component : ∀ (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (parent : Gen.iso19111.json.Chain) (allow : Gen.iso19111.json.Allow), (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer)
  iso19111_json_write_compound : ∀ (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.CompoundCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place), (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer)
  iso19111_json_write_crs : ∀ (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place), (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer)
  iso19111_json_write_derived : ∀ (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.niche.DerivedCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place), (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer)
  iso19111_json_write_geoid_model : ∀ (writer : Gen.iso19111.json.Writer) (model : (Gen.iso19111.model.GeoidModel α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (parent : Gen.iso19111.json.Chain), (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer)
  iso19111_json_write_geoid_models : ∀ (writer : Gen.iso19111.json.Writer) (models : (Array (Gen.iso19111.model.GeoidModel α))) (db : (Gen.iso19111.factory.DatabaseContext α)) (parent : Gen.iso19111.json.Chain), (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer)
  iso19111_json_write_vertical : ∀ (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.VerticalCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place), (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer)

@[nospecialize] def Gen.iso19111.json.write_abridged_transformation.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.json.write_abridged_transformation.Cycle α) (writer : Gen.iso19111.json.Writer) (transformation : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) (source_to_write : (Option (Gen.iso19111.model.Crs α))) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  match Gen.iso19111.model.Transformation.approximate_inverse (α := α) transformation with
  | some approximate =>
    let t'4 := (rec' ()).iso19111_json_write_abridged_transformation writer approximate db place source_to_write
    match t'4 with
    | .ok t'3 =>
      writer := t'3
    | .error _ => pure ()
    Except.map (fun _ => ()) t'4
    return writer
  | _ =>
    pure ()
  let t'7 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'7
  let t'9 := Gen.iso19111.json.write_name (α := α) writer transformation.identified.name
  writer := t'9
  match source_to_write with
  | some source =>
    let t'12 := Gen.iso19111.json.Writer.key (α := α) writer "source_crs"
    writer := t'12
    let t'14 ← (rec' ()).iso19111_json_write_component writer source db place.chain Gen.iso19111.json.Allow.Asked
    writer := t'14
  | _ =>
    pure ()
  let t'17 := Gen.iso19111.json.Writer.key (α := α) writer "method"
  writer := t'17
  let t'19 := Gen.iso19111.json.write_method (α := α) writer (Gen.iso19111.model.Transformation.method' (α := α) transformation)
  writer := t'19
  let t'21 := Gen.iso19111.json.Writer.key (α := α) writer "parameters"
  writer := t'21
  let t'23 := Gen.iso19111.json.Writer.start_array (α := α) writer
  writer := t'23
  for parameter in Gen.iso19111.model.Transformation.parameters' (α := α) transformation do
    let t'25 := Gen.iso19111.json.write_parameter (α := α) writer parameter place.chain
    writer := t'25
  let t'27 := Gen.iso19111.json.Writer.end_array (α := α) writer
  writer := t'27
  let t'29 := Gen.iso19111.json.write_id_if (α := α) writer place transformation.identified.identifiers db
  writer := t'29
  let t'31 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'31
  return writer

@[nospecialize] def Gen.iso19111.json.write_bound.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.json.write_abridged_transformation.Cycle α) (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.BoundCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let source := Gen.iso19111.model.BoundCRS.source_crs (α := α) crs
  let Gen.iso19111.model.CoordinateOperation.Transformation transformation := Gen.iso19111.model.BoundCRS.transformation' (α := α) crs
    | throw (Gen.iso19111.model.FactoryError.Format "PROJJSON export of a bound CRS with a conversion or a concatenated operation is not built")
  let t'3 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'3
  let t'5 := Gen.iso19111.json.Writer.string (α := α) writer "BoundCRS"
  writer := t'5
  if (¬ ((Gen.iso19111.model.BoundCRS.name (α := α) crs).isEmpty = true)) ∧ ((Gen.iso19111.model.BoundCRS.name (α := α) crs) ≠ (Gen.iso19111.model.Crs.name (α := α) source)) then
    let t'7 := Gen.iso19111.json.Writer.key (α := α) writer "name"
    writer := t'7
    let t'9 := Gen.iso19111.json.Writer.string (α := α) writer (Gen.iso19111.model.BoundCRS.name (α := α) crs)
    writer := t'9
  let t'11 := Gen.iso19111.json.Writer.key (α := α) writer "source_crs"
  writer := t'11
  let t'13 ← (rec' ()).iso19111_json_write_component writer source db place.chain Gen.iso19111.json.Allow.Asked
  writer := t'13
  let t'15 := Gen.iso19111.json.Writer.key (α := α) writer "target_crs"
  writer := t'15
  let t'17 ← (rec' ()).iso19111_json_write_component writer (Gen.iso19111.model.BoundCRS.target_crs (α := α) crs) db place.chain Gen.iso19111.json.Allow.Asked
  writer := t'17
  let t'19 := Gen.iso19111.json.Writer.key (α := α) writer "transformation"
  writer := t'19
  let transformation_place := (Gen.iso19111.json.Place.inside (α := α)) place.chain ((Gen.iso19111.json.ident (α := α)) transformation.identified.identifiers) Gen.iso19111.json.Allow.Plain
  let source_to_write := (Gen.iso19111.json.bound_source_to_write (α := α)) crs transformation
  let t'21 ← (rec' ()).iso19111_json_write_abridged_transformation writer transformation db transformation_place source_to_write
  writer := t'21
  let t'23 := Gen.iso19111.json.write_base (α := α) writer crs.identified place db
  writer := t'23
  return writer

@[nospecialize] def Gen.iso19111.json.write_component.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.json.write_abridged_transformation.Cycle α) (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (parent : Gen.iso19111.json.Chain) (allow : Gen.iso19111.json.Allow) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let place := (Gen.iso19111.json.Place.inside (α := α)) parent ((Gen.iso19111.json.crs_ident (α := α)) crs) allow
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 ← (rec' ()).iso19111_json_write_crs writer crs db place
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'6
  return writer

@[nospecialize] def Gen.iso19111.json.write_compound.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.json.write_abridged_transformation.Cycle α) (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.CompoundCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.string (α := α) writer "CompoundCRS"
  writer := t'4
  let t'6 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.model.CompoundCRS.name (α := α) crs)
  writer := t'6
  let t'8 := Gen.iso19111.json.Writer.key (α := α) writer "components"
  writer := t'8
  let t'10 := Gen.iso19111.json.Writer.start_array (α := α) writer
  writer := t'10
  for component in Gen.iso19111.model.CompoundCRS.components' (α := α) crs do
    let t'12 ← (rec' ()).iso19111_json_write_component writer component db place.chain Gen.iso19111.json.Allow.Plain
    writer := t'12
  let t'14 := Gen.iso19111.json.Writer.end_array (α := α) writer
  writer := t'14
  let t'16 := Gen.iso19111.json.write_base (α := α) writer crs.identified place db
  writer := t'16
  return writer

@[nospecialize] def Gen.iso19111.json.write_crs.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.json.write_abridged_transformation.Cycle α) (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  match crs with
  | Gen.iso19111.model.Crs.Geographic crs'1 | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs'1) =>
    let t'5 := Gen.iso19111.json.write_geographic (α := α) writer crs'1 db place
    match t'5 with
    | .ok t'4 =>
      writer := t'4
    | .error _ => pure ()
    Except.map (fun _ => ()) t'5
    return writer
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs'6) =>
    let t'10 := Gen.iso19111.json.write_geocentric (α := α) writer crs'6 db place
    match t'10 with
    | .ok t'9 =>
      writer := t'9
    | .error _ => pure ()
    Except.map (fun _ => ()) t'10
    return writer
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs'11) =>
    let t'15 := Gen.iso19111.json.write_spherical (α := α) writer crs'11 db place
    match t'15 with
    | .ok t'14 =>
      writer := t'14
    | .error _ => pure ()
    Except.map (fun _ => ()) t'15
    return writer
  | Gen.iso19111.model.Crs.Projected crs'16 =>
    let t'20 := Gen.iso19111.json.write_projected (α := α) writer crs'16 db place
    match t'20 with
    | .ok t'19 =>
      writer := t'19
    | .error _ => pure ()
    Except.map (fun _ => ()) t'20
    return writer
  | Gen.iso19111.model.Crs.Vertical crs'21 =>
    let t'25 := (rec' ()).iso19111_json_write_vertical writer crs'21 db place
    match t'25 with
    | .ok t'24 =>
      writer := t'24
    | .error _ => pure ()
    Except.map (fun _ => ()) t'25
    return writer
  | Gen.iso19111.model.Crs.Compound crs'26 =>
    let t'30 := (rec' ()).iso19111_json_write_compound writer crs'26 db place
    match t'30 with
    | .ok t'29 =>
      writer := t'29
    | .error _ => pure ()
    Except.map (fun _ => ()) t'30
    return writer
  | Gen.iso19111.model.Crs.Bound crs'31 =>
    let t'35 := (rec' ()).iso19111_json_write_bound writer crs'31 db place
    match t'35 with
    | .ok t'34 =>
      writer := t'34
    | .error _ => pure ()
    Except.map (fun _ => ()) t'35
    return writer
  | Gen.iso19111.model.Crs.Engineering crs'36 =>
    let t'40 := Gen.iso19111.json.write_engineering (α := α) writer crs'36 db place
    match t'40 with
    | .ok t'39 =>
      writer := t'39
    | .error _ => pure ()
    Except.map (fun _ => ()) t'40
    return writer
  | Gen.iso19111.model.Crs.Temporal crs'41 =>
    let t'45 := Gen.iso19111.json.write_temporal (α := α) writer crs'41 db place
    match t'45 with
    | .ok t'44 =>
      writer := t'44
    | .error _ => pure ()
    Except.map (fun _ => ()) t'45
    return writer
  | Gen.iso19111.model.Crs.Parametric crs'46 =>
    let t'50 := Gen.iso19111.json.write_parametric (α := α) writer crs'46 db place
    match t'50 with
    | .ok t'49 =>
      writer := t'49
    | .error _ => pure ()
    Except.map (fun _ => ()) t'50
    return writer
  | Gen.iso19111.model.Crs.Derived crs'51 =>
    let t'55 := (rec' ()).iso19111_json_write_derived writer crs'51 db place
    match t'55 with
    | .ok t'54 =>
      writer := t'54
    | .error _ => pure ()
    Except.map (fun _ => ()) t'55
    return writer
  | Gen.iso19111.model.Crs.DerivedProjected crs'56 =>
    let t'60 := Gen.iso19111.json.write_derived_projected (α := α) writer crs'56 db place
    match t'60 with
    | .ok t'59 =>
      writer := t'59
    | .error _ => pure ()
    Except.map (fun _ => ()) t'60
    return writer

@[nospecialize] def Gen.iso19111.json.write_derived.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.json.write_abridged_transformation.Cycle α) (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.niche.DerivedCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.string (α := α) writer ((Gen.iso19111.json.derived_json_type (α := α)) crs)
  writer := t'4
  let t'6 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.niche.DerivedCRS.name (α := α) crs)
  writer := t'6
  let t'8 := Gen.iso19111.json.Writer.key (α := α) writer "base_crs"
  writer := t'8
  let t'10 ← (rec' ()).iso19111_json_write_component writer (Gen.iso19111.niche.DerivedCRS.base_crs (α := α) crs) db place.chain Gen.iso19111.json.Allow.Asked
  writer := t'10
  let t'12 ← Gen.iso19111.json.write_deriving_conversion (α := α) writer (Gen.iso19111.niche.DerivedCRS.deriving_conversion (α := α) crs) db place
  writer := t'12
  let t'14 := Gen.iso19111.json.Writer.key (α := α) writer "coordinate_system"
  writer := t'14
  let t'16 ← Gen.iso19111.json.write_system (α := α) writer (Gen.iso19111.niche.DerivedCRS.coordinate_system' (α := α) crs) db place.chain
  writer := t'16
  let t'18 := Gen.iso19111.json.write_usage (α := α) writer crs.identified.domains none place
  writer := t'18
  let t'20 := Gen.iso19111.json.write_id_if (α := α) writer place (Gen.iso19111.niche.DerivedCRS.identifiers (α := α) crs) db
  writer := t'20
  return writer

@[nospecialize] def Gen.iso19111.json.write_geoid_model.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.json.write_abridged_transformation.Cycle α) (writer : Gen.iso19111.json.Writer) (model : (Gen.iso19111.model.GeoidModel α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (parent : Gen.iso19111.json.Chain) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.key (α := α) writer "name"
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.string (α := α) writer (Gen.iso19111.model.GeoidModel.name' (α := α) model)
  writer := t'6
  match ((Gen.iso19111.model.GeoidModel.identifiers' (α := α) model).isEmpty, model.interpolation_crs) with
  | (true, some crs) =>
    let t'8 := Gen.iso19111.json.Writer.key (α := α) writer "interpolation_crs"
    writer := t'8
    let t'10 ← (rec' ()).iso19111_json_write_component writer crs db parent Gen.iso19111.json.Allow.Plain
    writer := t'10
  | _ =>
    pure ()
  let t'12 := Gen.iso19111.json.write_id (α := α) writer (Gen.iso19111.model.GeoidModel.identifiers' (α := α) model) db
  writer := t'12
  let t'14 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'14
  return writer

@[nospecialize] def Gen.iso19111.json.write_geoid_models.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.json.write_abridged_transformation.Cycle α) (writer : Gen.iso19111.json.Writer) (models : (Array (Gen.iso19111.model.GeoidModel α))) (db : (Gen.iso19111.factory.DatabaseContext α)) (parent : Gen.iso19111.json.Chain) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'1 := models
  let part__2 := t'1
  if ((part__2.size = 0)) then
    pure ()
  else
    let part__3 := t'1
    if ((part__3.size = 1)) then
      let model := Rs.idx part__3 0
      let t'5 := Gen.iso19111.json.Writer.key (α := α) writer "geoid_model"
      writer := t'5
      let t'7 ← (rec' ()).iso19111_json_write_geoid_model writer model db parent
      writer := t'7
    else
      match t'1 with
      | many =>
        let t'10 := Gen.iso19111.json.Writer.key (α := α) writer "geoid_models"
        writer := t'10
        let t'12 := Gen.iso19111.json.Writer.start_array (α := α) writer
        writer := t'12
        for model in many do
          let t'14 ← (rec' ()).iso19111_json_write_geoid_model writer model db parent
          writer := t'14
        let t'16 := Gen.iso19111.json.Writer.end_array (α := α) writer
        writer := t'16
  return writer

@[nospecialize] def Gen.iso19111.json.write_vertical.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.json.write_abridged_transformation.Cycle α) (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.VerticalCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.string (α := α) writer "VerticalCRS"
  writer := t'4
  let t'6 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.model.VerticalCRS.name (α := α) crs)
  writer := t'6
  match Gen.iso19111.model.VerticalCRS.datum' (α := α) crs with
  | some datum =>
    let t'9 := Gen.iso19111.json.Writer.key (α := α) writer "datum"
    writer := t'9
    let datum_place := (Gen.iso19111.json.Place.inside (α := α)) place.chain ((Gen.iso19111.json.ident (α := α)) (Gen.iso19111.model.VerticalReferenceFrame.identifiers (α := α) datum)) Gen.iso19111.json.Allow.Plain
    let t'11 ← Gen.iso19111.json.write_vertical_datum (α := α) writer datum db datum_place
    writer := t'11
  | _ =>
    match Gen.iso19111.model.VerticalCRS.datum_ensemble (α := α) crs with
    | some ensemble =>
      let t'15 := Gen.iso19111.json.Writer.key (α := α) writer "datum_ensemble"
      writer := t'15
      let t'17 ← Gen.iso19111.json.write_ensemble (α := α) writer ensemble db place.chain
      writer := t'17
    | _ =>
      pure ()
  let t'20 := Gen.iso19111.json.Writer.key (α := α) writer "coordinate_system"
  writer := t'20
  let t'22 ← Gen.iso19111.json.write_cs (α := α) writer ({ subtype := "vertical", axes := #[Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) crs)], identifiers := (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) crs).identified.identifiers } : (Gen.iso19111.json.SystemParts α)) db place.chain
  writer := t'22
  let t'24 := Gen.iso19111.json.write_deformation_models (α := α) writer (((Gen.iso19111.model.VerticalCRS.datum' (α := α) crs).filter (fun (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) => (Gen.iso19111.model.VerticalReferenceFrame.frame_reference_epoch (α := α) datum).isSome)).bind (Gen.iso19111.model.VerticalReferenceFrame.deformation_model' (α := α)))
  writer := t'24
  let t'26 ← (rec' ()).iso19111_json_write_geoid_models writer (Gen.iso19111.model.VerticalCRS.geoid_models' (α := α) crs) db place.chain
  writer := t'26
  let t'28 := Gen.iso19111.json.write_base (α := α) writer crs.identified place db
  writer := t'28
  return writer

@[nospecialize] def Gen.iso19111.json.write_abridged_transformation.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.iso19111.json.write_abridged_transformation.Cycle α :=
  match n with
  | 0 => fun _ => {
      iso19111_json_write_abridged_transformation := fun writer transformation db place source_to_write => default
      iso19111_json_write_bound := fun writer crs db place => default
      iso19111_json_write_component := fun writer crs db parent allow => default
      iso19111_json_write_compound := fun writer crs db place => default
      iso19111_json_write_crs := fun writer crs db place => default
      iso19111_json_write_derived := fun writer crs db place => default
      iso19111_json_write_geoid_model := fun writer model db parent => default
      iso19111_json_write_geoid_models := fun writer models db parent => default
      iso19111_json_write_vertical := fun writer crs db place => default
    }
  | n + 1 => fun _ => {
      iso19111_json_write_abridged_transformation := fun writer transformation db place source_to_write => Gen.iso19111.json.write_abridged_transformation.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) n) writer transformation db place source_to_write
      iso19111_json_write_bound := fun writer crs db place => Gen.iso19111.json.write_bound.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) n) writer crs db place
      iso19111_json_write_component := fun writer crs db parent allow => Gen.iso19111.json.write_component.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) n) writer crs db parent allow
      iso19111_json_write_compound := fun writer crs db place => Gen.iso19111.json.write_compound.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) n) writer crs db place
      iso19111_json_write_crs := fun writer crs db place => Gen.iso19111.json.write_crs.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) n) writer crs db place
      iso19111_json_write_derived := fun writer crs db place => Gen.iso19111.json.write_derived.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) n) writer crs db place
      iso19111_json_write_geoid_model := fun writer model db parent => Gen.iso19111.json.write_geoid_model.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) n) writer model db parent
      iso19111_json_write_geoid_models := fun writer models db parent => Gen.iso19111.json.write_geoid_models.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) n) writer models db parent
      iso19111_json_write_vertical := fun writer crs db place => Gen.iso19111.json.write_vertical.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) n) writer crs db place
    }

@[nospecialize] def Gen.iso19111.json.write_abridged_transformation {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (transformation : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) (source_to_write : (Option (Gen.iso19111.model.Crs α))) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) :=
  Gen.iso19111.json.write_abridged_transformation.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) Rs.loopFuel) writer transformation db place source_to_write

@[nospecialize] def Gen.iso19111.json.write_bound {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.BoundCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) :=
  Gen.iso19111.json.write_bound.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) Rs.loopFuel) writer crs db place

@[nospecialize] def Gen.iso19111.json.write_component {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (parent : Gen.iso19111.json.Chain) (allow : Gen.iso19111.json.Allow) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) :=
  Gen.iso19111.json.write_component.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) Rs.loopFuel) writer crs db parent allow

@[nospecialize] def Gen.iso19111.json.write_compound {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.CompoundCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) :=
  Gen.iso19111.json.write_compound.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) Rs.loopFuel) writer crs db place

@[nospecialize] def Gen.iso19111.json.write_crs {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) :=
  Gen.iso19111.json.write_crs.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) Rs.loopFuel) writer crs db place

@[nospecialize] def Gen.iso19111.json.write_derived {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.niche.DerivedCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) :=
  Gen.iso19111.json.write_derived.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) Rs.loopFuel) writer crs db place

@[nospecialize] def Gen.iso19111.json.write_geoid_model {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (model : (Gen.iso19111.model.GeoidModel α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (parent : Gen.iso19111.json.Chain) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) :=
  Gen.iso19111.json.write_geoid_model.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) Rs.loopFuel) writer model db parent

@[nospecialize] def Gen.iso19111.json.write_geoid_models {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (models : (Array (Gen.iso19111.model.GeoidModel α))) (db : (Gen.iso19111.factory.DatabaseContext α)) (parent : Gen.iso19111.json.Chain) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) :=
  Gen.iso19111.json.write_geoid_models.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) Rs.loopFuel) writer models db parent

@[nospecialize] def Gen.iso19111.json.write_vertical {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (crs : (Gen.iso19111.model.VerticalCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) :=
  Gen.iso19111.json.write_vertical.once (α := α) (Gen.iso19111.json.write_abridged_transformation.deep (α := α) Rs.loopFuel) writer crs db place

@[nospecialize] def Gen.iso19111.json.write_transformation.once {α : Type} [Num α] (rec' : ∀ (writer : Gen.iso19111.json.Writer) (transformation : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place), (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer)) (writer : Gen.iso19111.json.Writer) (transformation : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) := do
  let mut writer := writer
  match Gen.iso19111.model.Transformation.approximate_inverse (α := α) transformation with
  | some approximate =>
    let t'4 := rec' writer approximate db place
    match t'4 with
    | .ok t'3 =>
      writer := t'3
    | .error _ => pure ()
    Except.map (fun _ => ()) t'4
    return writer
  | _ =>
    pure ()
  let t'7 := Gen.iso19111.json.Writer.key (α := α) writer "type"
  writer := t'7
  let t'9 := Gen.iso19111.json.Writer.string (α := α) writer (if transformation.point_motion = true then "PointMotionOperation" else "Transformation")
  writer := t'9
  let t'11 := Gen.iso19111.json.write_name (α := α) writer (Gen.iso19111.model.Transformation.name (α := α) transformation)
  writer := t'11
  let t'12 ← Rs.okOr (Gen.iso19111.model.Transformation.source_crs (α := α) transformation) (Gen.iso19111.model.FactoryError.Format "transformation has no source CRS")
  let source := t'12
  let t'14 := Gen.iso19111.json.Writer.key (α := α) writer "source_crs"
  writer := t'14
  let t'16 ← Gen.iso19111.json.write_component (α := α) writer source db place.chain Gen.iso19111.json.Allow.Asked
  writer := t'16
  if ¬ (transformation.point_motion = true) then
    let t'17 ← Rs.okOr (Gen.iso19111.model.Transformation.target_crs (α := α) transformation) (Gen.iso19111.model.FactoryError.Format "transformation has no target CRS")
    let target := t'17
    let t'19 := Gen.iso19111.json.Writer.key (α := α) writer "target_crs"
    writer := t'19
    let t'21 ← Gen.iso19111.json.write_component (α := α) writer target db place.chain Gen.iso19111.json.Allow.Asked
    writer := t'21
    match Gen.iso19111.model.Transformation.interpolation_crs (α := α) transformation with
    | some interpolation =>
      let t'24 := Gen.iso19111.json.Writer.key (α := α) writer "interpolation_crs"
      writer := t'24
      let t'26 ← Gen.iso19111.json.write_component (α := α) writer interpolation db place.chain Gen.iso19111.json.Allow.Asked
      writer := t'26
    | _ =>
      pure ()
  let t'29 := Gen.iso19111.json.Writer.key (α := α) writer "method"
  writer := t'29
  let method := if transformation.inverted = true then (Gen.iso19111.model.OperationMethod.inverse_of (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation)) else (Gen.iso19111.model.Transformation.method' (α := α) transformation)
  let t'31 := Gen.iso19111.json.write_method (α := α) writer method
  writer := t'31
  let t'33 := Gen.iso19111.json.Writer.key (α := α) writer "parameters"
  writer := t'33
  let t'35 := Gen.iso19111.json.Writer.start_array (α := α) writer
  writer := t'35
  for parameter in Gen.iso19111.model.Transformation.parameters' (α := α) transformation do
    let t'37 := Gen.iso19111.json.write_parameter (α := α) writer parameter place.chain
    writer := t'37
  let t'39 := Gen.iso19111.json.Writer.end_array (α := α) writer
  writer := t'39
  if (Gen.iso19111.model.OperationMethod.proj_based_text (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation)).isSome = true then
    return writer
  match transformation.accuracy_text.or (Option.map (fun (value : α) => (Gen.iso19111.wkt.format_g (α := α)) value (15 : Int)) (Gen.iso19111.model.Transformation.accuracy' (α := α) transformation)) with
  | some text =>
    let t'41 := Gen.iso19111.json.Writer.key (α := α) writer "accuracy"
    writer := t'41
    let t'43 := Gen.iso19111.json.Writer.string (α := α) writer text
    writer := t'43
  | _ =>
    pure ()
  let t'45 := Gen.iso19111.json.write_base (α := α) writer transformation.identified place db
  writer := t'45
  return writer

@[nospecialize] def Gen.iso19111.json.write_transformation.deep {α : Type} [Num α] (n : Nat) : ∀ (writer : Gen.iso19111.json.Writer) (transformation : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place), (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) :=
  match n with
  | 0 => fun writer transformation db place => default
  | n + 1 => fun writer transformation db place => Gen.iso19111.json.write_transformation.once (α := α) (Gen.iso19111.json.write_transformation.deep (α := α) n) writer transformation db place

@[nospecialize] def Gen.iso19111.json.write_transformation {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (transformation : (Gen.iso19111.model.Transformation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (place : Gen.iso19111.json.Place) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.json.Writer) :=
  Gen.iso19111.json.write_transformation.once (α := α) (Gen.iso19111.json.write_transformation.deep (α := α) Rs.loopFuel) writer transformation db place

end ProjModel

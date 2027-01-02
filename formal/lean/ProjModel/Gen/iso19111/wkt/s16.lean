-- Written by formal/extract from src/iso19111/wkt.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s08
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt.s01
import ProjModel.Gen.iso19111.wkt.s02
import ProjModel.Gen.iso19111.wkt.s04
import ProjModel.Gen.iso19111.wkt_import.s03
import ProjModel.Gen.iso19111.wkt_import.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt.esri_datum_epsg_old_name {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option String) := do
  let t'1 ← Rs.getO identified.identifiers 0
  let identifier := t'1
  let t'2 ← (Gen.iso19111.factory.DatabaseContext.aliases (α := α) db identifier.code_space identifier.code "geodetic_datum" "EPSG_OLD").toOption
  let old_names := t'2
  let t'3 := old_names
  if ¬ ((t'3.size = 1)) then
    return (← none)
  let old_name := Rs.idx t'3 0
  let mut name := old_name
  if name = "European Terrestrial Reference System 1989" then
    name := name ++ " ensemble"
  let t'4 ← (Gen.iso19111.factory.AuthorityFactory.create_objects_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "EPSG") name #[Gen.iso19111.factory.ObjectType.GeodeticReferenceFrame] Gen.iso19111.factory.NameMatch.Exact (0 : Int)).toOption
  let candidates := t'4
  (candidates.findSome? (fun (object : (Gen.iso19111.factory.AuthorityObject α)) => (do
          let mut t'5 : (Array Gen.iso19111.model.Identifier) := default
          match object with
          | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic frame) =>
            t'5 := Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) frame
          | Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble =>
            t'5 := Gen.iso19111.model.DatumEnsemble.identifiers (α := α) ensemble
          | _ =>
            return (← none)
          let identifiers := t'5
          let t'9 ← Rs.getO identifiers 0
          let first := t'9
          let t'10 ← (Gen.iso19111.factory.DatabaseContext.aliases (α := α) db first.code_space first.code "geodetic_datum" "ESRI").toOption
          let aliases := t'10
          let t'11 := aliases
          if ¬ ((t'11.size = 1)) then
            return (← none)
          let alias := Rs.idx t'11 0
          some alias)))

@[nospecialize] def Gen.iso19111.wkt.wkt1_datum_name {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : String := Id.run do
  if formatter.esri = true then
    if identified.name = "World Geodetic System 1984" then
      return "D_WGS_1984"
    match formatter.db with
    | some db =>
      let alias_of := fun (name : String) => (Gen.iso19111.factory.DatabaseContext.alias_from_official_name (α := α) db name "geodetic_datum" "ESRI").toOption.filter (fun (alias : String) => !alias.isEmpty)
      let without_qualifier := (Rs.find identified.name (Rs.pStr " (")).bind (fun (position : Int) => alias_of (Rs.sliceStr identified.name 0 position))
      match (alias_of identified.name).or without_qualifier with
      | some alias =>
        return alias
      | _ =>
        pure ()
    | _ =>
      pure ()
    if ((Gen.iso19111.wkt.esri_official_name (α := α)) identified.name "geodetic_datum" formatter) = true then
      return identified.name
    match formatter.db.bind (fun (db : (Gen.iso19111.factory.DatabaseContext α)) => (Gen.iso19111.wkt.esri_datum_epsg_old_name (α := α)) identified db) with
    | some name =>
      return name
    | _ =>
      pure ()
    let mut name := (Gen.iso19111.wkt.morph_name_to_esri (α := α)) identified.name
    if ¬ ((Rs.startsWith name (Rs.pStr "D_")) = true) then
      name := Rs.sliceStr name 0 (0 : Int) ++ "D_" ++ Rs.sliceStr name (0 : Int) (Rs.slen name)
    return name
  let mut name := identified.name
  let epsg := (Option.map (fun (identifier : Gen.iso19111.model.Identifier) => decide (identifier.code_space = "EPSG")) (Rs.getO identified.identifiers 0)).getD false
  let matched := identified.identifiers.isEmpty && ((Option.map (fun (db : (Gen.iso19111.factory.DatabaseContext α)) => Gen.iso19111.factory.DatabaseContext.single_epsg_geodetic_datum (α := α) db name) formatter.db).getD false)
  if (epsg = true) ∨ (matched = true) then
    name := (Gen.iso19111.wkt.morph_name_to_esri (α := α)) name
  if name = "World_Geodetic_System_1984" then
    name := "WGS_1984"
  return name

@[nospecialize] def Gen.iso19111.wkt.export_geodetic_datum {α : Type} [Num α] (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  if (formatter.wkt2 = true) ∧ (formatter.keywords_2019 = true) then
    match datum.frame_epoch with
    | some epoch =>
      let t'3 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "DYNAMIC" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'3
      let t'5 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "FRAMEEPOCH" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'5
      let t'7 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter epoch
      formatter := t'7
      let t'9 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'9
      match datum.deformation_model with
      | some model =>
        if ¬ (model.isEmpty = true) then
          let t'12 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "MODEL" Gen.iso19111.wkt.NodeId.Absent
          formatter := t'12
          let t'14 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter model
          formatter := t'14
          let t'16 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
          formatter := t'16
      | _ =>
        pure ()
      let t'19 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'19
    | _ =>
      pure ()
  let mut name := if datum.identified.name.isEmpty = true then "unnamed" else datum.identified.name
  if ¬ (formatter.wkt2 = true) then
    name := (Gen.iso19111.wkt.wkt1_datum_name (α := α)) datum.identified formatter
  let t'22 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "DATUM" ((Gen.iso19111.wkt.node_from_ids (α := α)) datum.identified.identifiers)
  formatter := t'22
  let t'24 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
  formatter := t'24
  let t'26 := Gen.iso19111.wkt.export_ellipsoid (α := α) datum.ellipsoid formatter
  formatter := t'26
  if ¬ (formatter.wkt2 = true) then
    match formatter.towgs84 with
    | some params =>
      let t'29 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "TOWGS84" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'29
      for value in params do
        let t'31 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter value
        formatter := t'31
      let t'33 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'33
    | _ =>
      pure ()
    match formatter.hdatum_grid with
    | some grid =>
      let t'37 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "EXTENSION" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'37
      let t'39 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "PROJ4_GRIDS"
      formatter := t'39
      let t'41 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter grid
      formatter := t'41
      let t'43 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'43
    | _ =>
      pure ()
  if formatter.wkt2 = true then
    match datum.identified.anchor with
    | some anchor =>
      let t'47 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ANCHOR" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'47
      let t'49 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter anchor
      formatter := t'49
      let t'51 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'51
    | _ =>
      pure ()
    if formatter.keywords_2019 = true then
      match datum.identified.anchor_epoch with
      | some epoch =>
        let t'55 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ANCHOREPOCH" Gen.iso19111.wkt.NodeId.Absent
        formatter := t'55
        let t'57 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter epoch
        formatter := t'57
        let t'59 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
        formatter := t'59
      | _ =>
        pure ()
  let t'62 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) formatter datum.identified.identifiers
  formatter := t'62
  let t'64 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'64
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_ensemble_as_datum {α : Type} [Num α] (ensemble : (Gen.iso19111.model.DatumEnsemble α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  let name := ((Gen.iso19111.model.ensemble_name_as_datum (α := α)) (Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble)).getD (Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble)
  let mut identified := ensemble.identified
  identified := ({ identified with name := name } : (Gen.iso19111.model.Identified α))
  match Rs.getO ensemble.members 0 with
  | some (Gen.iso19111.model.Datum.Geodetic frame) =>
    let synthetic := ({ identified := identified, ellipsoid := frame.ellipsoid, prime_meridian := frame.prime_meridian, frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.GeodeticReferenceFrame α))
    let t'3 := Gen.iso19111.wkt.export_geodetic_datum (α := α) synthetic formatter
    formatter := t'3
  | _ =>
    pure ()
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_geodetic_anchor {α : Type} [Num α] (datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) (ensemble : (Option (Gen.iso19111.model.DatumEnsemble α))) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  match datum with
  | some datum'1 =>
    let t'4 := Gen.iso19111.wkt.export_geodetic_datum (α := α) datum'1 formatter
    formatter := t'4
  | _ =>
    match ensemble with
    | some ensemble'6 =>
      if (¬ (formatter.wkt2 = true)) ∨ (¬ (formatter.keywords_2019 = true)) then
        let t'9 := Gen.iso19111.wkt.export_ensemble_as_datum (α := α) ensemble'6 formatter
        formatter := t'9
      else
        let t'11 := Gen.iso19111.wkt.export_ensemble (α := α) ensemble'6 formatter
        formatter := t'11
    | _ =>
      pure ()
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_geocentric {α : Type} [Num α] (crs : (Gen.iso19111.model.GeocentricCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  if formatter.esri = true then
    throw (Gen.iso19111.model.FactoryError.Format "Geocentric CRS not supported in WKT1_ESRI")
  let keyword := if formatter.wkt2 = true then "GEODCRS" else "GEOCCS"
  let mut name := crs.identified.name
  if (¬ (formatter.wkt2 = true)) ∧ (crs.identified.deprecated = true) then
    name := name ++ " (deprecated)"
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_ids (α := α)) crs.identified.identifiers)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
  formatter := t'4
  match Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO crs.coordinate_system.axes 0) with
  | some unit =>
    formatter := ({ formatter with axis_angular := formatter.axis_angular.push (Gen.iso19111.model.UnitOfMeasure.degree (α := α)) } : (Gen.iso19111.wkt.WktFormatter α))
  | _ =>
    pure ()
  let t'6 := Gen.iso19111.wkt.export_geodetic_anchor (α := α) crs.datum crs.ensemble formatter
  formatter := t'6
  match (Gen.iso19111.wkt.geodetic_meridian (α := α)) crs.datum crs.ensemble with
  | some meridian =>
    let t'8 := Gen.iso19111.wkt.export_prime_meridian (α := α) meridian formatter
    formatter := t'8
  | _ =>
    pure ()
  let t'9 := formatter.axis_angular.back?
  formatter := ({ formatter with axis_angular := formatter.axis_angular.pop } : (Gen.iso19111.wkt.WktFormatter α))
  if ¬ (formatter.wkt2 = true) then
    match Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO crs.coordinate_system.axes 0) with
    | some unit =>
      let t'11 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter unit none
      formatter := t'11
    | _ =>
      pure ()
  let previous := formatter.output_axis
  if previous = Gen.iso19111.wkt.OutputAxisRule.Wkt1GdalEpsgStyle then
    formatter := ({ formatter with output_axis := Gen.iso19111.wkt.OutputAxisRule.Yes } : (Gen.iso19111.wkt.WktFormatter α))
  let t'13 := Gen.iso19111.wkt.export_cs (α := α) (Gen.iso19111.model.CoordinateSystem.Cartesian crs.coordinate_system) formatter
  formatter := t'13
  formatter := ({ formatter with output_axis := previous } : (Gen.iso19111.wkt.WktFormatter α))
  let t'15 := Gen.iso19111.wkt.export_extension_proj4 (α := α) crs.identified formatter
  formatter := t'15
  let t'17 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter crs.identified
  formatter := t'17
  let t'19 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'19
  return formatter

@[nospecialize] def Gen.iso19111.wkt.esri_crs_epsg_old_name {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (table : String) (nature : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option String) := do
  let t'1 ← Rs.getO identified.identifiers 0
  let identifier := t'1
  let t'2 ← (Gen.iso19111.factory.DatabaseContext.aliases (α := α) db identifier.code_space identifier.code table "EPSG_OLD").toOption
  let old_names := t'2
  let t'3 := old_names
  if ¬ ((t'3.size = 1)) then
    return (← none)
  let old_name := Rs.idx t'3 0
  let t'4 ← (Gen.iso19111.factory.AuthorityFactory.create_objects_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "EPSG") old_name #[Gen.iso19111.factory.ObjectType.GeodeticCrs] Gen.iso19111.factory.NameMatch.Exact (0 : Int)).toOption
  let candidates := t'4
  (candidates.findSome? (fun (object : (Gen.iso19111.factory.AuthorityObject α)) => (do
          let Gen.iso19111.factory.AuthorityObject.Crs crs := object
            | return (← none)
          let mut t'6 : (String × (Array Gen.iso19111.model.Identifier)) := default
          match crs with
          | Gen.iso19111.model.Crs.Geographic geographic =>
            let axes := Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) geographic.coordinate_system).size
            let candidate_nature := if axes = (3 : Int) then "geographic_3D" else "geographic_2D"
            t'6 := (candidate_nature, Gen.iso19111.model.GeographicCRS.identifiers (α := α) geographic)
          | Gen.iso19111.model.Crs.Geodetic geodetic =>
            let candidate_nature := if (match geodetic with | Gen.iso19111.model.GeodeticCRS.Geocentric _ => true | _ => false) = true then "geocentric" else "geographic_2D"
            t'6 := (candidate_nature, Gen.iso19111.model.GeodeticCRS.identifiers (α := α) geodetic)
          | _ =>
            return (← none)
          let (candidate_nature, identifiers) := t'6
          if candidate_nature ≠ nature then
            return (← none)
          let t'10 ← Rs.getO identifiers 0
          let first := t'10
          let t'11 ← (Gen.iso19111.factory.DatabaseContext.aliases (α := α) db first.code_space first.code table "ESRI").toOption
          let aliases := t'11
          let t'12 := aliases
          if ¬ ((t'12.size = 1)) then
            return (← none)
          let alias := Rs.idx t'12 0
          some alias)))

@[nospecialize] def Gen.iso19111.wkt.esri_geographic_name {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (axis_count : Int) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : String := Id.run do
  if identified.name = "WGS 84" then
    if axis_count = (3 : Int) then
      return "WGS_1984_3D"
    else
      return "GCS_WGS_1984"
  let table := if axis_count = (3 : Int) then "geographic_3D_crs" else "geodetic_crs"
  match (Gen.iso19111.wkt.esri_alias (α := α)) identified table formatter with
  | some alias =>
    return alias
  | _ =>
    pure ()
  if ((Gen.iso19111.wkt.esri_official_name (α := α)) identified.name table formatter) = true then
    return identified.name
  let nature := if axis_count = (3 : Int) then "geographic_3D" else "geographic_2D"
  match formatter.db.bind (fun (db : (Gen.iso19111.factory.DatabaseContext α)) => (Gen.iso19111.wkt.esri_crs_epsg_old_name (α := α)) identified table nature db) with
  | some name =>
    return name
  | _ =>
    pure ()
  let mut name := (Gen.iso19111.wkt.morph_name_to_esri (α := α)) identified.name
  if ¬ ((Rs.startsWith name (Rs.pStr "GCS_")) = true) then
    name := Rs.sliceStr name 0 (0 : Int) ++ "GCS_" ++ Rs.sliceStr name (0 : Int) (Rs.slen name)
  return name

@[nospecialize] def Gen.iso19111.wkt.export_esri_type_2002_by_name {α : Type} [Num α] (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Bool × (Gen.iso19111.wkt.WktFormatter α)) := Id.run do
  let mut formatter := formatter
  let some db := formatter.db
    | return (false, formatter)
  let .ok found := Gen.iso19111.factory.AuthorityFactory.create_geodetic_datums_by_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "EPSG") (Gen.iso19111.model.VerticalReferenceFrame.name (α := α) datum)
    | return (false, formatter)
  let some geodetic := Rs.getO found 0
    | return (false, formatter)
  let t'3 := Gen.iso19111.wkt.export_geodetic_datum (α := α) geodetic formatter
  formatter := t'3
  return (true, formatter)

@[nospecialize] def Gen.iso19111.wkt.export_esri_type_2002_datum {α : Type} [Num α] (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Bool × (Gen.iso19111.wkt.WktFormatter α)) := Id.run do
  let mut formatter := formatter
  let some code := Option.map (Gen.iso19111.model.Identifier.code' (α := α)) (Rs.getO (Gen.iso19111.model.VerticalReferenceFrame.identifiers (α := α) datum) 0)
    | return (false, formatter)
  let some rest := Rs.stripPrefix code (Rs.pStr "from_geogdatum_")
    | return (false, formatter)
  let some (authority, geodetic_code) := Rs.rsplitOnce rest (Rs.pChar '_')
    | return (false, formatter)
  let some db := formatter.db
    | return (false, formatter)
  match Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority) geodetic_code with
  | .ok geodetic =>
    let t'3 := Gen.iso19111.wkt.export_geodetic_datum (α := α) geodetic formatter
    formatter := t'3
    return (true, formatter)
  | _ =>
    pure ()
  return (false, formatter)

@[nospecialize] def Gen.iso19111.wkt.is_esri_vertical_datum {α : Type} [Num α] (name : String) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : Bool :=
  (Option.map (fun (db : (Gen.iso19111.factory.DatabaseContext α)) => (Option.map (fun (found : (Array (Gen.iso19111.factory.AuthorityObject α))) => decide ((Int.ofNat found.size) = (1 : Int))) (Gen.iso19111.factory.AuthorityFactory.create_objects_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "ESRI") name #[Gen.iso19111.factory.ObjectType.VerticalReferenceFrame] Gen.iso19111.factory.NameMatch.Exact (2 : Int)).toOption).getD false) formatter.db).getD false

@[nospecialize] def Gen.iso19111.wkt.export_vertical_datum {α : Type} [Num α] (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  if (formatter.wkt2 = true) ∧ (formatter.keywords_2019 = true) then
    match datum.frame_epoch with
    | some epoch =>
      let t'3 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "DYNAMIC" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'3
      let t'5 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "FRAMEEPOCH" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'5
      let t'7 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter epoch
      formatter := t'7
      let t'9 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'9
      match datum.deformation_model with
      | some model =>
        if ¬ (model.isEmpty = true) then
          let t'12 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "MODEL" Gen.iso19111.wkt.NodeId.Absent
          formatter := t'12
          let t'14 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter model
          formatter := t'14
          let t'16 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
          formatter := t'16
      | _ =>
        pure ()
      let t'19 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'19
    | _ =>
      pure ()
  let keyword := if (formatter.wkt2 = true) ∨ (formatter.esri = true) then "VDATUM" else "VERT_DATUM"
  let mut name := if datum.identified.name.isEmpty = true then "unnamed" else datum.identified.name
  if (¬ (formatter.wkt2 = true)) ∧ (formatter.esri = true) then
    match (Gen.iso19111.wkt.esri_alias (α := α)) datum.identified "vertical_datum" formatter with
    | some alias =>
      name := alias
    | _ =>
      if ¬ (((Gen.iso19111.wkt.is_esri_vertical_datum (α := α)) name formatter) = true) then
        name := (Gen.iso19111.wkt.morph_name_to_esri (α := α)) name
  let t'22 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_ids (α := α)) datum.identified.identifiers)
  formatter := t'22
  let t'24 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
  formatter := t'24
  if formatter.wkt2 = true then
    match datum.identified.anchor with
    | some anchor =>
      let t'27 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ANCHOR" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'27
      let t'29 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter anchor
      formatter := t'29
      let t'31 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'31
    | _ =>
      pure ()
    if formatter.keywords_2019 = true then
      match datum.identified.anchor_epoch with
      | some epoch =>
        let t'35 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "ANCHOREPOCH" Gen.iso19111.wkt.NodeId.Absent
        formatter := t'35
        let t'37 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter epoch
        formatter := t'37
        let t'39 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
        formatter := t'39
      | _ =>
        pure ()
  else
    if ¬ (formatter.esri = true) then
      let t'42 := Gen.iso19111.wkt.WktFormatter.add_raw (α := α) formatter datum.wkt1_type
      formatter := t'42
      match formatter.vdatum_grid with
      | some grid =>
        let t'45 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "EXTENSION" Gen.iso19111.wkt.NodeId.Absent
        formatter := t'45
        let t'47 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "PROJ4_GRIDS"
        formatter := t'47
        let t'49 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter grid
        formatter := t'49
        let t'51 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
        formatter := t'51
      | _ =>
        pure ()
  let t'54 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) formatter datum.identified.identifiers
  formatter := t'54
  let t'56 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'56
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_vertical_ensemble {α : Type} [Num α] (ensemble : (Gen.iso19111.model.DatumEnsemble α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  if (¬ (formatter.wkt2 = true)) ∨ (¬ (formatter.keywords_2019 = true)) then
    let name := ((Gen.iso19111.model.ensemble_name_as_datum (α := α)) (Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble)).getD (Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble)
    let mut identified := ensemble.identified
    identified := ({ identified with name := name } : (Gen.iso19111.model.Identified α))
    let datum := ({ realization_method := none, identified := identified, wkt1_type := "2005", frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.VerticalReferenceFrame α))
    let t'2 := Gen.iso19111.wkt.export_vertical_datum (α := α) datum formatter
    formatter := t'2
  else
    let t'4 := Gen.iso19111.wkt.export_ensemble (α := α) ensemble formatter
    formatter := t'4
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_vertical {α : Type} [Num α] (crs : (Gen.iso19111.model.VerticalCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let keyword := if formatter.wkt2 = true then "VERTCRS" else (if formatter.esri = true then "VERTCS" else "VERT_CS")
  let mut name := crs.identified.name
  if formatter.esri = true then
    match (Gen.iso19111.wkt.esri_alias (α := α)) crs.identified "vertical_crs" formatter with
    | some alias =>
      name := alias
    | _ =>
      if ¬ (((Gen.iso19111.wkt.esri_official_name (α := α)) name "vertical_crs" formatter) = true) then
        name := (Gen.iso19111.wkt.morph_name_to_esri (α := α)) name
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_ids (α := α)) crs.identified.identifiers)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
  formatter := t'4
  match crs.datum with
  | some datum =>
    let mut t'6 : Bool := formatter.esri && (decide (datum.wkt1_type = "2002"))
    if t'6 then
      let (t'7, t'8) := Gen.iso19111.wkt.export_esri_type_2002_datum (α := α) datum formatter
      formatter := t'8
      let mut t'9 : Bool := t'7
      if ¬ t'9 then
        let (t'10, t'11) := Gen.iso19111.wkt.export_esri_type_2002_by_name (α := α) datum formatter
        formatter := t'11
        t'9 := t'10
      t'6 := t'9
    if ¬ (t'6 = true) then
      let t'13 := Gen.iso19111.wkt.export_vertical_datum (α := α) datum formatter
      formatter := t'13
  | _ =>
    match crs.ensemble with
    | some ensemble =>
      let t'17 := Gen.iso19111.wkt.export_vertical_ensemble (α := α) ensemble formatter
      formatter := t'17
    | _ =>
      pure ()
  if formatter.esri = true then
    let t'20 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PARAMETER" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'20
    let t'22 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "Vertical_Shift"
    formatter := t'22
    let t'24 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (0.0 : α)
    formatter := t'24
    let t'26 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'26
    let t'28 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "PARAMETER" Gen.iso19111.wkt.NodeId.Absent
    formatter := t'28
    let t'30 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter "Direction"
    formatter := t'30
    let up := decide ((Gen.iso19111.model.Axis.direction' (α := α) crs.coordinate_system.axis) = "up")
    let t'32 := Gen.iso19111.wkt.WktFormatter.add_number (α := α) formatter (if up = true then (1.0 : α) else (-1.0 : α))
    formatter := t'32
    let t'34 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
    formatter := t'34
  if ¬ (formatter.wkt2 = true) then
    let t'36 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter (Gen.iso19111.model.Axis.unit' (α := α) crs.coordinate_system.axis) none
    formatter := t'36
  let previous := formatter.output_axis
  if previous = Gen.iso19111.wkt.OutputAxisRule.Wkt1GdalEpsgStyle then
    formatter := ({ formatter with output_axis := Gen.iso19111.wkt.OutputAxisRule.Yes } : (Gen.iso19111.wkt.WktFormatter α))
  let t'38 := Gen.iso19111.wkt.export_cs (α := α) (Gen.iso19111.model.CoordinateSystem.Vertical crs.coordinate_system) formatter
  formatter := t'38
  formatter := ({ formatter with output_axis := previous } : (Gen.iso19111.wkt.WktFormatter α))
  if (formatter.wkt2 = true) ∧ (formatter.keywords_2019 = true) then
    for model in crs.geoid_models do
      let t'40 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter "GEOIDMODEL" Gen.iso19111.wkt.NodeId.Absent
      formatter := t'40
      let t'42 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter model.name
      formatter := t'42
      let t'44 := Gen.iso19111.wkt.WktFormatter.format_ids (α := α) formatter model.identifiers
      formatter := t'44
      let t'46 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
      formatter := t'46
  let t'48 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter crs.identified
  formatter := t'48
  let t'50 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'50
  return formatter

@[nospecialize] def Gen.iso19111.wkt.horizontal_for_compound {α : Type} [Num α] (crs : (Gen.iso19111.model.GeographicCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  match (formatter.db, Rs.getO (Gen.iso19111.model.GeographicCRS.identifiers (α := α) crs) 0) with
  | (some db, some identifier) =>
    match Gen.iso19111.factory.AuthorityFactory.create_geographic_2d_crs_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) identifier)) (Gen.iso19111.model.GeographicCRS.name (α := α) crs) with
    | .ok (some found) =>
      if (Gen.iso19111.model.GeographicCRS.is_2d_part_of_3d (α := α) found crs) = true then
        return found
    | _ =>
      pure ()
  | _ =>
    pure ()
  let mut flat := crs
  flat := ({ flat with coordinate_system := ({ flat.coordinate_system with axes := Rs.slice flat.coordinate_system.axes 0 (2 : Int) } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  flat := ({ flat with identified := ({ flat.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
  return flat

@[nospecialize] def Gen.iso19111.wkt.esri_projected_text {α : Type} [Num α] (crs : (Gen.iso19111.model.ProjectedCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Option String) := do
  if (¬ (formatter.esri = true)) ∨ (formatter.wkt2 = true) then
    return (← none)
  let t'1 ← formatter.db
  let db := t'1
  let mut t'2 : String := default
  let t'3 := Rs.getO (Gen.iso19111.model.ProjectedCRS.identifiers (α := α) crs) 0
  match t'3 with
  | some identifier =>
    if ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = "ESRI") then
      t'2 := Gen.iso19111.model.Identifier.code' (α := α) identifier
    else
      match t'3 with
      | _ =>
        let t'6 ← (Gen.iso19111.wkt.esri_registered_name (α := α)) crs.identified formatter
        let t'7 ← Gen.iso19111.factory.DatabaseContext.single_esri_projected_code (α := α) db t'6
        t'2 := t'7
  | _ =>
    match t'3 with
    | _ =>
      let t'9 ← (Gen.iso19111.wkt.esri_registered_name (α := α)) crs.identified formatter
      let t'10 ← Gen.iso19111.factory.DatabaseContext.single_esri_projected_code (α := α) db t'9
      t'2 := t'10
  let code := t'2
  let t'11 ← Gen.iso19111.factory.DatabaseContext.text_definition (α := α) db "projected_crs" "ESRI" code
  let text := t'11
  if ¬ ((Rs.startsWith text (Rs.pStr "PROJCS")) = true) then
    return (← none)
  let mut parser := Gen.iso19111.wkt_import.WktParser.new (α := α)
  let (t'12, t'13) := Gen.iso19111.wkt_import.WktParser.attach_database (α := α) parser db
  parser := t'13
  let t'16 := Gen.iso19111.wkt_import.WktParser.create_from_wkt (α := α) parser text
  match t'16 with
  | .ok (t'14, t'15) =>
    parser := t'15
  | .error _ => pure ()
  let .ok object := Except.map (fun x => x.1) t'16
    | return (← none)
  let some (Gen.iso19111.model.Crs.Projected parsed) := Gen.iso19111.wkt_import.WktObject.crs (α := α) object
    | return (← none)
  if (Gen.iso19111.model.ProjectedCRS.is_equivalent_to_with (α := α) crs parsed Gen.iso19111.equiv.Equivalence.Equivalent) then some text else none

@[nospecialize] def Gen.iso19111.wkt.export_base_datum {α : Type} [Num α] (crs : (Gen.iso19111.model.GeodeticCRS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Gen.iso19111.wkt.WktFormatter α) := Id.run do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.wkt.export_geodetic_anchor (α := α) (Gen.iso19111.model.GeodeticCRS.datum (α := α) crs) (Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) crs) formatter
  formatter := t'2
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_spherical {α : Type} [Num α] (identified : (Gen.iso19111.model.Identified α)) (datum : (Option (Gen.iso19111.model.GeodeticReferenceFrame α))) (ensemble : (Option (Gen.iso19111.model.DatumEnsemble α))) (cs : (Gen.iso19111.model.SphericalCS α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt.WktFormatter α)) := do
  let mut formatter := formatter
  let keyword := if formatter.wkt2 = true then "GEODCRS" else "GEOGCS"
  let mut name := identified.name
  if formatter.esri = true then
    name := (Gen.iso19111.wkt.esri_geographic_name (α := α)) identified (Int.ofNat (Gen.iso19111.model.SphericalCS.axes' (α := α) cs).size) formatter
  else
    if (¬ (formatter.wkt2 = true)) ∧ (identified.deprecated = true) then
      name := name ++ " (deprecated)"
  let t'2 := Gen.iso19111.wkt.WktFormatter.start_node (α := α) formatter keyword ((Gen.iso19111.wkt.node_from_ids (α := α)) identified.identifiers)
  formatter := t'2
  let t'4 := Gen.iso19111.wkt.WktFormatter.add_quoted (α := α) formatter name
  formatter := t'4
  let unit := Option.map (Gen.iso19111.model.Axis.unit' (α := α)) (Rs.getO (Gen.iso19111.model.SphericalCS.axes' (α := α) cs) 0)
  formatter := ({ formatter with axis_angular := formatter.axis_angular ++ unit.toArray } : (Gen.iso19111.wkt.WktFormatter α))
  let t'6 := Gen.iso19111.wkt.export_geodetic_anchor (α := α) datum ensemble formatter
  formatter := t'6
  match (Gen.iso19111.wkt.geodetic_meridian (α := α)) datum ensemble with
  | some meridian =>
    let t'8 := Gen.iso19111.wkt.export_prime_meridian (α := α) meridian formatter
    formatter := t'8
  | _ =>
    pure ()
  match unit with
  | some unit'9 =>
    let t'11 := formatter.axis_angular.back?
    formatter := ({ formatter with axis_angular := formatter.axis_angular.pop } : (Gen.iso19111.wkt.WktFormatter α))
    if ¬ (formatter.wkt2 = true) then
      let t'13 := Gen.iso19111.wkt.WktFormatter.export_unit (α := α) formatter unit'9 none
      formatter := t'13
  | _ =>
    pure ()
  let t'16 := Gen.iso19111.wkt.export_cs (α := α) (Gen.iso19111.model.CoordinateSystem.Spherical cs) formatter
  formatter := t'16
  let t'18 := Gen.iso19111.wkt.WktFormatter.base_usage (α := α) formatter identified
  formatter := t'18
  let t'20 := Gen.iso19111.wkt.WktFormatter.end_node (α := α) formatter
  formatter := t'20
  return formatter

@[nospecialize] def Gen.iso19111.wkt.export_datum_standalone {α : Type} [Num α] (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) (formatter : (Gen.iso19111.wkt.WktFormatter α)) : (Except Gen.iso19111.model.FactoryError (String × (Gen.iso19111.wkt.WktFormatter α))) := do
  let mut formatter := formatter
  let t'2 := Gen.iso19111.wkt.export_geodetic_datum (α := α) datum formatter
  formatter := t'2
  if (Gen.iso19111.model.PrimeMeridian.name (α := α) datum.prime_meridian) ≠ "Greenwich" then
    let t'4 := Gen.iso19111.wkt.export_prime_meridian (α := α) datum.prime_meridian formatter
    formatter := t'4
  let t'5 := formatter.result
  formatter := ({ formatter with result := default } : (Gen.iso19111.wkt.WktFormatter α))
  return (t'5, formatter)

end ProjModel

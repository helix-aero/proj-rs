-- Written by formal/extract from src/iso19111/wkt_import.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.normalize.s04
import ProjModel.Gen.iso19111.projstring.s04
import ProjModel.Gen.iso19111.wkt_import.s00
import ProjModel.Gen.iso19111.wkt_import.s01
import ProjModel.Gen.iso19111.wkt_import.s02
import ProjModel.Gen.iso19111.wkt_import.s03
import ProjModel.Gen.iso19111.wkt_import.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt_import.fix_axis_order_ends {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (steps : (Array (Gen.iso19111.model.ConcatenatedStep α))) : (Array (Gen.iso19111.model.ConcatenatedStep α)) := Id.run do
  let mut steps := steps
  if (Int.ofNat steps.size) < (2 : Int) then
    return steps
  let last := (Int.ofNat steps.size) - (1 : Int)
  if ((Gen.iso19111.wkt_import.is_bare_axis_order_reversal (α := α)) (Rs.idx steps (0 : Int)).operation) = true then
    match (Gen.iso19111.normalize.reversed (α := α)) source with
    | some reversed_source =>
      let t'2 := Gen.iso19111.wkt_import.set_operation_crss (α := α) (Rs.idx steps (0 : Int)).operation source reversed_source
      steps := Rs.setIdx steps (0 : Int) ({ (Rs.idx steps (0 : Int)) with operation := t'2 } : (Gen.iso19111.model.ConcatenatedStep α))
    | _ =>
      pure ()
  if ((Gen.iso19111.wkt_import.is_bare_axis_order_reversal (α := α)) (Rs.idx steps last).operation) = true then
    match (Gen.iso19111.normalize.reversed (α := α)) target with
    | some reversed_target =>
      let t'4 := Gen.iso19111.wkt_import.set_operation_crss (α := α) (Rs.idx steps last).operation reversed_target target
      steps := Rs.setIdx steps last ({ (Rs.idx steps last) with operation := t'4 } : (Gen.iso19111.model.ConcatenatedStep α))
    | _ =>
      pure ()
  return steps

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.guess_body {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (semi_major : α) (name : String) : String := Id.run do
  if (Num.abs (semi_major - (Gen.iso19111.wkt_import.EARTH_RADIUS (α := α) : α))) < ((Gen.iso19111.wkt_import.BODY_RELATIVE (α := α) : α) * (Gen.iso19111.wkt_import.EARTH_RADIUS (α := α) : α)) then
    return "Earth"
  match (self.db, name.isEmpty) with
  | (some db, false) =>
    for (body, axis) in Gen.iso19111.factory.DatabaseContext.ellipsoid_bodies_named (α := α) db name do
      if (Num.abs (semi_major - axis)) < ((Gen.iso19111.wkt_import.BODY_RELATIVE (α := α) : α) * (Num.max (Num.abs semi_major) (1.0 : α))) then
        return body
  | _ =>
    pure ()
  return (Gen.iso19111.projstring.guess_body_in (α := α)) semi_major self.db

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_ellipsoid {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Ellipsoid α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  if (Int.ofNat node.children.size) < (3 : Int) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("not enough children in " ++ node.value ++ " node"))
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self node Gen.iso19111.model.UnitKind.Linear
  self := t'2
  let mut unit := t'1.getD (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
  if unit.kind = Gen.iso19111.model.UnitKind.Unknown then
    unit := ({ unit with kind := Gen.iso19111.model.UnitKind.Linear } : (Gen.iso19111.model.UnitOfMeasure α))
  let t'3 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx node.children (1 : Int))
  let semi_major := t'3
  let mut t'4 : α := default
  if (Rs.idx node.children (2 : Int)).value = "\"inf\"" then
    let t'6 ← Gen.iso19111.wkt_import.WktParser.recover (α := α) self "Inverse flattening = \"inf\" is not conformant, but understood"
    self := t'6
    t'4 := (0.0 : α)
  else
    let t'7 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx node.children (2 : Int))
    t'4 := t'7
  let inverse := t'4
  let (t'8, t'9) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'9
  let mut props := t'8
  if props.name.isEmpty = true then
    props := ({ props with name := "unnamed" } : (Gen.iso19111.wkt_import.Props α))
  for child in Rs.slice node.children (3 : Int) (Int.ofNat node.children.size) do
    let keyword := child.value
    if (((((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "UNIT") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "LENGTHUNIT") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "AUTHORITY") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "ID") = true) then
      continue
    let t'11 ← Gen.iso19111.wkt_import.WktParser.grammar (α := α) self ("not required number of children in " ++ node.value ++ " node")
    self := t'11
    break
  let si := semi_major * unit.factor
  if ¬ (si > (0.0 : α)) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Invalid ellipsoid parameters")
  let flattening := if Num.eq inverse (0.0 : α) then (0.0 : α) else ((1.0 : α) / inverse)
  let eccentricity := flattening * ((2.0 : α) - flattening)
  if (eccentricity < (0.0 : α)) ∨ (eccentricity ≥ (1.0 : α)) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Invalid ellipsoid parameters")
  let body := Gen.iso19111.wkt_import.WktParser.guess_body (α := α) self si props.name
  return (({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, semi_major := ({ value := semi_major, unit := unit } : (Gen.iso19111.model.Measure α)), inverse_flattening := some inverse, semi_minor := none, body := body } : (Gen.iso19111.model.Ellipsoid α)), self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_ensemble {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (meridian : (Option (Gen.iso19111.model.PrimeMeridian α))) (body : Gen.iso19111.wkt_import.EnsembleBody) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.DatumEnsemble α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let ellipsoid_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["ELLIPSOID", "SPHEROID"]
  if (body = Gen.iso19111.wkt_import.EnsembleBody.Ellipsoid) ∧ (ellipsoid_node.isNone = true) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing ELLIPSOID")
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let props := t'1
  let mut t'3 : (Option (Gen.iso19111.model.Ellipsoid α)) := default
  match ellipsoid_node with
  | some ellipsoid_node'4 =>
    let (t'6, t'7) ← Gen.iso19111.wkt_import.WktParser.build_ellipsoid (α := α) self ellipsoid_node'4
    self := t'7
    t'3 := some t'6
  | _ =>
    t'3 := none
  let ellipsoid := t'3
  let mut members : (Array (Gen.iso19111.model.Datum α)) := #[]
  for child in Gen.iso19111.wkt_import.WktNode.children_named (α := α) node "MEMBER" do
    if child.children.isEmpty = true then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Invalid MEMBER node")
    let (t'9, t'10) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self child
    self := t'10
    let member_props := t'9
    if body = Gen.iso19111.wkt_import.EnsembleBody.Ellipsoid then
      let t'11 ← Rs.okOr ellipsoid ((Gen.iso19111.wkt_import.invalid (α := α)) "missing ELLIPSOID")
      let ellipsoid'12 := t'11
      members := members.push (Gen.iso19111.model.Datum.Geodetic ({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) member_props, ellipsoid := ellipsoid'12, prime_meridian := meridian.getD (Gen.iso19111.wkt_import.greenwich (α := α)), frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.GeodeticReferenceFrame α)))
    else
      members := members.push (Gen.iso19111.model.Datum.Vertical ({ realization_method := none, identified := Gen.iso19111.wkt_import.Props.identified (α := α) member_props, wkt1_type := "2005", frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.VerticalReferenceFrame α)))
  if members.isEmpty = true then
    let t'13 ← Rs.okOr self.db ((Gen.iso19111.wkt_import.invalid (α := α)) ("Datum ensemble '" ++ props.name ++ "' has no explicit member specified and no connection to database"))
    let db := t'13
    let table := if body = Gen.iso19111.wkt_import.EnsembleBody.Vertical then "vertical_datum" else "geodetic_datum"
    let some (auth, code) := Gen.iso19111.factory.DatabaseContext.ensemble_by_name (α := α) db props.name table
      | throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("No entry for datum ensemble '" ++ props.name ++ "' in database, and no explicit member specified"))
    let t'14 ← Gen.iso19111.factory.AuthorityFactory.create_datum_ensemble (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db auth) code
    let loaded := t'14
    members := Gen.iso19111.model.DatumEnsemble.members' (α := α) loaded
  let some accuracy_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["ENSEMBLEACCURACY"]
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing ENSEMBLEACCURACY")
  if accuracy_node.children.isEmpty = true then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing ENSEMBLEACCURACY")
  let t'15 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx accuracy_node.children (0 : Int))
  let accuracy := t'15
  let t'16 ← (Gen.iso19111.model.DatumEnsemble.create (α := α)) props.name members accuracy
  let mut ensemble := t'16
  ensemble := ({ ensemble with identified := ({ ensemble.identified with identifiers := props.identifiers } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.DatumEnsemble α))
  ensemble := ({ ensemble with identified := ({ ensemble.identified with remarks := props.remarks } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.DatumEnsemble α))
  ensemble := ({ ensemble with accuracy_text := some (Rs.idx accuracy_node.children (0 : Int)).value } : (Gen.iso19111.model.DatumEnsemble α))
  return (ensemble, self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_geodetic_datum {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (meridian : (Gen.iso19111.model.PrimeMeridian α)) (dynamic : (Option Gen.iso19111.wkt_import.WktNode)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let mut meridian := meridian
  let some ellipsoid_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["ELLIPSOID", "SPHEROID"]
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing ELLIPSOID")
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let mut props := t'1
  let raw_name := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx node.children (0 : Int))
  let mut name_set := false
  let mut name_has_meridian := false
  let esri_datum := (Rs.startsWith raw_name (Rs.pStr "D_")) || self.esri
  if raw_name = "WGS_1984" then
    props := ({ props with name := "World Geodetic System 1984" } : (Gen.iso19111.wkt_import.Props α))
    name_set := true
  else
    match (Gen.iso19111.wkt_import.former_datum_name (α := α)) raw_name with
    | some former =>
      props := ({ props with name := former } : (Gen.iso19111.wkt_import.Props α))
      name_set := true
    | _ =>
      pure ()
  if (¬ (name_set = true)) ∧ (((Rs.startsWith raw_name (Rs.pStr "D_")) = true) ∨ (self.esri = true)) then
    self := ({ self with esri := true } : (Gen.iso19111.wkt_import.WktParser α))
    let mut t'3 : (String × String × String) := default
    match raw_name with
    | "D_WGS_1984" =>
      t'3 := ("World Geodetic System 1984", "EPSG", "6326")
    | "D_ETRS_1989" =>
      t'3 := ("European Terrestrial Reference System 1989", "EPSG", "6258")
    | "D_unknown" =>
      t'3 := ("unknown", "", "")
    | "D_Unknown_based_on_WGS_84_ellipsoid" =>
      t'3 := ("Unknown based on WGS 84 ellipsoid", "", "")
    | _ =>
      match Gen.iso19111.wkt_import.WktParser.alias (α := α) self raw_name "geodetic_datum" with
      | some (official, auth, code) =>
        let mut official'9 := official
        if (Gen.iso19111.model.PrimeMeridian.name (α := α) meridian) ≠ "Greenwich" then
          let with_pm := official'9 ++ " (" ++ (Gen.iso19111.model.PrimeMeridian.name (α := α) meridian) ++ ")"
          if ((Option.map (fun (db : (Gen.iso19111.factory.DatabaseContext α)) => Gen.iso19111.factory.DatabaseContext.known_geodetic_datum_name (α := α) db with_pm) self.db).getD false) = true then
            official'9 := with_pm
            name_has_meridian := true
        t'3 := (official'9, auth, code)
      | _ =>
        match ((Rs.stripPrefix raw_name (Rs.pStr "D_")).bind (fun (rest : String) => (do
                let t'10 ← self.db
                Gen.iso19111.factory.DatabaseContext.geodetic_datum_equivalent (α := α) t'10 rest))) with
        | some found =>
          t'3 := found
        | _ =>
          t'3 := (raw_name, "", "")
    let (renamed, auth, code) := t'3
    props := ({ props with name := renamed } : (Gen.iso19111.wkt_import.Props α))
    if (¬ (auth.isEmpty = true)) ∧ (props.identifiers.isEmpty = true) then
      props := ({ props with identifiers := props.identifiers.push ((Gen.iso19111.model.Identifier.new (α := α)) auth code) } : (Gen.iso19111.wkt_import.Props α))
  if ((¬ (name_set = true)) ∧ (¬ (esri_datum = true))) ∧ ((Rs.contains raw_name (Rs.pChar '_')) = true) then
    match self.db with
    | some db =>
      match Gen.iso19111.factory.DatabaseContext.geodetic_datum_equivalent (α := α) db raw_name with
      | some (official, auth, code) =>
        props := ({ props with name := official } : (Gen.iso19111.wkt_import.Props α))
        if (props.identifiers.isEmpty = true) ∧ (¬ (auth.isEmpty = true)) then
          props := ({ props with identifiers := props.identifiers.push ((Gen.iso19111.model.Identifier.new (α := α)) auth code) } : (Gen.iso19111.wkt_import.Props α))
      | _ =>
        pure ()
    | _ =>
      pure ()
  match self.db.filter (fun (_ : (Gen.iso19111.factory.DatabaseContext α)) => !name_has_meridian) with
  | some db =>
    match props.identifiers.find? (fun (identifier : Gen.iso19111.model.Identifier) => Rs.eqIgnoreCase (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) "EPSG") with
    | some id' =>
      match Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) id')) (Gen.iso19111.model.Identifier.code' (α := α) id') with
      | .ok loaded =>
        if ((Rs.contains raw_name (Rs.pChar '_')) = true) ∨ (((Gen.iso19111.wkt_import.canonical_name (α := α)) props.name) = ((Gen.iso19111.wkt_import.canonical_name (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) loaded))) then
          props := ({ props with name := Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) loaded } : (Gen.iso19111.wkt_import.Props α))
      | _ =>
        pure ()
    | _ =>
      pure ()
  | _ =>
    pure ()
  let (t'13, t'14) ← Gen.iso19111.wkt_import.WktParser.build_ellipsoid (α := α) self ellipsoid_node
  self := t'14
  let ellipsoid := t'13
  if ((Gen.iso19111.model.Ellipsoid.celestial_body (α := α) ellipsoid) ≠ "Earth") ∧ ((Gen.iso19111.model.PrimeMeridian.name (α := α) meridian) = "Greenwich") then
    meridian := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) "Reference meridian", longitude := ({ value := (0.0 : α), unit := Gen.iso19111.model.UnitOfMeasure.degree (α := α) } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.PrimeMeridian α))
  let t'16 ← Gen.iso19111.wkt_import.WktParser.read_towgs84 (α := α) self node
  self := t'16
  match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["EXTENSION"] with
  | some extension =>
    if ((Int.ofNat extension.children.size) = (2 : Int)) ∧ (((Gen.iso19111.wkt_import.ci_eq (α := α)) ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx extension.children (0 : Int))) "PROJ4_GRIDS") = true) then
      self := ({ self with grids := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx extension.children (1 : Int)) } : (Gen.iso19111.wkt_import.WktParser α))
  | _ =>
    pure ()
  let mut identified := Gen.iso19111.wkt_import.Props.identified (α := α) props
  let (t'17, t'18) ← Gen.iso19111.wkt_import.WktParser.anchor_of (α := α) self node
  self := t'18
  identified := ({ identified with anchor := t'17 } : (Gen.iso19111.model.Identified α))
  let (t'19, t'20) ← Gen.iso19111.wkt_import.WktParser.anchor_epoch_of (α := α) self node
  self := t'20
  identified := ({ identified with anchor_epoch := t'19 } : (Gen.iso19111.model.Identified α))
  let mut t'21 : ((Option α) × (Option String)) := default
  match dynamic with
  | some dynamic'22 =>
    let (t'24, t'25) ← Gen.iso19111.wkt_import.WktParser.parse_dynamic (α := α) self dynamic'22
    self := t'25
    let (epoch, model) := t'24
    t'21 := (some epoch, model)
  | _ =>
    t'21 := (none, none)
  let (frame_epoch, deformation_model) := t'21
  return (Gen.iso19111.wkt_import.WktObject.GeodeticDatum ({ identified := identified, ellipsoid := ellipsoid, prime_meridian := meridian, frame_epoch := frame_epoch, deformation_model := deformation_model } : (Gen.iso19111.model.GeodeticReferenceFrame α)), self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_vertical {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.VerticalCRS α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  self := ({ self with vertical_grids := "" } : (Gen.iso19111.wkt_import.WktParser α))
  let datum_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["VDATUM", "VERT_DATUM", "VERTICALDATUM", "VRF"]
  let ensemble_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["ENSEMBLE"]
  let geodetic_in_vertcs := if ((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "VERTCS") = true then (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["DATUM"]) else none
  if ((datum_node.isNone = true) ∧ (ensemble_node.isNone = true)) ∧ (geodetic_in_vertcs.isNone = true) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Missing VDATUM or ENSEMBLE node")
  if ((Gen.iso19111.wkt_import.WktNode.children_named (α := α) node "PARAMETER").any (fun (parameter : Gen.iso19111.wkt_import.WktNode) => (decide ((Int.ofNat parameter.children.size) = (2 : Int))) && (decide ((Rs.idx parameter.children (0 : Int)).value = "\"Vertical_Shift\"")))) = true then
    self := ({ self with esri := true } : (Gen.iso19111.wkt_import.WktParser α))
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let mut props := t'1
  if (self.esri = true) ∨ (self.maybe_esri = true) then
    match Gen.iso19111.wkt_import.WktParser.alias (α := α) self props.name "vertical_crs" with
    | some (official, _, _) =>
      props := ({ props with name := official } : (Gen.iso19111.wkt_import.Props α))
    | _ =>
      pure ()
  let dynamic := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["DYNAMIC"]
  let cs_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]
  let mut t'3 : (Option (Gen.iso19111.model.VerticalReferenceFrame α)) := default
  match geodetic_in_vertcs with
  | some datum_node'4 =>
    let (t'6, t'7) ← Gen.iso19111.wkt_import.WktParser.build_geodetic_datum (α := α) self datum_node'4 (Gen.iso19111.wkt_import.greenwich (α := α)) none
    self := t'7
    let built := t'6
    let Gen.iso19111.wkt_import.WktObject.GeodeticDatum frame := built
      | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "VERTCS DATUM is not a geodetic datum")
    t'3 := some ({ realization_method := none, identified := (Gen.iso19111.model.Identified.named (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame), wkt1_type := "2002", frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.VerticalReferenceFrame α))
  | _ =>
    match datum_node with
    | some datum_node'9 =>
      match (Gen.iso19111.wkt_import.proj4_grids_of (α := α)) datum_node'9 with
      | some grids =>
        self := ({ self with vertical_grids := grids } : (Gen.iso19111.wkt_import.WktParser α))
      | _ =>
        pure ()
      let (t'11, t'12) ← Gen.iso19111.wkt_import.WktParser.build_vertical_datum (α := α) self datum_node'9 dynamic
      self := t'12
      t'3 := some t'11
    | _ =>
      t'3 := none
  let datum := t'3
  let mut t'14 : (Option (Gen.iso19111.model.DatumEnsemble α)) := default
  match ensemble_node with
  | some ensemble_node'15 =>
    let (t'17, t'18) ← Gen.iso19111.wkt_import.WktParser.build_ensemble (α := α) self ensemble_node'15 none Gen.iso19111.wkt_import.EnsembleBody.Vertical
    self := t'18
    t'14 := some t'17
  | _ =>
    t'14 := none
  let ensemble := t'14
  let (t'20, t'21) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self cs_node node (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  self := t'21
  let cs := t'20
  let Gen.iso19111.model.CoordinateSystem.Vertical coordinate_system := cs
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "vertical CS expected")
  let mut coordinate_system := coordinate_system
  if (((Option.map (fun (d : (Gen.iso19111.model.VerticalReferenceFrame α)) => decide (d.wkt1_type = "2002")) datum).getD false) = true) ∧ ((Gen.iso19111.model.Axis.direction' (α := α) coordinate_system.axis) = "up") then
    let unit := Gen.iso19111.model.Axis.unit' (α := α) coordinate_system.axis
    coordinate_system := ({ coordinate_system with axis := (Gen.iso19111.model.Axis.new (α := α)) "ellipsoidal height" "h" "up" unit } : (Gen.iso19111.model.VerticalCS α))
  let mut geoid_models : (Array (Gen.iso19111.model.GeoidModel α)) := #[]
  let mut datum'22 := datum
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "VERT_CS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "VERTCS") = true) then
    match (Gen.iso19111.wkt_import.las_geoid_name (α := α)) props.name self.compound_geographic_name with
    | some geoid =>
      let t'24 := Gen.iso19111.wkt_import.WktParser.apply_las_vertical (α := α) self props coordinate_system.axis
      props := t'24
      datum'22 := some ({ realization_method := none, identified := Gen.iso19111.model.Identified.with_id (α := α) ((Gen.iso19111.model.Identified.named (α := α)) "North American Vertical Datum 1988") "EPSG" "5103", wkt1_type := "2005", frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.VerticalReferenceFrame α))
      geoid_models := geoid_models.push ({ name := Rs.upper geoid, identifiers := #[], interpolation_crs := none, accuracy := none } : (Gen.iso19111.model.GeoidModel α))
    | _ =>
      pure ()
  if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["GEOIDMODEL"]).isSome = true then
    geoid_models := #[]
  for model in Gen.iso19111.wkt_import.WktNode.children_named (α := α) node "GEOIDMODEL" do
    if model.children.isEmpty = true then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in GEOIDMODEL node")
    let (t'25, t'26) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self model
    self := t'26
    let props'27 := t'25
    geoid_models := geoid_models.push ({ name := props'27.name, identifiers := props'27.identifiers, interpolation_crs := none, accuracy := none } : (Gen.iso19111.model.GeoidModel α))
  return (({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, datum := datum'22, ensemble := ensemble, coordinate_system := coordinate_system, geoid_models := geoid_models } : (Gen.iso19111.model.VerticalCRS α)), self)

end ProjModel

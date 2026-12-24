-- Written by formal/extract from src/iso19111/wkt_import.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound.s02
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.esri_parammap.s00
import ProjModel.Gen.iso19111.esri_parammap.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt_import.niche.s02
import ProjModel.Gen.iso19111.wkt_import.s00
import ProjModel.Gen.iso19111.wkt_import.s01
import ProjModel.Gen.iso19111.wkt_import.s02
import ProjModel.Gen.iso19111.wkt_import.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.wkt_import.WktParser (α : Type) where
  strict : Bool
  id_conflict : Gen.iso19111.wkt_import.IdConflict
  db : (Option (Gen.iso19111.factory.DatabaseContext α))
  esri : Bool
  maybe_esri : Bool
  warnings : (Array String)
  grammar_errors : (Array String)
  grammar_error_bytes : (Array (Array Int))
  failure_bytes : (Option (Array Int))
  towgs84 : (Array α)
  grids : String
  vertical_grids : String
  compound_geographic_name : (Option String)
  compound_geographic : (Option (Gen.iso19111.model.GeographicCRS α))
deriving Inhabited

def Gen.iso19111.wkt_import.WktParser.anchor_of {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Option String) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some anchor := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["ANCHOR"]
    | return (none, self)
  if (Int.ofNat anchor.children.size) = (1 : Int) then
    return (some ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx anchor.children (0 : Int))), self)
  else
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in ANCHOR node")

def Gen.iso19111.wkt_import.WktParser.alias {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (name : String) (table : String) : (Option (String × String × String)) := do
  let t'1 ← self.db
  Gen.iso19111.factory.DatabaseContext.official_from_alias (α := α) t'1 name table "ESRI"

def Gen.iso19111.wkt_import.WktParser.recover {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (message : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt_import.WktParser α)) := do
  let mut self := self
  let message'1 := message
  if self.strict = true then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) message'1)
  else
    self := ({ self with warnings := self.warnings.push message'1 } : (Gen.iso19111.wkt_import.WktParser α))
    return self

def Gen.iso19111.wkt_import.WktParser.build_unit {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (kind : Gen.iso19111.model.UnitKind) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.UnitOfMeasure α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let mut kind := kind
  if ((Int.ofNat node.children.size) < (2 : Int)) ∧ (kind ≠ Gen.iso19111.model.UnitKind.Time) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("not enough children in " ++ node.value ++ " node"))
  if node.children.isEmpty = true then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("not enough children in " ++ node.value ++ " node"))
  let mut unit_name := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx node.children (0 : Int))
  let mut t'1 : α := default
  if (Int.ofNat node.children.size) ≥ (2 : Int) then
    let t'2 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx node.children (1 : Int))
    t'1 := t'2
  else
    t'1 := (0.0 : α)
  let mut factor := t'1
  let mut code_space : String := ""
  let mut code : String := ""
  match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["ID", "AUTHORITY"] with
  | some id' =>
    if (Int.ofNat id'.children.size) ≥ (2 : Int) then
      code_space := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx id'.children (0 : Int))
      code := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx id'.children (1 : Int))
    else
      let t'4 ← Gen.iso19111.wkt_import.WktParser.recover (α := α) self ("not enough children in " ++ id'.value ++ " node")
      self := t'4
  | _ =>
    pure ()
  if kind = Gen.iso19111.model.UnitKind.Unknown then
    if (((Gen.iso19111.wkt_import.ci_eq (α := α)) unit_name "METER") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) unit_name "METRE") = true) then
      kind := Gen.iso19111.model.UnitKind.Linear
      unit_name := "metre"
      if code_space.isEmpty = true then
        code_space := "EPSG"
        code := "9001"
    else
      if (((Gen.iso19111.wkt_import.ci_eq (α := α)) unit_name "DEGREE") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) unit_name "GRAD") = true) then
        kind := Gen.iso19111.model.UnitKind.Angular
  if self.esri = true then
    match Gen.iso19111.wkt_import.WktParser.alias (α := α) self unit_name "unit_of_measure" with
    | some (official, auth, alias_code) =>
      unit_name := official
      code_space := auth
      code := alias_code
    | _ =>
      pure ()
  if (Num.abs (factor - (Gen.iso19111.wkt_import.DEGREE_SI (α := α) : α))) < ((Gen.iso19111.wkt_import.REL_UNIT (α := α) : α) * (Num.abs factor)) then
    factor := (Gen.iso19111.wkt_import.DEGREE_SI (α := α) : α)
  else
    if (Num.abs (factor - (Gen.iso19111.wkt_import.US_FOOT (α := α) : α))) < ((Gen.iso19111.wkt_import.REL_UNIT (α := α) : α) * (Num.abs factor)) then
      factor := (Gen.iso19111.wkt_import.US_FOOT (α := α) : α)
  return (({ name := unit_name, factor := factor, kind := kind, code_space := code_space, code := code } : (Gen.iso19111.model.UnitOfMeasure α)), self)

def Gen.iso19111.wkt_import.WktParser.build_vertical_extent {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.VerticalExtent α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  if ((Int.ofNat node.children.size) < (2 : Int)) ∨ ((Int.ofNat node.children.size) > (3 : Int)) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not the required number of children in VERTICALEXTENT node")
  let t'1 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx node.children (0 : Int))
  let minimum := t'1
  let t'2 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx node.children (1 : Int))
  let maximum := t'2
  let mut t'3 : (Gen.iso19111.model.UnitOfMeasure α) := default
  match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["LENGTHUNIT", "UNIT"] with
  | some unit =>
    let (t'4, t'5) ← Gen.iso19111.wkt_import.WktParser.build_unit (α := α) self unit Gen.iso19111.model.UnitKind.Linear
    self := t'5
    t'3 := t'4
  | none =>
    t'3 := Gen.iso19111.model.UnitOfMeasure.metre (α := α)
  let unit := t'3
  return (({ minimum := minimum, maximum := maximum, unit := unit } : (Gen.iso19111.model.VerticalExtent α)), self)

def Gen.iso19111.wkt_import.WktParser.build_domain {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Option (Gen.iso19111.model.ObjectDomain α)) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let scope := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["SCOPE"]
  let area := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["AREA"]
  let bbox := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BBOX"]
  let vertical := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["VERTICALEXTENT"]
  let temporal := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["TIMEEXTENT"]
  if ((((scope.isNone = true) ∧ (area.isNone = true)) ∧ (bbox.isNone = true)) ∧ (vertical.isNone = true)) ∧ (temporal.isNone = true) then
    return (none, self)
  let scope'3 := Option.map (fun (node'2 : Gen.iso19111.wkt_import.WktNode) => (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx node'2.children (0 : Int))) (scope.filter (fun (node'1 : Gen.iso19111.wkt_import.WktNode) => decide ((Int.ofNat node'1.children.size) = (1 : Int))))
  let mut t'4 : (Option String) := default
  let t'5 := area
  match t'5 with
  | some node'6 =>
    if ((Int.ofNat node'6.children.size) = (1 : Int)) then
      t'4 := some ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx node'6.children (0 : Int)))
    else
      match t'5 with
      | some _ =>
        throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not the required number of children in AREA node")
      | none =>
        t'4 := none
      | _ =>
        throw default
  | _ =>
    match t'5 with
    | some _ =>
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not the required number of children in AREA node")
    | none =>
      t'4 := none
    | _ =>
      throw default
  let area'12 := t'4
  let mut t'13 : ((Option α) × (Option α) × (Option α) × (Option α)) := default
  match bbox with
  | some bbox'14 =>
    if (Int.ofNat bbox'14.children.size) ≠ (4 : Int) then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not the required number of children in BBOX node")
    let t'16 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx bbox'14.children (0 : Int))
    let south := t'16
    let t'17 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx bbox'14.children (1 : Int))
    let west := t'17
    let t'18 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx bbox'14.children (2 : Int))
    let north := t'18
    let t'19 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx bbox'14.children (3 : Int))
    let east := t'19
    if (south > north) ∨ ((west > east) ∧ (¬ ((west > (0.0 : α)) ∧ (east < (0.0 : α))))) then
      pure ()
    if south > north then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Invalid BBOX node")
    t'13 := (some south, some west, some north, some east)
  | _ =>
    t'13 := (none, none, none, none)
  let (south, west, north, east) := t'13
  let mut t'21 : (Option (Gen.iso19111.model.VerticalExtent α)) := default
  match vertical with
  | some node'22 =>
    let (t'24, t'25) ← Gen.iso19111.wkt_import.WktParser.build_vertical_extent (α := α) self node'22
    self := t'25
    t'21 := some t'24
  | none =>
    t'21 := none
  let vertical'27 := t'21
  let mut t'28 : (Option Gen.iso19111.model.TemporalExtent) := default
  let t'29 := temporal
  match t'29 with
  | some node'30 =>
    if ((Int.ofNat node'30.children.size) = (2 : Int)) then
      t'28 := some ({ start := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx node'30.children (0 : Int)), stop := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx node'30.children (1 : Int)) } : Gen.iso19111.model.TemporalExtent)
    else
      match t'29 with
      | some _ =>
        throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not the required number of children in TIMEEXTENT node")
      | none =>
        t'28 := none
      | _ =>
        throw default
  | _ =>
    match t'29 with
    | some _ =>
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not the required number of children in TIMEEXTENT node")
    | none =>
      t'28 := none
    | _ =>
      throw default
  let temporal'36 := t'28
  return (some ({ scope := scope'3, area := area'12, south := south, west := west, north := north, east := east, vertical := vertical'27, temporal := temporal'36 } : (Gen.iso19111.model.ObjectDomain α)), self)

def Gen.iso19111.wkt_import.WktParser.build_id {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (parent : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identifier × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  if (Int.ofNat node.children.size) < (2 : Int) then
    let t'2 ← Gen.iso19111.wkt_import.WktParser.recover (α := α) self ("not enough children in " ++ node.value ++ " node")
    self := t'2
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("not enough children in " ++ node.value ++ " node"))
  let mut code_space := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx node.children (0 : Int))
  let mut code := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx node.children (1 : Int))
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) parent.value "CONVERSION") = true) ∧ (((Gen.iso19111.wkt_import.ci_eq (α := α)) code_space "EPSG") = true) then
    match Option.map (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.getO parent.children 0) with
    | some name =>
      let prefix' := "UTM zone "
      if (((Rs.slen name) > (Rs.slen prefix')) ∧ ((decide ((Rs.slice (Rs.bytes name) (0 : Int) (Rs.slen prefix')).map Rs.lowerI = (Rs.bytes prefix').map Rs.lowerI)) = true)) ∧ ((Rs.contains name (Rs.pChar 'S')) = true) then
        let digits := String.ofList (Rs.takeWhileA (fun (x__ : Char) => Rs.isDigit (Rs.cp x__)) (Rs.chars (Rs.sliceStr name (Rs.slen prefix') (Rs.slen name)))).toList
        let t'3 := Rs.parseInt 0 (2 ^ 32 - 1) digits
        match t'3 with
        | .ok part__5 =>
          if ((1 : Int) ≤ part__5 ∧ part__5 ≤ (60 : Int)) then
            let zone := part__5
            code := toString ((16100 : Int) + zone)
          else
            match t'3 with
            | _ =>
              pure ()
        | _ =>
          match t'3 with
          | _ =>
            pure ()
    | _ =>
      pure ()
  let mut version_kept : (Option String) := none
  if ((Int.ofNat node.children.size) ≥ (3 : Int)) ∧ ((Rs.idx node.children (2 : Int)).children.isEmpty = true) then
    let version := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx node.children (2 : Int))
    let rewritten := self.db.bind (fun (db : (Gen.iso19111.factory.DatabaseContext α)) => Gen.iso19111.factory.DatabaseContext.versioned_authority (α := α) db code_space version)
    match rewritten with
    | some versioned =>
      code_space := versioned
    | _ =>
      if ¬ (version.isEmpty = true) then
        version_kept := some version
  let mut identifier := (Gen.iso19111.model.Identifier.new (α := α)) code_space code
  match version_kept with
  | some version =>
    identifier := Gen.iso19111.model.Identifier.with_version (α := α) identifier version
  | _ =>
    pure ()
  return (identifier, self)

def Gen.iso19111.wkt_import.WktParser.properties {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (name_in_node : Gen.iso19111.wkt_import.NameInNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.Props α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let mut identifiers : (Array Gen.iso19111.model.Identifier) := #[]
  for child in node.children do
    if (((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "ID") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "AUTHORITY") = true) then
      if (Int.ofNat child.children.size) ≥ (2 : Int) then
        let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_id (α := α) self child node
        self := t'2
        identifiers := identifiers.push t'1
      else
        let t'4 ← Gen.iso19111.wkt_import.WktParser.recover (α := α) self ("not enough children in " ++ child.value ++ " node")
        self := t'4
  let mut name : String := ""
  let mut deprecated := false
  if name_in_node = Gen.iso19111.wkt_import.NameInNode.Present then
    if node.children.isEmpty = true then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("not enough children in " ++ node.value ++ " node"))
    name := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx node.children (0 : Int))
    match Rs.stripSuffix name (Rs.pStr " (deprecated)") with
    | some stripped =>
      name := stripped
      deprecated := true
    | _ =>
      pure ()
    if identifiers.isEmpty = true then
      match Rs.find name (Rs.pStr " (EPSG ID ") with
      | some pos =>
        if (Rs.endsWith name (Rs.pChar ')')) = true then
          let code := Rs.sliceStr name (pos + (Rs.slen " (EPSG ID ")) ((Rs.slen name) - (1 : Int))
          name := if pos < Rs.slen name then Rs.sliceStr name 0 pos else name
          identifiers := identifiers.push ((Gen.iso19111.model.Identifier.new (α := α)) "EPSG" code)
      | _ =>
        pure ()
    if ((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "GEOGCS") = true then
      match Rs.stripPrefix name (Rs.pStr "GCS_") with
      | some rest =>
        self := ({ self with esri := true } : (Gen.iso19111.wkt_import.WktParser α))
        if name = "GCS_WGS_1984" then
          name := "WGS 84"
        else
          if name = "GCS_unknown" then
            name := "unknown"
          else
            match Gen.iso19111.wkt_import.WktParser.alias (α := α) self name "geodetic_crs" with
            | some (official, _, _) =>
              name := official
            | _ =>
              if rest.isEmpty = true then
                name := "unknown"
      | _ =>
        pure ()
    else
      if ((self.esri = true) ∧ (((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "SPHEROID") = true)) ∧ (name = "WGS_1984") then
        name := "WGS 84"
        if identifiers.isEmpty = true then
          identifiers := identifiers.push ((Gen.iso19111.model.Identifier.new (α := α)) "EPSG" "7030")
      else
        if (self.esri = true) ∧ (((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "SPHEROID") = true) then
          match Gen.iso19111.wkt_import.WktParser.alias (α := α) self name "ellipsoid" with
          | some (official, auth, code) =>
            name := official
            if (identifiers.isEmpty = true) ∧ (¬ (auth.isEmpty = true)) then
              identifiers := identifiers.push ((Gen.iso19111.model.Identifier.new (α := α)) auth code)
          | _ =>
            pure ()
  let mut remarks : String := ""
  match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["REMARK"] with
  | some remark =>
    if (Int.ofNat remark.children.size) = (1 : Int) then
      remarks := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx remark.children (0 : Int))
    else
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not the required number of children in REMARK node")
  | _ =>
    pure ()
  let mut domains : (Array (Gen.iso19111.model.ObjectDomain α)) := #[]
  for child in Gen.iso19111.wkt_import.WktNode.children_named (α := α) node "USAGE" do
    let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.build_domain (α := α) self child
    self := t'6
    match t'5 with
    | some domain =>
      domains := domains.push domain
    | _ =>
      pure ()
  if domains.isEmpty = true then
    let (t'7, t'8) ← Gen.iso19111.wkt_import.WktParser.build_domain (α := α) self node
    self := t'8
    match t'7 with
    | some domain =>
      domains := domains.push domain
    | _ =>
      pure ()
  let version := (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["VERSION"]).bind (fun (version : Gen.iso19111.wkt_import.WktNode) => Option.map (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.getO version.children 0))
  let extension_proj4 : String := if (#["GEOGCS", "GEOCCS", "PROJCS"].any (fun (keyword : String) => (Gen.iso19111.wkt_import.ci_eq (α := α)) node.value keyword)) = true then ((Option.map (fun (extension : Gen.iso19111.wkt_import.WktNode) => (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx extension.children (1 : Int))) ((Gen.iso19111.wkt_import.WktNode.child (α := α) node #["EXTENSION"]).filter (fun (extension : Gen.iso19111.wkt_import.WktNode) => (decide ((Int.ofNat extension.children.size) = (2 : Int))) && ((Gen.iso19111.wkt_import.ci_eq (α := α)) ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx extension.children (0 : Int))) "PROJ4")))).getD default) else ""
  return (({ name := name, identifiers := identifiers, remarks := remarks, deprecated := deprecated, domains := domains, version := version, extension_proj4 := extension_proj4 } : (Gen.iso19111.wkt_import.Props α)), self)

def Gen.iso19111.wkt_import.WktParser.build_properties_without_name {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.Props α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let t'3 := Gen.iso19111.wkt_import.WktParser.properties (α := α) self node Gen.iso19111.wkt_import.NameInNode.Absent
  match t'3 with
  | .ok (t'1, t'2) =>
    self := t'2
  | .error _ => pure ()
  let t'4 ← Except.map (fun x => x.1) t'3
  return (t'4, self)

def Gen.iso19111.wkt_import.WktParser.build_properties {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.Props α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let t'3 := Gen.iso19111.wkt_import.WktParser.properties (α := α) self node Gen.iso19111.wkt_import.NameInNode.Present
  match t'3 with
  | .ok (t'1, t'2) =>
    self := t'2
  | .error _ => pure ()
  let t'4 ← Except.map (fun x => x.1) t'3
  return (t'4, self)

def Gen.iso19111.wkt_import.WktParser.unit_in {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (kind : Gen.iso19111.model.UnitKind) : (Except Gen.iso19111.model.FactoryError ((Option (Gen.iso19111.model.UnitOfMeasure α)) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  for (keyword, found) in #[("LENGTHUNIT", Gen.iso19111.model.UnitKind.Linear), ("ANGLEUNIT", Gen.iso19111.model.UnitKind.Angular), ("SCALEUNIT", Gen.iso19111.model.UnitKind.Scale), ("TIMEUNIT", Gen.iso19111.model.UnitKind.Time), ("PARAMETRICUNIT", Gen.iso19111.model.UnitKind.Parametric), ("UNIT", kind), ("LINUNIT", Gen.iso19111.model.UnitKind.Linear)] do
    match Gen.iso19111.wkt_import.WktNode.child (α := α) node #[keyword] with
    | some child =>
      let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_unit (α := α) self child found
      self := t'2
      return (some t'1, self)
    | _ =>
      pure ()
  return (none, self)

def Gen.iso19111.wkt_import.WktParser.parameters_of {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (linear : (Gen.iso19111.model.UnitOfMeasure α)) (angular : (Gen.iso19111.model.UnitOfMeasure α)) (syntax' : Gen.iso19111.wkt_import.ParameterSyntax) : (Except Gen.iso19111.model.FactoryError ((Array (Gen.iso19111.model.Parameter α)) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let mut parameters : (Array (Gen.iso19111.model.Parameter α)) := #[]
  for child in node.children do
    if ((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "PARAMETER") = true then
      if (Int.ofNat child.children.size) < (2 : Int) then
        throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in PARAMETER node")
      let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self child
      self := t'2
      let mut props := t'1
      let value_node := Rs.idx child.children (1 : Int)
      let mut t'3 : (Gen.iso19111.model.ParameterValue α) := default
      if (Rs.startsWith value_node.value (Rs.pChar '"')) = true then
        t'3 := Gen.iso19111.model.ParameterValue.String ((Gen.iso19111.wkt_import.strip_quotes (α := α)) value_node)
      else
        let t'4 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.wkt_import.invalid (α := α)) ("unhandled parameter value type : " ++ value_node.value)) ((Gen.iso19111.wkt_import.as_f64 (α := α)) value_node)
        let number := t'4
        let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self child Gen.iso19111.model.UnitKind.Unknown
        self := t'6
        let mut unit := t'5
        let mut number'7 := number
        if unit.isNone = true then
          unit := (Gen.iso19111.wkt_import.guess_parameter_unit (α := α)) props.name linear angular
          if ((syntax' = Gen.iso19111.wkt_import.ParameterSyntax.Wkt) ∧ (props.name = "Scale difference")) ∧ (((Option.map (fun (unit'8 : (Gen.iso19111.model.UnitOfMeasure α)) => (decide (unit'8.kind = Gen.iso19111.model.UnitKind.Scale)) && (decide (Num.eq unit'8.factor (1.0 : α)))) unit).getD false) = true) then
            number'7 := (number'7 - (1.0 : α)) * (1.0e6 : α)
            unit := some ({ name := "parts per million", factor := (1.0e-6 : α), kind := Gen.iso19111.model.UnitKind.Scale, code_space := "EPSG", code := "9202" } : (Gen.iso19111.model.UnitOfMeasure α))
        if syntax' = Gen.iso19111.wkt_import.ParameterSyntax.Abridged then
          let epsg_code := (let t'9 := props.identifiers; (let part__10 := t'9; if ((part__10.size = 1)) ∧ (let id' := Rs.idx part__10 0; (id'.code_space = "EPSG")) then (let id' := Rs.idx part__10 0; (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) id'.code).toOption.getD (0 : Int)) else (match t'9 with | _ => (0 : Int))))
          match (Gen.iso19111.wkt_import.convert_from_abridged (α := α)) props.name number'7 epsg_code with
          | some (code, fixed_unit, converted) =>
            unit := some fixed_unit
            number'7 := converted
            props := ({ props with identifiers := #[(Gen.iso19111.model.Identifier.new (α := α)) "EPSG" (toString code)] } : (Gen.iso19111.wkt_import.Props α))
          | _ =>
            pure ()
        if ((Gen.iso19111.wkt_import.is_interpolation_code_parameter (α := α)) props) = true then
          let t'11 ← Rs.okOr ((Gen.iso19111.wkt_import.interpolation_code (α := α)) number'7) ((Gen.iso19111.wkt_import.invalid (α := α)) "EPSG code for a horizontal or interpolation CRS is not an integer")
          let code := t'11
          t'3 := Gen.iso19111.model.ParameterValue.Integer code
        else
          match unit with
          | some unit'12 =>
            t'3 := Gen.iso19111.model.ParameterValue.Measure ({ value := number'7, unit := unit'12 } : (Gen.iso19111.model.Measure α))
          | _ =>
            t'3 := Gen.iso19111.model.ParameterValue.Measure ({ value := number'7, unit := ({ name := "", factor := (1.0 : α), kind := Gen.iso19111.model.UnitKind.Unknown, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α)) } : (Gen.iso19111.model.Measure α))
      let value := t'3
      let (code_space, code) := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => (id'.code_space, id'.code)) (Rs.getO props.identifiers 0)).getD default
      if props.name.isEmpty = true then
        props := ({ props with name := "unknown" } : (Gen.iso19111.wkt_import.Props α))
      parameters := parameters.push ({ name := props.name, code_space := code_space, code := code, value := value } : (Gen.iso19111.model.Parameter α))
    else
      if ((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "PARAMETERFILE") = true then
        if (Int.ofNat child.children.size) < (2 : Int) then
          throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in PARAMETERFILE node")
        let (t'15, t'16) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self child
        self := t'16
        let props := t'15
        let (code_space, code) := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => (id'.code_space, id'.code)) (Rs.getO props.identifiers 0)).getD default
        parameters := parameters.push ({ name := props.name, code_space := code_space, code := code, value := Gen.iso19111.model.ParameterValue.Filename ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx child.children (1 : Int))) } : (Gen.iso19111.model.Parameter α))
  return (parameters, self)

def Gen.iso19111.wkt_import.WktParser.missing_unit {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (parent : String) (fallback : (Gen.iso19111.model.UnitOfMeasure α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt_import.WktParser α)) := do
  let mut self := self
  let mut message := "buildCS: missing UNIT in " ++ parent
  if ¬ (self.strict = true) then
    if (Gen.iso19111.model.UnitOfMeasure.name' (α := α) fallback) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.UnitOfMeasure.metre (α := α))) then
      message := message ++ ". Assuming metre"
    else
      if (Gen.iso19111.model.UnitOfMeasure.name' (α := α) fallback) = (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))) then
        message := message ++ ". Assuming degree"
  let t'3 := Gen.iso19111.wkt_import.WktParser.recover (α := α) self message
  match t'3 with
  | .ok t'2 =>
    self := t'2
  | .error _ => pure ()
  Except.map (fun _ => ()) t'3
  return self

def Gen.iso19111.wkt_import.WktParser.angular_or_warn {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (fallback : (Gen.iso19111.model.UnitOfMeasure α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.UnitOfMeasure α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self node Gen.iso19111.model.UnitKind.Angular
  self := t'2
  match t'1 with
  | some unit =>
    if unit.kind = Gen.iso19111.model.UnitKind.Angular then
      return (unit, self)
  | _ =>
    pure ()
  let t'4 ← Gen.iso19111.wkt_import.WktParser.missing_unit (α := α) self node.value fallback
  self := t'4
  return (fallback, self)

def Gen.iso19111.wkt_import.WktParser.build_axis {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (unit_in : (Option (Gen.iso19111.model.UnitOfMeasure α))) (unit_kind : Gen.iso19111.model.UnitKind) (frame : Gen.iso19111.wkt_import.AxisFrame) (order : Int) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Axis α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let geocentric := decide (frame = Gen.iso19111.wkt_import.AxisFrame.Geocentric)
  if (Int.ofNat node.children.size) < (2 : Int) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in AXIS node")
  match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["ORDER"] with
  | some order_node =>
    if (Int.ofNat order_node.children.size) ≠ (1 : Int) then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in ORDER node")
    let t'1 ← Except.mapError (fun (_ : Unit) => (Gen.iso19111.wkt_import.invalid (α := α)) ("buildAxis: invalid ORDER value: " ++ (Rs.idx order_node.children (0 : Int)).value)) (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.idx order_node.children (0 : Int)).value)
    let parsed := t'1
    if parsed ≠ order then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("buildAxis: did not get expected ORDER value: " ++ (toString parsed)))
  | _ =>
    pure ()
  let designation := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx node.children (0 : Int))
  let (axis_name, abbreviation) := (Gen.iso19111.wkt_import.split_axis (α := α)) designation
  let mut axis_name := axis_name
  let mut abbreviation := abbreviation
  let dir_token := (Rs.idx node.children (1 : Int)).value
  let mut direction := (Gen.iso19111.wkt_import.canonical_direction (α := α)) dir_token
  if axis_name.isEmpty = true then
    if (direction = (some "geocentricX")) ∧ (abbreviation = "X") then
      axis_name := "Geocentric X"
    else
      if (direction = (some "geocentricY")) ∧ (abbreviation = "Y") then
        axis_name := "Geocentric Y"
      else
        if (direction = (some "geocentricZ")) ∧ (abbreviation = "Z") then
          axis_name := "Geocentric Z"
  if ((direction.isNone = true) ∧ (geocentric = true)) ∧ (axis_name = "Geocentric X") then
    abbreviation := "X"
    direction := some "geocentricX"
  else
    if ((direction.isNone = true) ∧ (geocentric = true)) ∧ (axis_name = "Geocentric Y") then
      abbreviation := "Y"
      direction := some "geocentricY"
    else
      if ((geocentric = true) ∧ (axis_name = "Geocentric Z")) ∧ ((((Gen.iso19111.wkt_import.ci_eq (α := α)) dir_token "NORTH") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) dir_token "OTHER") = true)) then
        abbreviation := "Z"
        direction := some "geocentricZ"
      else
        if (((Gen.iso19111.wkt_import.ci_eq (α := α)) dir_token "OTHER") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) dir_token "UNKNOWN") = true) then
          if ((Gen.iso19111.wkt_import.ci_eq (α := α)) dir_token "UNKNOWN") = true then
            let t'3 ← Gen.iso19111.wkt_import.WktParser.recover (α := α) self "UNKNOWN is not a valid direction name."
            self := t'3
          direction := some "unspecified"
  if abbreviation.isEmpty = true then
    if axis_name = "Easting" then
      abbreviation := "E"
    else
      if axis_name = "Northing" then
        abbreviation := "N"
  let some direction'4 := direction
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("unhandled axis direction: " ++ dir_token))
  let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self node unit_kind
  self := t'6
  let mut unit := t'5
  if unit.isNone = true then
    unit := unit_in
  let mut t'7 : (Gen.iso19111.model.UnitOfMeasure α) := default
  let t'8 := unit
  match t'8 with
  | some unit'9 =>
    t'7 := unit'9
  | none =>
    if (unit_kind = Gen.iso19111.model.UnitKind.Linear) then
      let t'13 ← Gen.iso19111.wkt_import.WktParser.recover (α := α) self "buildCS: missing UNIT in AXIS node. Assuming metre"
      self := t'13
      t'7 := Gen.iso19111.model.UnitOfMeasure.metre (α := α)
    else
      match t'8 with
      | none =>
        if (unit_kind = Gen.iso19111.model.UnitKind.Time) then
          t'7 := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None
        else
          match t'8 with
          | none =>
            if (unit_kind = Gen.iso19111.model.UnitKind.None) then
              t'7 := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (0.0 : α) Gen.iso19111.model.UnitKind.None
            else
              match t'8 with
              | none =>
                throw ((Gen.iso19111.wkt_import.invalid (α := α)) "buildCS: missing UNIT")
              | _ =>
                throw default
          | _ =>
            match t'8 with
            | none =>
              throw ((Gen.iso19111.wkt_import.invalid (α := α)) "buildCS: missing UNIT")
            | _ =>
              throw default
      | _ =>
        match t'8 with
        | none =>
          if (unit_kind = Gen.iso19111.model.UnitKind.None) then
            t'7 := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (0.0 : α) Gen.iso19111.model.UnitKind.None
          else
            match t'8 with
            | none =>
              throw ((Gen.iso19111.wkt_import.invalid (α := α)) "buildCS: missing UNIT")
            | _ =>
              throw default
        | _ =>
          match t'8 with
          | none =>
            throw ((Gen.iso19111.wkt_import.invalid (α := α)) "buildCS: missing UNIT")
          | _ =>
            throw default
  | _ =>
    match t'8 with
    | none =>
      if (unit_kind = Gen.iso19111.model.UnitKind.Time) then
        t'7 := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None
      else
        match t'8 with
        | none =>
          if (unit_kind = Gen.iso19111.model.UnitKind.None) then
            t'7 := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (0.0 : α) Gen.iso19111.model.UnitKind.None
          else
            match t'8 with
            | none =>
              throw ((Gen.iso19111.wkt_import.invalid (α := α)) "buildCS: missing UNIT")
            | _ =>
              throw default
        | _ =>
          match t'8 with
          | none =>
            throw ((Gen.iso19111.wkt_import.invalid (α := α)) "buildCS: missing UNIT")
          | _ =>
            throw default
    | _ =>
      match t'8 with
      | none =>
        if (unit_kind = Gen.iso19111.model.UnitKind.None) then
          t'7 := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (0.0 : α) Gen.iso19111.model.UnitKind.None
        else
          match t'8 with
          | none =>
            throw ((Gen.iso19111.wkt_import.invalid (α := α)) "buildCS: missing UNIT")
          | _ =>
            throw default
      | _ =>
        match t'8 with
        | none =>
          throw ((Gen.iso19111.wkt_import.invalid (α := α)) "buildCS: missing UNIT")
        | _ =>
          throw default
  let unit'28 := t'7
  let mut t'29 : (Option (Gen.iso19111.model.Meridian α)) := default
  match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["MERIDIAN"] with
  | some meridian =>
    if meridian.children.isEmpty = true then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in MERIDIAN node")
    let (t'30, t'31) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self meridian Gen.iso19111.model.UnitKind.Angular
    self := t'31
    let angle_unit := t'30.getD (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
    let t'32 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx meridian.children (0 : Int))
    t'29 := some ({ longitude := ({ value := t'32, unit := angle_unit } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.Meridian α))
  | _ =>
    t'29 := none
  let meridian := t'29
  let t'33 ← (Gen.iso19111.wkt_import.optional_number (α := α)) node "AXISMINVALUE"
  let minimum := t'33
  let t'34 ← (Gen.iso19111.wkt_import.optional_number (α := α)) node "AXISMAXVALUE"
  let maximum := t'34
  let mut t'35 : (Option String) := default
  match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["RANGEMEANING"] with
  | some meaning =>
    if (Int.ofNat meaning.children.size) ≠ (1 : Int) then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in RANGEMEANING node")
    let token := (Rs.idx meaning.children (0 : Int)).value
    if ((Gen.iso19111.wkt_import.ci_eq (α := α)) token "exact") = true then
      t'35 := some "exact"
    else
      if ((Gen.iso19111.wkt_import.ci_eq (α := α)) token "wraparound") = true then
        t'35 := some "wraparound"
      else
        throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("buildAxis: invalid RANGEMEANING value: " ++ token))
  | _ =>
    t'35 := none
  let range_meaning := t'35
  return (({ name := axis_name, abbreviation := abbreviation, direction := direction'4, unit := unit'28, meridian := meridian, minimum := minimum, maximum := maximum, range_meaning := range_meaning } : (Gen.iso19111.model.Axis α)), self)

def Gen.iso19111.wkt_import.WktParser.linear_or_warn {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (fallback : (Gen.iso19111.model.UnitOfMeasure α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.UnitOfMeasure α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self node Gen.iso19111.model.UnitKind.Linear
  self := t'2
  match t'1 with
  | some unit =>
    return (unit, self)
  | _ =>
    pure ()
  let t'4 ← Gen.iso19111.wkt_import.WktParser.missing_unit (α := α) self node.value fallback
  self := t'4
  return (fallback, self)

def Gen.iso19111.wkt_import.WktParser.build_cs {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (cs_node : (Option Gen.iso19111.wkt_import.WktNode)) (parent : Gen.iso19111.wkt_import.WktNode) (default_angular : (Gen.iso19111.model.UnitOfMeasure α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.CoordinateSystem α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let axis_count := Gen.iso19111.wkt_import.WktNode.count_named (α := α) parent "AXIS"
  let parent_name := parent.value
  if cs_node.isNone = true then
    if (((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "GEOCCS") = true) ∧ (axis_count = (0 : Int)) then
      let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.linear_or_warn (α := α) self parent (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
      self := t'2
      let unit := t'1
      return (Gen.iso19111.model.CoordinateSystem.Cartesian ((Gen.iso19111.wkt_import.geocentric_cs (α := α)) unit), self)
    if (((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "GEOGCS") = true) ∧ (axis_count = (0 : Int)) then
      let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.angular_or_warn (α := α) self parent default_angular
      self := t'4
      let unit := t'3
      match Gen.iso19111.wkt_import.WktNode.child (α := α) parent #["LINUNIT"] with
      | some lin =>
        let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.build_unit (α := α) self lin Gen.iso19111.model.UnitKind.Linear
        self := t'6
        let linear := t'5
        return (Gen.iso19111.model.CoordinateSystem.Ellipsoidal ((Gen.iso19111.wkt_import.longitude_latitude_height (α := α)) unit linear), self)
      | _ =>
        pure ()
      return (Gen.iso19111.model.CoordinateSystem.Ellipsoidal ((Gen.iso19111.wkt_import.longitude_latitude (α := α)) unit), self)
    if ((((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "BASEGEODCRS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "BASEGEOGCRS") = true)) ∧ (axis_count = (0 : Int)) then
      let (t'7, t'8) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self parent Gen.iso19111.model.UnitKind.Angular
      self := t'8
      let unit : (Gen.iso19111.model.UnitOfMeasure α) := t'7.getD default_angular
      return (Gen.iso19111.model.CoordinateSystem.Ellipsoidal ((Gen.iso19111.wkt_import.latitude_longitude (α := α)) unit), self)
    if (((Gen.iso19111.wkt_import.matches_any (α := α)) parent_name #["PROJCS", "BASEPROJCRS", "BASEENGCRS"]) = true) ∧ (axis_count = (0 : Int)) then
      let mut t'9 : (Gen.iso19111.model.UnitOfMeasure α) := default
      if ((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "PROJCS") = true then
        let (t'10, t'11) ← Gen.iso19111.wkt_import.WktParser.linear_or_warn (α := α) self parent (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
        self := t'11
        t'9 := t'10
      else
        let (t'12, t'13) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self parent Gen.iso19111.model.UnitKind.Linear
        self := t'13
        t'9 := t'12.getD (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
      let unit := t'9
      return (Gen.iso19111.model.CoordinateSystem.Cartesian ((Gen.iso19111.wkt_import.easting_northing (α := α)) unit), self)
    if (((Gen.iso19111.wkt_import.matches_any (α := α)) parent_name #["VERT_CS", "VERTCS", "BASEVERTCRS"]) = true) ∧ (axis_count = (0 : Int)) then
      let mut down := false
      if ((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "VERTCS") = true then
        for child in Gen.iso19111.wkt_import.WktNode.children_named (α := α) parent "PARAMETER" do
          if ((Int.ofNat child.children.size) = (2 : Int)) ∧ (((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx child.children (0 : Int))) = "Direction") then
            let t'14 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx child.children (1 : Int))
            let value := t'14
            if Num.eq value (-1.0 : α) then
              down := true
      let mut t'15 : (Gen.iso19111.model.UnitOfMeasure α) := default
      if ((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "BASEVERTCRS") = true then
        let (t'16, t'17) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self parent Gen.iso19111.model.UnitKind.Linear
        self := t'17
        t'15 := t'16.getD (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
      else
        let (t'18, t'19) ← Gen.iso19111.wkt_import.WktParser.linear_or_warn (α := α) self parent (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
        self := t'19
        t'15 := t'18
      let unit := t'15
      let axis := if down = true then ((Gen.iso19111.model.Axis.new (α := α)) "Depth" "D" "down" unit) else ((Gen.iso19111.model.Axis.new (α := α)) "Gravity-related height" "H" "up" unit)
      return (Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := axis } : (Gen.iso19111.model.VerticalCS α)), self)
    if (((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "BASEPARAMCRS") = true) ∧ (axis_count = (0 : Int)) then
      let (t'20, t'21) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self parent Gen.iso19111.model.UnitKind.Linear
      self := t'21
      let unit := t'20.getD ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "unknown" (1.0 : α) Gen.iso19111.model.UnitKind.Parametric)
      return (Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := (Gen.iso19111.model.Axis.new (α := α)) "unknown parametric" "" "unspecified" unit } : (Gen.iso19111.niche.ParametricCS α)), self)
    if (((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "BASETIMECRS") = true) ∧ (axis_count = (0 : Int)) then
      let (t'22, t'23) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self parent Gen.iso19111.model.UnitKind.Time
      self := t'23
      let unit := t'22.getD ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "unknown" (1.0 : α) Gen.iso19111.model.UnitKind.Time)
      return (Gen.iso19111.model.CoordinateSystem.Temporal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := (Gen.iso19111.model.Axis.new (α := α)) "unknown temporal" "" "future" unit, kind := Gen.iso19111.niche.TemporalCsKind.DateTime } : (Gen.iso19111.niche.TemporalCS α)), self)
    if (((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "LOCAL_CS") = true) ∧ (axis_count = (0 : Int)) then
      let (t'24, t'25) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self parent Gen.iso19111.model.UnitKind.Linear
      self := t'25
      let unit := t'24.getD (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
      return (Gen.iso19111.model.CoordinateSystem.Cartesian ((Gen.iso19111.wkt_import.easting_northing (α := α)) unit), self)
  let mut t'26 : (String × Int) := default
  match cs_node with
  | some cs_node'27 =>
    if (Int.ofNat cs_node'27.children.size) < (2 : Int) then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in CS node")
    let t'29 ← Except.mapError (fun (_ : Unit) => (Gen.iso19111.wkt_import.invalid (α := α)) ("buildCS: invalid CS axis count: " ++ (Rs.idx cs_node'27.children (1 : Int)).value)) (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.idx cs_node'27.children (1 : Int)).value)
    let declared := t'29
    t'26 := ((Rs.idx cs_node'27.children (0 : Int)).value, declared)
  | _ =>
    if axis_count > (0 : Int) then
      let mut t'31 : String := default
      if (((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "GEOGCS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "BASEGEOGCRS") = true) then
        t'31 := "ellipsoidal"
      else
        if ((((((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "GEOCCS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "PROJCS") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "BASEPROJCRS") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "BASEENGCRS") = true)) ∨ ((((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "LOCAL_CS") = true) ∧ (axis_count ≠ (1 : Int))) then
          t'31 := "Cartesian"
        else
          if ((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "BASEPARAMCRS") = true then
            t'31 := "parametric"
          else
            if ((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "BASETIMECRS") = true then
              t'31 := "temporal"
            else
              if (((Gen.iso19111.wkt_import.matches_any (α := α)) parent_name #["VERT_CS", "VERTCS", "BASEVERTCRS"]) = true) ∨ ((((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "LOCAL_CS") = true) ∧ (axis_count = (1 : Int))) then
                t'31 := "vertical"
              else
                throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("buildCS: unexpected parent node: " ++ parent_name))
      let inferred := t'31
      t'26 := (inferred, axis_count)
    else
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("buildCS: unexpected parent node: " ++ parent_name))
  let (cs_type_owned, declared) := t'26
  let cs_type := cs_type_owned
  if (((declared ≠ (1 : Int)) ∧ (declared ≠ (2 : Int))) ∧ (declared ≠ (3 : Int))) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "ordinal") = true)) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("buildCS: invalid CS axis count for " ++ cs_type))
  if axis_count ≠ declared then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "buildCS: declared number of axis by CS node and number of AXIS are inconsistent")
  let unit_kind := if ((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "ellipsoidal") = true then Gen.iso19111.model.UnitKind.Angular else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "ordinal") = true then Gen.iso19111.model.UnitKind.None else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "parametric") = true then Gen.iso19111.model.UnitKind.Parametric else (if ((Gen.iso19111.wkt_import.is_temporal_cs_type (α := α)) cs_type) = true then Gen.iso19111.model.UnitKind.Time else (if ((((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "Cartesian") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "vertical") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "affine") = true) then Gen.iso19111.model.UnitKind.Linear else Gen.iso19111.model.UnitKind.Unknown))))
  let (t'32, t'33) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self parent unit_kind
  self := t'33
  let fallback := t'32
  let mut t'34 : (Option (Gen.iso19111.model.UnitOfMeasure α)) := default
  let t'35 := fallback
  match t'35 with
  | none =>
    if ((((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "VERT_CS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "VERTCS") = true)) then
      let t'38 ← Gen.iso19111.wkt_import.WktParser.missing_unit (α := α) self parent_name (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
      self := t'38
      t'34 := some (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
    else
      match t'35 with
      | other =>
        t'34 := other
  | _ =>
    match t'35 with
    | other =>
      t'34 := other
  let fallback'41 := t'34
  let mut axes : (Array (Gen.iso19111.model.Axis α)) := #[]
  for (index, axis_node) in (Gen.iso19111.wkt_import.WktNode.children_named (α := α) parent "AXIS").mapIdx fun k x => ((k : Int), x) do
    let frame := if ((Gen.iso19111.wkt_import.ci_eq (α := α)) parent_name "GEOCCS") = true then Gen.iso19111.wkt_import.AxisFrame.Geocentric else Gen.iso19111.wkt_import.AxisFrame.Other
    let (t'42, t'43) ← Gen.iso19111.wkt_import.WktParser.build_axis (α := α) self axis_node fallback'41 unit_kind frame (index + (1 : Int))
    self := t'43
    axes := axes.push t'42
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "ellipsoidal") = true then
    if ((Int.ofNat axes.size) ≠ (2 : Int)) ∧ ((Int.ofNat axes.size) ≠ (3 : Int)) then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "buildCS: invalid CS axis count for ellipsoidal")
    return (Gen.iso19111.model.CoordinateSystem.Ellipsoidal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.EllipsoidalCS α)), self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "Cartesian") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "cartesian") = true) then
    if ((Int.ofNat axes.size) = (2 : Int)) ∨ ((Int.ofNat axes.size) = (3 : Int)) then
      let first := Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Rs.idx axes (0 : Int)).unit
      if (axes.any (fun (axis : (Gen.iso19111.model.Axis α)) => decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) axis.unit) ≠ first))) = true then
        let t'45 ← Gen.iso19111.wkt_import.WktParser.recover (α := α) self "All axis of a CartesianCS must have the same unit"
        self := t'45
      return (Gen.iso19111.model.CoordinateSystem.Cartesian ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.CartesianCS α)), self)
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "buildCS: invalid CS axis count for Cartesian")
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "affine") = true then
    return (Gen.iso19111.model.CoordinateSystem.Affine ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.CartesianCS α)), self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "vertical") = true) ∧ ((Int.ofNat axes.size) = (1 : Int)) then
    let t'46 := (0 : Int)
    let t'47 := Rs.idx axes t'46
    axes := axes.eraseIdxIfInBounds t'46.toNat
    return (Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'47 } : (Gen.iso19111.model.VerticalCS α)), self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "spherical") = true) ∧ (((Int.ofNat axes.size) = (2 : Int)) ∨ ((Int.ofNat axes.size) = (3 : Int))) then
    return (Gen.iso19111.model.CoordinateSystem.Spherical ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.SphericalCS α)), self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "ordinal") = true then
    return (Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := axes } : (Gen.iso19111.model.OrdinalCS α)), self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "parametric") = true) ∧ ((Int.ofNat axes.size) = (1 : Int)) then
    let t'48 := (0 : Int)
    let t'49 := Rs.idx axes t'48
    axes := axes.eraseIdxIfInBounds t'48.toNat
    return (Gen.iso19111.model.CoordinateSystem.Parametric ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'49 } : (Gen.iso19111.niche.ParametricCS α)), self)
  if (((Gen.iso19111.wkt_import.is_temporal_cs_type (α := α)) cs_type) = true) ∧ ((Int.ofNat axes.size) = (1 : Int)) then
    let kind := if ((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "temporal") = true then (if ((Gen.iso19111.wkt_import.WktNode.child (α := α) parent #["TIMEUNIT"]).isNone = true) ∧ ((Gen.iso19111.wkt_import.WktNode.child (α := α) parent #["UNIT"]).isNone = true) then Gen.iso19111.niche.TemporalCsKind.DateTime else Gen.iso19111.niche.TemporalCsKind.Measure) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "TemporalCount") = true then Gen.iso19111.niche.TemporalCsKind.Count else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "TemporalMeasure") = true then Gen.iso19111.niche.TemporalCsKind.Measure else Gen.iso19111.niche.TemporalCsKind.DateTime))
    let t'50 := (0 : Int)
    let t'51 := Rs.idx axes t'50
    axes := axes.eraseIdxIfInBounds t'50.toNat
    return (Gen.iso19111.model.CoordinateSystem.Temporal ({ identified := Gen.iso19111.model.Identified.default' (α := α), axis := t'51, kind := kind } : (Gen.iso19111.niche.TemporalCS α)), self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) cs_type "parametric") = true) ∨ (((Gen.iso19111.wkt_import.is_temporal_cs_type (α := α)) cs_type) = true) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("buildCS: invalid CS axis count for " ++ cs_type))
  throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("unhandled CS type: " ++ cs_type))

def Gen.iso19111.wkt_import.WktParser.bind_towgs84 {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (source : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let t'1 := self.towgs84
  self := ({ self with towgs84 := default } : (Gen.iso19111.wkt_import.WktParser α))
  let values := t'1
  self := ({ self with grids := "" } : (Gen.iso19111.wkt_import.WktParser α))
  let target := Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α))
  let transformation_source := (Option.map Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.bound.extract_geographic (α := α)) source)).getD source
  let parameters := (Gen.iso19111.wkt_import.helmert_parameters (α := α)) values
  let transformation := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) ("Transformation from " ++ (Gen.iso19111.model.Crs.name (α := α) transformation_source) ++ " to WGS84"), method := ({ name := "Position Vector transformation (geog2D domain)", code_space := "EPSG", code := "9606", parameters := #[] } : (Gen.iso19111.model.OperationMethod α)), parameters := parameters, source := some transformation_source, target := some target, interpolation := none, accuracy := none, accuracy_text := none, version := none, point_motion := false, forward := none, ballpark := false, source_epoch := none, target_epoch := none, inverted := false } : (Gen.iso19111.model.Transformation α))
  return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source target (Gen.iso19111.model.CoordinateOperation.Transformation transformation))), self)

def Gen.iso19111.wkt_import.WktParser.grammar_bytes {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (message : (Array Int)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt_import.WktParser α)) := do
  let mut self := self
  let text := Rs.fromUtf8Lossy message
  if self.strict = true then
    self := ({ self with failure_bytes := some message } : (Gen.iso19111.wkt_import.WktParser α))
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) text)
  else
    self := ({ self with grammar_errors := self.grammar_errors.push text } : (Gen.iso19111.wkt_import.WktParser α))
    self := ({ self with grammar_error_bytes := self.grammar_error_bytes.push message } : (Gen.iso19111.wkt_import.WktParser α))
    return self

def Gen.iso19111.wkt_import.WktParser.grammar {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (message : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt_import.WktParser α)) := do
  let mut self := self
  let t'3 := Gen.iso19111.wkt_import.WktParser.grammar_bytes (α := α) self (Rs.bytes message)
  match t'3 with
  | .ok t'2 =>
    self := t'2
  | .error _ => pure ()
  Except.map (fun _ => ()) t'3
  return self

def Gen.iso19111.wkt_import.WktParser.anchor_epoch_of {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Option α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some epoch := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["ANCHOREPOCH"]
    | return (none, self)
  if (Int.ofNat epoch.children.size) ≠ (1 : Int) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in ANCHOREPOCH node")
  let t'1 ← Except.map some ((Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx epoch.children (0 : Int)))
  return (t'1, self)

def Gen.iso19111.wkt_import.WktParser.parse_dynamic {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((α × (Option String)) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some epoch := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["FRAMEEPOCH"]
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing FRAMEEPOCH")
  if (Int.ofNat epoch.children.size) ≠ (1 : Int) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Invalid FRAMEEPOCH node")
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.wkt_import.invalid (α := α)) "Invalid FRAMEEPOCH node") ((Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx epoch.children (0 : Int)))
  let value := t'1
  let model := (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["MODEL", "VELOCITYGRID"]).bind (fun (model : Gen.iso19111.wkt_import.WktNode) => Option.map (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.getO model.children 0))
  return ((value, model), self)

def Gen.iso19111.wkt_import.WktParser.read_towgs84 {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.wkt_import.WktParser α)) := do
  let mut self := self
  let some towgs84 := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["TOWGS84"]
    | return self
  if ((Int.ofNat towgs84.children.size) ≠ (3 : Int)) ∧ ((Int.ofNat towgs84.children.size) ≠ (7 : Int)) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Invalid TOWGS84 node")
  let mut values : (Array α) := #[]
  for child in towgs84.children do
    let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.wkt_import.invalid (α := α)) "Invalid TOWGS84 node") ((Gen.iso19111.wkt_import.as_f64 (α := α)) child)
    values := values.push t'1
  for _ in [0:Rs.loopFuel] do
    if ¬ ((Int.ofNat values.size) < (7 : Int)) then break
    values := values.push (0.0 : α)
  match self.db with
  | some db =>
    match if Int.ofNat values.size = (7 : Int) then Except.ok values else Except.error () with
    | .ok seven =>
      let mut seven := seven
      let (t'3, t'4) ← Gen.iso19111.factory.DatabaseContext.to_wgs84_autocorrect_wrong_values (α := α) db seven
      seven := t'4
      values := seven
    | _ =>
      pure ()
  | _ =>
    pure ()
  self := ({ self with towgs84 := values } : (Gen.iso19111.wkt_import.WktParser α))
  return self

def Gen.iso19111.wkt_import.WktParser.build_prime_meridian {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (default_unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.PrimeMeridian α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  if (Int.ofNat node.children.size) < (2 : Int) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("not enough children in " ++ node.value ++ " node"))
  let mut name := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx node.children (0 : Int))
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self node Gen.iso19111.model.UnitKind.Angular
  self := t'2
  let mut unit : (Gen.iso19111.model.UnitOfMeasure α) := t'1.getD default_unit
  if (unit.kind = Gen.iso19111.model.UnitKind.Unknown) ∨ (unit.name.isEmpty = true) then
    unit := Gen.iso19111.model.UnitOfMeasure.degree (α := α)
  let t'3 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx node.children (1 : Int))
  let mut angle := t'3
  if ((name = "Paris") ∧ ((Num.abs (angle - (2.33722917 : α))) < (1.0e-8 : α))) ∧ ((Rs.eqIgnoreCase unit.name "grad") = true) then
    angle := (2.5969213 : α)
  else
    match (Gen.iso19111.wkt_import.dms_prime_meridian (α := α)) name with
    | some (degrees, minutes, seconds) =>
      let sign := if degrees ≥ (0 : Int) then (1.0 : α) else (-1.0 : α)
      let abs_deg := Num.abs (Num.ofInt degrees : α)
      let packed := sign * ((abs_deg + (minutes / (100.0 : α))) + (seconds / (10000.0 : α)))
      let decimal := sign * ((abs_deg + (minutes / (60.0 : α))) + (seconds / (3600.0 : α)))
      if ((Num.abs (angle - packed)) < (1.0e-8 : α)) ∨ ((Num.abs (angle - decimal)) < (1.0e-8 : α)) then
        angle := decimal
        unit := Gen.iso19111.model.UnitOfMeasure.degree (α := α)
    | _ =>
      pure ()
  let (t'4, t'5) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'5
  let mut props := t'4
  if self.esri = true then
    match Gen.iso19111.wkt_import.WktParser.alias (α := α) self name "prime_meridian" with
    | some (official, auth, code) =>
      name := official
      if ¬ (auth.isEmpty = true) then
        props := ({ props with identifiers := #[(Gen.iso19111.model.Identifier.new (α := α)) auth code] } : (Gen.iso19111.wkt_import.Props α))
    | _ =>
      pure ()
  props := ({ props with name := name } : (Gen.iso19111.wkt_import.Props α))
  return (({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, longitude := ({ value := angle, unit := unit } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.PrimeMeridian α)), self)

opaque Gen.iso19111.wkt_import.WktParser.reconcile_geographic_id {α : Type} [Num α] (a0 : (Gen.iso19111.wkt_import.WktParser α)) (a1 : (Gen.iso19111.model.GeographicCRS α)) (a2 : Gen.iso19111.wkt_import.WktNode) : ((Gen.iso19111.wkt_import.WktParser α) × (Gen.iso19111.model.GeographicCRS α))

def Gen.iso19111.wkt_import.WktParser.derived {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (base : (Gen.iso19111.model.Crs α)) (conversion : (Gen.iso19111.model.Conversion α)) (coordinate_system : (Gen.iso19111.model.CoordinateSystem α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let props := t'1
  return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Derived ({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, base := base, conversion := conversion, coordinate_system := coordinate_system } : (Gen.iso19111.niche.DerivedCRS α))), self)

opaque Gen.iso19111.wkt_import.WktParser.build_wkt1_projection {α : Type} [Num α] (a0 : (Gen.iso19111.wkt_import.WktParser α)) (a1 : Gen.iso19111.wkt_import.WktNode) (a2 : Gen.iso19111.wkt_import.WktNode) (a3 : (Gen.iso19111.model.UnitOfMeasure α)) (a4 : (Gen.iso19111.model.UnitOfMeasure α)) (a5 : Gen.iso19111.esri_parammap.ReferenceSurface) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Conversion α) × (Gen.iso19111.wkt_import.WktParser α)))

def Gen.iso19111.wkt_import.WktParser.projected_bound {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (props : (Gen.iso19111.wkt_import.Props α)) (bound : (Gen.iso19111.model.BoundCRS α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let Gen.iso19111.model.Crs.Geographic base_geo := Gen.iso19111.model.BoundCRS.source_crs (α := α) bound
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "bound base is not geographic")
  let angular := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.Axis.unit' (α := α) axis) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) base_geo)) 0)).getD (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  let (t'2, t'3) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]) node angular
  self := t'3
  let cs := t'2
  let Gen.iso19111.model.CoordinateSystem.Cartesian coordinate_system := cs
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "projected CRS requires a Cartesian CS")
  let linear := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => axis.unit) (Rs.getO coordinate_system.axes 0)).getD (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
  let mut t'4 : (Gen.iso19111.model.Conversion α) := default
  match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["PROJECTION"] with
  | some projection =>
    let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.build_wkt1_projection (α := α) self node projection linear angular ((Gen.iso19111.wkt_import.reference_surface (α := α)) (Gen.iso19111.model.GeographicCRS.ellipsoid (α := α) base_geo))
    self := t'6
    t'4 := t'5
  | _ =>
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing PROJECTION")
  let conversion := t'4
  let projected := ({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, base := Gen.iso19111.model.GeodeticCRS.Geographic base_geo, conversion := conversion, coordinate_system := coordinate_system, implicit_cs := ((Gen.iso19111.wkt_import.ci_eq (α := α)) (Gen.iso19111.wkt_import.WktNode.value' (α := α) node) "PROJCS") && (decide ((Gen.iso19111.wkt_import.WktNode.count_named (α := α) node "AXIS") = (0 : Int))) } : (Gen.iso19111.model.ProjectedCRS α))
  let mut bound'7 := bound
  let t'8 := ({ (Gen.iso19111.model.BoundCRS.identified_mut (α := α) bound'7) with name := projected.identified.name } : (Gen.iso19111.model.Identified α))
  let t'10 := t'8
  bound'7 := ({ bound'7 with identified := t'10 } : (Gen.iso19111.model.BoundCRS α))
  let t'12 := Gen.iso19111.model.Crs.Projected projected
  let t'14 := t'12
  bound'7 := ({ bound'7 with source := t'14 } : (Gen.iso19111.model.BoundCRS α))
  return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Bound bound'7), self)

def Gen.iso19111.wkt_import.WktParser.pseudo_mercator_projected {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (props : (Gen.iso19111.wkt_import.Props α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  self := ({ self with towgs84 := #[] } : (Gen.iso19111.wkt_import.WktParser α))
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]) node (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  self := t'2
  let cs := t'1
  let Gen.iso19111.model.CoordinateSystem.Cartesian coordinate_system := cs
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "projected CRS requires a Cartesian CS")
  let t'3 ← (Gen.iso19111.model.Conversion.create_popular_visualisation_pseudo_mercator (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) "unknown") (0.0 : α) (0.0 : α) (0.0 : α) (0.0 : α)
  let conversion := t'3
  return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Projected ({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, base := Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α)), conversion := conversion, coordinate_system := coordinate_system, implicit_cs := false } : (Gen.iso19111.model.ProjectedCRS α))), self)

def Gen.iso19111.wkt_import.wkt1_utm_named {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) : (Gen.iso19111.model.Conversion α) := Id.run do
  if ((Gen.iso19111.wkt_import.conversion_has_foreign_parameter (α := α)) conversion) = true then
    return conversion
  let mut t'1 : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := default
  match Gen.iso19111.model.Conversion.utm_zone (α := α) conversion with
  | some (zone, Gen.iso19111.buildop.UtmHemisphere.North) =>
    t'1 := (Gen.iso19111.model.Conversion.create_utm_north (α := α)) (Gen.iso19111.buildop.OpProps.new (α := α)) zone
  | some (zone, Gen.iso19111.buildop.UtmHemisphere.South) =>
    t'1 := (Gen.iso19111.model.Conversion.create_utm_south (α := α)) (Gen.iso19111.buildop.OpProps.new (α := α)) zone
  | none =>
    return conversion
  let named := t'1
  return named.toOption.getD conversion

def Gen.iso19111.wkt_import.WktParser.apply_las_vertical {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (props : (Gen.iso19111.wkt_import.Props α)) (axis : (Gen.iso19111.model.Axis α)) : (Gen.iso19111.wkt_import.Props α) := Id.run do
  let mut props := props
  if (Gen.iso19111.model.Axis.direction' (α := α) axis) ≠ "up" then
    return props
  let mut t'1 : (String × String) := default
  match Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis) with
  | "metre" =>
    t'1 := ("NAVD88 height", "5703")
  | "US survey foot" =>
    t'1 := ("NAVD88 height (ftUS)", "6360")
  | _ =>
    return props
  let (name, code) := t'1
  props := ({ props with name := name } : (Gen.iso19111.wkt_import.Props α))
  props := ({ props with identifiers := #[(Gen.iso19111.model.Identifier.new (α := α)) "EPSG" code] } : (Gen.iso19111.wkt_import.Props α))
  return props

def Gen.iso19111.wkt_import.WktParser.build_vertical_datum {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (dynamic : (Option Gen.iso19111.wkt_import.WktNode)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.VerticalReferenceFrame α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let mut props := t'1
  if (self.esri = true) ∧ (¬ (node.children.isEmpty = true)) then
    match Gen.iso19111.wkt_import.WktParser.alias (α := α) self ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx node.children (0 : Int))) "vertical_datum" with
    | some (official, _, _) =>
      props := ({ props with name := official } : (Gen.iso19111.wkt_import.Props α))
    | _ =>
      pure ()
  let mut wkt1_type := "2005"
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "VERT_DATUM") = true) ∧ ((Int.ofNat node.children.size) ≥ (2 : Int)) then
    wkt1_type := (Rs.idx node.children (1 : Int)).value
  let mut identified := Gen.iso19111.wkt_import.Props.identified (α := α) props
  let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.anchor_of (α := α) self node
  self := t'4
  identified := ({ identified with anchor := t'3 } : (Gen.iso19111.model.Identified α))
  let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.anchor_epoch_of (α := α) self node
  self := t'6
  identified := ({ identified with anchor_epoch := t'5 } : (Gen.iso19111.model.Identified α))
  let mut t'7 : ((Option α) × (Option String)) := default
  match dynamic with
  | some dynamic'8 =>
    let (t'10, t'11) ← Gen.iso19111.wkt_import.WktParser.parse_dynamic (α := α) self dynamic'8
    self := t'11
    let (epoch, model) := t'10
    t'7 := (some epoch, model)
  | _ =>
    t'7 := (none, none)
  let (frame_epoch, deformation_model) := t'7
  return (({ realization_method := none, identified := identified, wkt1_type := wkt1_type, frame_epoch := frame_epoch, deformation_model := deformation_model } : (Gen.iso19111.model.VerticalReferenceFrame α)), self)

def Gen.iso19111.wkt_import.WktParser.build_engineering_datum {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.EngineeringDatum α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let props := t'1
  let mut identified := Gen.iso19111.wkt_import.Props.identified (α := α) props
  let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.anchor_of (α := α) self node
  self := t'4
  identified := ({ identified with anchor := t'3 } : (Gen.iso19111.model.Identified α))
  return (({ identified := identified } : (Gen.iso19111.model.EngineeringDatum α)), self)

def Gen.iso19111.wkt_import.WktParser.build_engineering {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let props := t'1
  let mut t'3 : (Gen.iso19111.model.EngineeringDatum α) := default
  match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["EDATUM", "ENGINEERINGDATUM", "LOCAL_DATUM"] with
  | some datum =>
    let (t'4, t'5) ← Gen.iso19111.wkt_import.WktParser.build_engineering_datum (α := α) self datum
    self := t'5
    t'3 := t'4
  | _ =>
    if ((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "LOCAL_CS") = true then
      t'3 := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) "Unknown engineering datum" } : (Gen.iso19111.model.EngineeringDatum α))
    else
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Missing EDATUM / ENGINEERINGDATUM node")
  let datum := t'3
  let mut t'6 : (Gen.iso19111.model.CoordinateSystem α) := default
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "LOCAL_CS") = true then
    let (t'7, t'8) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self none node (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
    self := t'8
    t'6 := t'7
  else
    let cs_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]
    if (cs_node.isNone = true) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "BASEENGCRS") = true)) then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing CS node")
    let (t'9, t'10) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self cs_node node (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
    self := t'10
    t'6 := t'9
  let cs := t'6
  return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Engineering ({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, datum := datum, coordinate_system := cs } : (Gen.iso19111.model.EngineeringCRS α))), self)

def Gen.iso19111.wkt_import.WktParser.build_parametric_datum {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.niche.ParametricDatum α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let props := t'1
  let mut identified := Gen.iso19111.wkt_import.Props.identified (α := α) props
  let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.anchor_of (α := α) self node
  self := t'4
  identified := ({ identified with anchor := t'3 } : (Gen.iso19111.model.Identified α))
  return (({ identified := identified } : (Gen.iso19111.niche.ParametricDatum α)), self)

def Gen.iso19111.wkt_import.WktParser.build_parametric_cs {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (parent : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.niche.ParametricCS α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let cs_node := Gen.iso19111.wkt_import.WktNode.child (α := α) parent #["CS"]
  if (cs_node.isNone = true) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) parent.value "BASEPARAMCRS") = true)) then
    throw ((Gen.iso19111.wkt_import.niche.missing (α := α)) "CS")
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self cs_node parent ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None)
  self := t'2
  match t'1 with
  | Gen.iso19111.model.CoordinateSystem.Parametric cs =>
    return (cs, self)
  | other =>
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("buildCS: parametric CS expected, but found " ++ (Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) other)))

def Gen.iso19111.wkt_import.WktParser.build_parametric_crs {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.niche.ParametricCRS α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some datum := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["PDATUM", "PARAMETRICDATUM"]
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Missing PDATUM / PARAMETRICDATUM node")
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let props := t'1
  let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.build_parametric_datum (α := α) self datum
  self := t'4
  let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.build_parametric_cs (α := α) self node
  self := t'6
  return (({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, datum := t'3, coordinate_system := t'5 } : (Gen.iso19111.niche.ParametricCRS α)), self)

def Gen.iso19111.wkt_import.WktParser.build_temporal_datum {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.niche.TemporalDatum α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let calendar := (let t'1 := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CALENDAR"]; match t'1 with | some calendar => (if ((Int.ofNat calendar.children.size) = (1 : Int)) then ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx calendar.children (0 : Int))) else (match t'1 with | _ => (Gen.iso19111.niche.PROLEPTIC_GREGORIAN (α := α) : String))) | _ => (match t'1 with | _ => (Gen.iso19111.niche.PROLEPTIC_GREGORIAN (α := α) : String)))
  let origin := (let t'2 := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["TIMEORIGIN"]; match t'2 with | some origin => (if ((Int.ofNat origin.children.size) = (1 : Int)) then ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx origin.children (0 : Int))) else (match t'2 with | _ => "")) | _ => (match t'2 with | _ => ""))
  let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'4
  let props := t'3
  return (({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, calendar := calendar, origin := origin } : (Gen.iso19111.niche.TemporalDatum α)), self)

def Gen.iso19111.wkt_import.WktParser.build_temporal_cs {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (parent : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.niche.TemporalCS α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let cs_node := Gen.iso19111.wkt_import.WktNode.child (α := α) parent #["CS"]
  if (cs_node.isNone = true) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) parent.value "BASETIMECRS") = true)) then
    throw ((Gen.iso19111.wkt_import.niche.missing (α := α)) "CS")
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self cs_node parent ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None)
  self := t'2
  match t'1 with
  | Gen.iso19111.model.CoordinateSystem.Temporal cs =>
    return (cs, self)
  | other =>
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("buildCS: temporal CS expected, but found " ++ (Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) other)))

def Gen.iso19111.wkt_import.WktParser.build_temporal_crs {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.niche.TemporalCRS α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some datum := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["TDATUM", "TIMEDATUM"]
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Missing TDATUM / TIMEDATUM node")
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let props := t'1
  let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.build_temporal_datum (α := α) self datum
  self := t'4
  let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.build_temporal_cs (α := α) self node
  self := t'6
  return (({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, datum := t'3, coordinate_system := t'5 } : (Gen.iso19111.niche.TemporalCRS α)), self)

def Gen.iso19111.wkt_import.WktParser.build_standalone_id {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identifier × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_id (α := α) self node node
  self := t'2
  let mut identifier := t'1
  for child in node.children do
    if ((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "CITATION") = true then
      identifier := ({ identifier with authority_citation := Option.map (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.getO child.children 0) } : Gen.iso19111.model.Identifier)
    else
      if ((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "URI") = true then
        identifier := ({ identifier with uri := Option.map (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.getO child.children 0) } : Gen.iso19111.model.Identifier)
  return (identifier, self)

def Gen.iso19111.wkt_import.WktParser.vertcs_follows {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (wkt : String) (index : Int) : Bool := Id.run do
  let mut index := index
  index := (Gen.iso19111.wkt_import.skip_space (α := α)) wkt index
  if ¬ ((Rs.startsWith (Rs.sliceStr wkt index (Rs.slen wkt)) (Rs.pChar ',')) = true) then
    return false
  index := (Gen.iso19111.wkt_import.skip_space (α := α)) wkt (index + (1 : Int))
  return (Gen.iso19111.wkt_import.ci_starts (α := α)) (Rs.sliceStr wkt index (Rs.slen wkt)) "VERTCS"

def Gen.iso19111.wkt_import.WktParser.new {α : Type} [Num α] : (Gen.iso19111.wkt_import.WktParser α) :=
  ({ strict := true, id_conflict := Gen.iso19111.wkt_import.IdConflict.Unset, db := none, esri := false, maybe_esri := false, warnings := #[], grammar_errors := #[], grammar_error_bytes := #[], failure_bytes := none, towgs84 := #[], grids := "", vertical_grids := "", compound_geographic_name := none, compound_geographic := none } : (Gen.iso19111.wkt_import.WktParser α))

def Gen.iso19111.wkt_import.WktParser.attach_database {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : ((Gen.iso19111.wkt_import.WktParser α) × (Gen.iso19111.wkt_import.WktParser α)) := Id.run do
  let mut self := self
  self := ({ self with db := some db } : (Gen.iso19111.wkt_import.WktParser α))
  return (self, self)

def Gen.iso19111.wkt_import.WktParser.set_strictness {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (strictness : Gen.iso19111.wkt.WktStrictness) : ((Gen.iso19111.wkt_import.WktParser α) × (Gen.iso19111.wkt_import.WktParser α)) := Id.run do
  let mut self := self
  self := ({ self with strict := decide (strictness = Gen.iso19111.wkt.WktStrictness.Strict) } : (Gen.iso19111.wkt_import.WktParser α))
  return (self, self)

def Gen.iso19111.wkt_import.WktParser.conversion_from_esri {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (esri_name : String) (crs_name : String) (units : ((Gen.iso19111.model.UnitOfMeasure α) × (Gen.iso19111.model.UnitOfMeasure α))) (surface : Gen.iso19111.esri_parammap.ReferenceSurface) (choice : Gen.iso19111.esri_parammap.EsriRowChoice) : (Except Gen.iso19111.model.FactoryError ((Option (Gen.iso19111.model.Conversion α)) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let mut texts : (Array (String × String)) := #[]
  for child in node.children do
    if ¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "PARAMETER") = true) then
      continue
    if (Int.ofNat child.children.size) < (2 : Int) then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in PARAMETER node")
    texts := texts.push ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx child.children (0 : Int)), (Rs.idx child.children (1 : Int)).value)
  let pairs := texts.map (fun ((name, value) : (String × String)) => (name, value))
  let t'1 ← (Gen.iso19111.esri_parammap.import_esri_projection (α := α)) esri_name crs_name pairs surface choice
  let some imported := t'1
    | return (none, self)
  let (linear, angular) := units
  let parameters := imported.parameters.map (fun (param : (Gen.iso19111.esri_parammap.EsriImportedParam α)) => (let unit := ((Gen.iso19111.wkt_import.guess_parameter_unit (α := α)) param.name linear angular).getD ({ name := "", factor := (1.0 : α), kind := Gen.iso19111.model.UnitKind.Unknown, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α)); let (code_space, code) := if param.epsg_code = (0 : Int) then ("", "") else ("EPSG", toString param.epsg_code); ({ name := param.name, code_space := code_space, code := code, value := Gen.iso19111.model.ParameterValue.Measure ({ value := param.value, unit := unit } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.Parameter α))))
  return (some ({ source_epoch := none, target_epoch := none, identified := (Gen.iso19111.model.Identified.named (α := α)) imported.conversion_name, method := ({ name := imported.method_name, code_space := if imported.epsg_code = (0 : Int) then "" else "EPSG", code := if imported.epsg_code = (0 : Int) then "" else (toString imported.epsg_code), parameters := #[] } : (Gen.iso19111.model.OperationMethod α)), parameters := parameters, source := none, target := none, version := none, inverted := false, interpolation := none } : (Gen.iso19111.model.Conversion α)), self)

def Gen.iso19111.wkt_import.WktParser.datum_grids {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) : String :=
  self.grids

def Gen.iso19111.wkt_import.WktParser.default' {α : Type} [Num α] : (Gen.iso19111.wkt_import.WktParser α) :=
  Gen.iso19111.wkt_import.WktParser.new (α := α)

def Gen.iso19111.wkt_import.WktParser.failure_bytes' {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) : (Option (Array Int)) :=
  self.failure_bytes

def Gen.iso19111.wkt_import.WktParser.grammar_error_bytes' {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) : (Array (Array Int)) :=
  self.grammar_error_bytes

def Gen.iso19111.wkt_import.WktParser.grammar_errors' {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) : (Array String) :=
  self.grammar_errors

def Gen.iso19111.wkt_import.WktParser.keep_incompatible_identifiers {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) : ((Gen.iso19111.wkt_import.WktParser α) × (Gen.iso19111.wkt_import.WktParser α)) := Id.run do
  let mut self := self
  self := ({ self with id_conflict := Gen.iso19111.wkt_import.IdConflict.Keep } : (Gen.iso19111.wkt_import.WktParser α))
  return (self, self)

def Gen.iso19111.wkt_import.WktParser.warn_unset_geographic_id {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (crs : (Gen.iso19111.model.GeographicCRS α)) : ((Gen.iso19111.wkt_import.WktParser α) × (Gen.iso19111.model.GeographicCRS α)) := Id.run do
  let mut self := self
  let mut crs := crs
  self := ({ self with warnings := self.warnings.push "Coordinate system of GeographicCRS in the WKT definition is different from the one of the authority. Unsetting the identifier to avoid confusion" } : (Gen.iso19111.wkt_import.WktParser α))
  crs := ({ crs with identified := ({ crs.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
  return (self, crs)

def Gen.iso19111.wkt_import.WktParser.warnings' {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) : (Array String) :=
  self.warnings

end ProjModel

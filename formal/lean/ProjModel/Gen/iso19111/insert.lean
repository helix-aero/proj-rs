-- Written by formal/extract from src/iso19111/insert.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.equiv.s01
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.factory.s19
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s18
import ProjModel.Gen.iso19111.parammap.s01
import ProjModel.Gen.iso19111.wkt.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.insert.ComponentCodes where
  | Numeric
  | FromParentCode
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.insert.ComponentCodes.toIdx : Gen.iso19111.insert.ComponentCodes → Int
  | .Numeric => 0
  | .FromParentCode => 1

structure Gen.iso19111.insert.InsertSession (α : Type) where
  db : (Gen.iso19111.factory.DatabaseContext α)
deriving Inhabited

@[nospecialize] def Gen.iso19111.insert.SESSION_SAVEPOINT {α : Type} [Num α] : String :=
  "proj_insert_session"

@[nospecialize] def Gen.iso19111.insert.InsertSession.start {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.InsertSession α)) := do
  if (Gen.iso19111.factory.DatabaseContext.insert_session_flag (α := α) db) = true then
    throw (Gen.iso19111.model.FactoryError.Invalid "startInsertStatementsSession() cannot be invoked until stopInsertStatementsSession() is.")
  match Gen.iso19111.factory.DatabaseContext.execute_batch (α := α) db ("SAVEPOINT " ++ (Gen.iso19111.insert.SESSION_SAVEPOINT (α := α) : String)) with
  | .error error =>
    throw error
  | _ =>
    pure ()
  let mut db'1 := db
  db'1 := ({ db'1 with insert_session := true } : (Gen.iso19111.factory.DatabaseContext α))
  return ({ db := db'1 } : (Gen.iso19111.insert.InsertSession α))

structure Gen.iso19111.insert.Writer (α : Type) where
  db : (Gen.iso19111.factory.DatabaseContext α)
  allowed : (Array String)
  components : Gen.iso19111.insert.ComponentCodes
  statements : (Array String)
deriving Inhabited

@[nospecialize] def Gen.iso19111.insert.Writer.authorities {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (parent : String) : (Array String) := Id.run do
  let mut authorities := self.allowed
  authorities := authorities.push parent
  return authorities

inductive Gen.iso19111.insert.CodeForm where
  | Numeric
  | FromName
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.insert.CodeForm.toIdx : Gen.iso19111.insert.CodeForm → Int
  | .Numeric => 0
  | .FromName => 1

@[nospecialize] def Gen.iso19111.insert.atoi {α : Type} [Num α] (text : String) : Int :=
  (let text'1 := Rs.trimStart text; let (negative, digits) := match Rs.stripPrefix text'1 (Rs.pChar '-') with | some rest => (true, rest) | none => (false, (Rs.stripPrefix text'1 (Rs.pChar '+')).getD text'1); let value := (Rs.takeWhileA (fun (x__ : Int) => Rs.isDigit x__) (Rs.bytes digits)).foldl (fun (value : Int) (digit : Int) => Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) ((Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) (value * (10 : Int)))) + (digit - (48 : Int))))) (0 : Int); if negative = true then (-value) else value)

@[nospecialize] def Gen.iso19111.insert.find_free_code {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (table : String) (auth : String) (prototype : String) : (Except Gen.iso19111.model.FactoryError String) := do
  for counter in Rs.rangeI (1 : Int) (10 : Int) do
    let candidate := if counter = (1 : Int) then prototype else (prototype ++ "_" ++ (toString counter))
    let t'1 ← Gen.iso19111.factory.DatabaseContext.text_rows (α := α) db ("SELECT 1 FROM " ++ table ++ " WHERE auth_name = ? AND code = ?") #[auth, candidate]
    let taken := !t'1.isEmpty
    if ¬ (taken = true) then
      return candidate
  throw (Gen.iso19111.model.FactoryError.Format ("Cannot insert " ++ table ++ ": too many similar codes"))

@[nospecialize] def Gen.iso19111.insert.unsupported {α : Type} [Num α] (what : String) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Format ("cannot insert " ++ what ++ " into a database")

@[nospecialize] def Gen.iso19111.insert.suggested_table {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) : (Except Gen.iso19111.model.FactoryError String) := do
  let mut t'1 : String := default
  match object with
  | Gen.iso19111.factory.AuthorityObject.PrimeMeridian _ =>
    t'1 := "prime_meridian"
  | Gen.iso19111.factory.AuthorityObject.Ellipsoid _ =>
    t'1 := "ellipsoid"
  | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic _) =>
    t'1 := "geodetic_datum"
  | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical _) =>
    t'1 := "vertical_datum"
  | Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble =>
    match Rs.getO (Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble) 0 with
    | some (Gen.iso19111.model.Datum.Geodetic _) =>
      t'1 := "geodetic_datum"
    | _ =>
      t'1 := "vertical_datum"
  | Gen.iso19111.factory.AuthorityObject.Crs _ =>
    t'1 := "crs_view"
  | Gen.iso19111.factory.AuthorityObject.Operation (Gen.iso19111.model.CoordinateOperation.Conversion _) =>
    t'1 := "conversion"
  | _ =>
    throw ((Gen.iso19111.insert.unsupported (α := α)) "a code suggestion for this object")
  return t'1

@[nospecialize] def Gen.iso19111.insert.suggests_code_for.once {α : Type} [Num α] (rec' : ∀ (db : (Gen.iso19111.factory.DatabaseContext α)) (object : (Gen.iso19111.factory.AuthorityObject α)) (auth_name : String) (form : Gen.iso19111.insert.CodeForm), (Except Gen.iso19111.model.FactoryError String)) (db : (Gen.iso19111.factory.DatabaseContext α)) (object : (Gen.iso19111.factory.AuthorityObject α)) (auth_name : String) (form : Gen.iso19111.insert.CodeForm) : (Except Gen.iso19111.model.FactoryError String) := do
  match object with
  | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Bound bound) =>
    let source := Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound)
    return (← (rec') db source auth_name form)
  | _ =>
    pure ()
  let t'3 ← (Gen.iso19111.insert.suggested_table (α := α)) object
  let table := t'3
  if form = Gen.iso19111.insert.CodeForm.Numeric then
    let t'4 ← Gen.iso19111.factory.DatabaseContext.text_rows (α := α) db ("SELECT MAX(code) FROM " ++ table ++ " WHERE auth_name = ? AND code >= '1' AND code <= '999999999' AND upper(code) = lower(code)") #[auth_name]
    let rows := t'4
    let largest := (Option.map (fun (text : String) => (Gen.iso19111.insert.atoi (α := α)) text) ((Rs.getO rows 0).bind (fun (row : (Array String)) => Rs.getO row 0))).getD (0 : Int)
    return toString (largest + (1 : Int))
  let mut code : String := ""
  let mut insert_underscore := false
  for ch in (Rs.chars (Gen.iso19111.factory.AuthorityObject.name (α := α) object)).map (fun (ch : Char) => Rs.upperC ch) do
    if ((Rs.isDigit (Rs.cp ch)) = true) ∨ ((Rs.isUpper (Rs.cp ch)) = true) then
      if (insert_underscore = true) ∧ (¬ ((Rs.endsWith code (Rs.pChar '_')) = true)) then
        code := code.push '_'
      code := code.push ch
      insert_underscore := false
    else
      insert_underscore := true
  (Gen.iso19111.insert.find_free_code (α := α)) db table auth_name code

@[nospecialize] def Gen.iso19111.insert.suggests_code_for.deep {α : Type} [Num α] (n : Nat) : ∀ (db : (Gen.iso19111.factory.DatabaseContext α)) (object : (Gen.iso19111.factory.AuthorityObject α)) (auth_name : String) (form : Gen.iso19111.insert.CodeForm), (Except Gen.iso19111.model.FactoryError String) :=
  match n with
  | 0 => fun db object auth_name form => default
  | n + 1 => fun db object auth_name form => Gen.iso19111.insert.suggests_code_for.once (α := α) (Gen.iso19111.insert.suggests_code_for.deep (α := α) n) db object auth_name form

@[nospecialize] def Gen.iso19111.insert.suggests_code_for {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (object : (Gen.iso19111.factory.AuthorityObject α)) (auth_name : String) (form : Gen.iso19111.insert.CodeForm) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.insert.suggests_code_for.once (α := α) (Gen.iso19111.insert.suggests_code_for.deep (α := α) Rs.loopFuel) db object auth_name form

@[nospecialize] def Gen.iso19111.insert.Writer.part_code {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (object : (Gen.iso19111.factory.AuthorityObject α)) (auth : String) (derived : (Unit → String)) : (Except Gen.iso19111.model.FactoryError String) :=
  match self.components with | Gen.iso19111.insert.ComponentCodes.Numeric => (Gen.iso19111.insert.suggests_code_for (α := α)) self.db object auth Gen.iso19111.insert.CodeForm.Numeric | Gen.iso19111.insert.ComponentCodes.FromParentCode => .ok (derived ())

@[nospecialize] def Gen.iso19111.insert.Writer.push {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (sql : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) := do
  let mut self := self
  let t'1 ← Gen.iso19111.factory.DatabaseContext.execute_batch (α := α) self.db sql
  self := ({ self with statements := self.statements.push sql } : (Gen.iso19111.insert.Writer α))
  return self

@[nospecialize] def Gen.iso19111.insert.in_list {α : Type} [Num α] (count : Int) : String :=
  "auth_name IN (" ++ (Rs.join (Array.replicate (Int.toNat count) "?") ",") ++ ")"

@[nospecialize] def Gen.iso19111.insert.number {α : Type} [Num α] (value : α) : String :=
  (let text := (Gen.iso19111.wkt.format_g (α := α)) value (15 : Int); if (Rs.contains text (Rs.pStr "9999999999")) = true then ((Gen.iso19111.wkt.format_g (α := α)) value (14 : Int)) else text)

@[nospecialize] def Gen.iso19111.insert.quote {α : Type} [Num α] (text : String) : String :=
  Rs.replace text (Rs.pChar '\'') "''"

@[nospecialize] def Gen.iso19111.insert.Writer.usages {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (domains : (Array (Gen.iso19111.model.ObjectDomain α))) (table : String) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) := do
  let mut self := self
  let upper := Rs.upper table
  let mut usage_code := "USAGE_"
  if ¬ ((Rs.startsWith code (Rs.pStr upper)) = true) then
    usage_code := usage_code ++ upper
    usage_code := usage_code.push '_'
  usage_code := usage_code ++ code
  if domains.isEmpty = true then
    let t'2 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO usage VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) usage_code) ++ "','" ++ table ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','PROJ','EXTENT_UNKNOWN','PROJ','SCOPE_UNKNOWN');")
    self := t'2
    return self
  let mut lookup_authorities := #[auth]
  lookup_authorities := lookup_authorities ++ self.allowed
  for (position, domain) in domains.mapIdx fun k x => ((k : Int), x) do
    let mut t'3 : (String × String) := default
    match Gen.iso19111.model.ObjectDomain.scope' (α := α) domain with
    | some scope =>
      let mut params := #[scope]
      params := params ++ lookup_authorities
      let t'5 ← Gen.iso19111.factory.DatabaseContext.text_rows (α := α) self.db ("SELECT auth_name, code, (CASE WHEN auth_name = 'EPSG' THEN 0 ELSE 1 END) AS order_idx FROM scope WHERE scope = ? AND deprecated = 0 AND " ++ ((Gen.iso19111.insert.in_list (α := α)) (Int.ofNat lookup_authorities.size)) ++ " ORDER BY order_idx, auth_name, code") params
      let rows := t'5
      let t'6 := Option.map (fun (x__ : (Array String)) => x__) (Rs.getO rows 0)
      match t'6 with
      | some part__8 =>
        if ((2 ≤ part__8.size)) then
          let row_auth := Rs.idx part__8 0
          let row_code := Rs.idx part__8 1
          t'3 := (row_auth, row_code)
        else
          match t'6 with
          | _ =>
            let t'9 ← (Gen.iso19111.insert.find_free_code (α := α)) self.db "scope" auth ("SCOPE_" ++ table ++ "_" ++ code)
            let scope_code := t'9
            let t'11 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO scope VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) scope_code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) scope) ++ "',0);")
            self := t'11
            t'3 := (auth, scope_code)
      | _ =>
        match t'6 with
        | _ =>
          let t'12 ← (Gen.iso19111.insert.find_free_code (α := α)) self.db "scope" auth ("SCOPE_" ++ table ++ "_" ++ code)
          let scope_code := t'12
          let t'14 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO scope VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) scope_code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) scope) ++ "',0);")
          self := t'14
          t'3 := (auth, scope_code)
    | none =>
      t'3 := ("PROJ", "SCOPE_UNKNOWN")
    let (scope_auth, scope_code) := t'3
    let mut t'16 : (String × String) := default
    match (Gen.iso19111.model.ObjectDomain.south_bound_latitude (α := α) domain, Gen.iso19111.model.ObjectDomain.north_bound_latitude (α := α) domain, Gen.iso19111.model.ObjectDomain.west_bound_longitude (α := α) domain, Gen.iso19111.model.ObjectDomain.east_bound_longitude (α := α) domain) with
    | (some south, some north, some west, some east) =>
      let mut params := #[Num.disp south, Num.disp north, Num.disp west, Num.disp east]
      params := params ++ lookup_authorities
      let t'17 ← Gen.iso19111.factory.DatabaseContext.text_rows (α := α) self.db ("SELECT auth_name, code, (CASE WHEN auth_name = 'EPSG' THEN 0 ELSE 1 END) AS order_idx FROM extent WHERE south_lat = ? AND north_lat = ? AND west_lon = ? AND east_lon = ? AND deprecated = 0 AND " ++ ((Gen.iso19111.insert.in_list (α := α)) (Int.ofNat lookup_authorities.size)) ++ " ORDER BY order_idx, auth_name, code") params
      let rows := t'17
      let t'18 := Option.map (fun (x__ : (Array String)) => x__) (Rs.getO rows 0)
      match t'18 with
      | some part__20 =>
        if ((2 ≤ part__20.size)) then
          let row_auth := Rs.idx part__20 0
          let row_code := Rs.idx part__20 1
          t'16 := (row_auth, row_code)
        else
          match t'18 with
          | _ =>
            let t'21 ← (Gen.iso19111.insert.find_free_code (α := α)) self.db "extent" auth ("EXTENT_" ++ table ++ "_" ++ code)
            let extent_code := t'21
            let description := ((Gen.iso19111.model.ObjectDomain.description (α := α) domain).filter (fun (text : String) => !text.isEmpty)).getD "unknown"
            let t'23 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO extent VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) extent_code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) description) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) description) ++ "'," ++ ((Gen.iso19111.insert.number (α := α)) south) ++ "," ++ ((Gen.iso19111.insert.number (α := α)) north) ++ "," ++ ((Gen.iso19111.insert.number (α := α)) west) ++ "," ++ ((Gen.iso19111.insert.number (α := α)) east) ++ ",0);")
            self := t'23
            t'16 := (auth, extent_code)
      | _ =>
        match t'18 with
        | _ =>
          let t'24 ← (Gen.iso19111.insert.find_free_code (α := α)) self.db "extent" auth ("EXTENT_" ++ table ++ "_" ++ code)
          let extent_code := t'24
          let description := ((Gen.iso19111.model.ObjectDomain.description (α := α) domain).filter (fun (text : String) => !text.isEmpty)).getD "unknown"
          let t'26 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO extent VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) extent_code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) description) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) description) ++ "'," ++ ((Gen.iso19111.insert.number (α := α)) south) ++ "," ++ ((Gen.iso19111.insert.number (α := α)) north) ++ "," ++ ((Gen.iso19111.insert.number (α := α)) west) ++ "," ++ ((Gen.iso19111.insert.number (α := α)) east) ++ ",0);")
          self := t'26
          t'16 := (auth, extent_code)
    | _ =>
      t'16 := ("PROJ", "EXTENT_UNKNOWN")
    let (extent_auth, extent_code) := t'16
    if (Int.ofNat domains.size) > (1 : Int) then
      usage_code := usage_code.push '_'
      usage_code := usage_code ++ (toString (position + (1 : Int)))
    let t'28 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO usage VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) usage_code) ++ "','" ++ table ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) extent_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) extent_code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) scope_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) scope_code) ++ "');")
    self := t'28
  return self

@[nospecialize] def Gen.iso19111.insert.Writer.free_code {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (table : String) (auth : String) (prototype : String) : (Except Gen.iso19111.model.FactoryError String) :=
  (Gen.iso19111.insert.find_free_code (α := α)) self.db table auth prototype

@[nospecialize] def Gen.iso19111.insert.unit_database_type {α : Type} [Num α] (kind : Gen.iso19111.model.UnitKind) : (Option String) :=
  match kind with | Gen.iso19111.model.UnitKind.Linear => some "length" | Gen.iso19111.model.UnitKind.Angular => some "angle" | Gen.iso19111.model.UnitKind.Scale => some "scale" | Gen.iso19111.model.UnitKind.Time => some "time" | Gen.iso19111.model.UnitKind.Parametric => some "parametric" | Gen.iso19111.model.UnitKind.None | Gen.iso19111.model.UnitKind.Unknown => none

@[nospecialize] def Gen.iso19111.insert.Writer.unit {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) (owner : String) : (Except Gen.iso19111.model.FactoryError ((String × String) × (Gen.iso19111.insert.Writer α))) := do
  let mut self := self
  if ¬ ((Gen.iso19111.model.UnitOfMeasure.code_space' (α := α) unit).isEmpty = true) then
    return ((Gen.iso19111.model.UnitOfMeasure.code_space' (α := α) unit, Gen.iso19111.model.UnitOfMeasure.code' (α := α) unit), self)
  let factor := Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) unit
  let well_known := (let t'1 := Gen.iso19111.model.UnitOfMeasure.kind' (α := α) unit; match t'1 with | Gen.iso19111.model.UnitKind.Linear => (if (Num.eq factor (1.0 : α)) then (some "9001") else (match t'1 with | Gen.iso19111.model.UnitKind.Angular => (if ((Num.abs (factor - (0.017453292519943278 : α))) ≤ ((1.0e-10 : α) * (0.017453292519943278 : α))) then (some "9102") else (match t'1 with | Gen.iso19111.model.UnitKind.Scale => (if (Num.eq factor (1.0 : α)) then (some "9201") else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none))) | _ => (match t'1 with | Gen.iso19111.model.UnitKind.Scale => (if (Num.eq factor (1.0 : α)) then (some "9201") else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none)))) | _ => (match t'1 with | Gen.iso19111.model.UnitKind.Angular => (if ((Num.abs (factor - (0.017453292519943278 : α))) ≤ ((1.0e-10 : α) * (0.017453292519943278 : α))) then (some "9102") else (match t'1 with | Gen.iso19111.model.UnitKind.Scale => (if (Num.eq factor (1.0 : α)) then (some "9201") else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none))) | _ => (match t'1 with | Gen.iso19111.model.UnitKind.Scale => (if (Num.eq factor (1.0 : α)) then (some "9201") else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none))))
  match well_known with
  | some code =>
    return (("EPSG", code), self)
  | _ =>
    pure ()
  let unit_type := (Gen.iso19111.insert.unit_database_type (α := α)) (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) unit)
  let mut sql := "SELECT auth_name, code FROM unit_of_measure WHERE abs(conv_factor - ?) <= 1e-10 * conv_factor"
  let mut params := #[Num.disp factor]
  match unit_type with
  | some unit_type'4 =>
    sql := sql ++ " AND type = ?"
    params := params.push unit_type'4
  | _ =>
    pure ()
  sql := sql ++ " ORDER BY auth_name, code"
  let t'7 ← Gen.iso19111.factory.DatabaseContext.text_rows (α := α) self.db sql params
  for row in t'7 do
    let t'8 := row
    if ¬ ((2 ≤ t'8.size)) then
      continue
    let row_auth := Rs.idx t'8 0
    let row_code := Rs.idx t'8 1
    let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db row_auth
    if (Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) factory row_code).toOption.isSome = true then
      return ((row_auth, row_code), self)
  let some unit_type'9 := unit_type
    | throw (Gen.iso19111.model.FactoryError.Format "Cannot insert this type of UnitOfMeasure")
  let prototype := Rs.replace (Rs.upper (Gen.iso19111.model.UnitOfMeasure.name' (α := α) unit)) (Rs.pChar ' ') "_"
  let t'10 ← Gen.iso19111.insert.Writer.free_code (α := α) self "unit_of_measure" owner prototype
  let code := t'10
  let t'12 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO unit_of_measure VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) owner) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.UnitOfMeasure.name' (α := α) unit)) ++ "','" ++ unit_type'9 ++ "'," ++ ((Gen.iso19111.insert.number (α := α)) factor) ++ ",NULL,0);")
  self := t'12
  return ((owner, code), self)

@[nospecialize] def Gen.iso19111.insert.same_system {α : Type} [Num α] (candidate : (Gen.iso19111.model.CoordinateSystem α)) (system : (Gen.iso19111.model.CoordinateSystem α)) : Bool :=
  (let owned := fun (system'1 : (Gen.iso19111.model.CoordinateSystem α)) => Gen.iso19111.model.CoordinateSystem.axes (α := α) system'1; (decide ((Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) candidate) = (Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) system))) && ((Gen.iso19111.equiv.directions_and_units (α := α)) (owned candidate) (owned system)))

@[nospecialize] def Gen.iso19111.insert.Writer.coordinate_system {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (system : (Gen.iso19111.model.CoordinateSystem α)) (owner_type : String) (owner : String) (owner_code : String) : (Except Gen.iso19111.model.FactoryError ((String × String) × (Gen.iso19111.insert.Writer α))) := do
  let mut self := self
  let axes := Gen.iso19111.model.CoordinateSystem.axes (α := α) system
  let t'1 := axes
  let part__2 := t'1
  if ((part__2.size = 1)) then
    let axis := Rs.idx part__2 0
    let metre := (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) = Gen.iso19111.model.UnitKind.Linear)) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) - (1.0 : α))) < (1.0e-10 : α)))
    if ((metre = true) ∧ ((Gen.iso19111.model.Axis.direction' (α := α) axis) = "up")) ∧ ((match Gen.iso19111.model.Axis.name' (α := α) axis with | "Up" | "Gravity-related height" => true | _ => false) = true) then
      return (("EPSG", "6499"), self)
  else
    match t'1 with
    | _ =>
      pure ()
  let cs_type := match system with | Gen.iso19111.model.CoordinateSystem.Ellipsoidal _ => some "ellipsoidal" | Gen.iso19111.model.CoordinateSystem.Cartesian _ => some "Cartesian" | Gen.iso19111.model.CoordinateSystem.Vertical _ => some "vertical" | _ => none
  let mut sql := "SELECT auth_name, code FROM coordinate_system WHERE dimension = ?"
  let mut params := #[toString (Int.ofNat axes.size)]
  match cs_type with
  | some cs_type'4 =>
    sql := sql ++ " AND type = ?"
    params := params.push cs_type'4
  | _ =>
    pure ()
  sql := sql ++ " ORDER BY auth_name, code"
  let mut known : (Option (String × String)) := none
  let t'7 ← Gen.iso19111.factory.DatabaseContext.text_rows (α := α) self.db sql params
  for row in t'7 do
    let t'8 := row
    if ¬ ((2 ≤ t'8.size)) then
      continue
    let row_auth := Rs.idx t'8 0
    let row_code := Rs.idx t'8 1
    let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db row_auth
    let .ok candidate := Gen.iso19111.factory.AuthorityFactory.create_coordinate_system (α := α) factory row_code
      | continue
    if ((Gen.iso19111.insert.same_system (α := α)) candidate system) = true then
      known := some (row_auth, row_code)
      if (row_auth = "EPSG") ∧ ((match row_code with | "4400" | "6422" | "6423" => true | _ => false) = true) then
        return (known.getD default, self)
  match known with
  | some known'9 =>
    return (known'9, self)
  | _ =>
    pure ()
  let some cs_type'12 := cs_type
    | throw (Gen.iso19111.model.FactoryError.Format "Cannot insert this type of CoordinateSystem")
  let t'13 ← Gen.iso19111.insert.Writer.free_code (α := α) self "coordinate_system" owner ("CS_" ++ owner_type ++ "_" ++ owner_code)
  let code := t'13
  let t'15 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO coordinate_system VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) owner) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','" ++ cs_type'12 ++ "'," ++ (toString (Int.ofNat axes.size)) ++ ");")
  self := t'15
  for (index, axis) in axes.mapIdx fun k x => ((k : Int), x) do
    let (t'16, t'17) ← Gen.iso19111.insert.Writer.unit (α := α) self (Gen.iso19111.model.Axis.unit' (α := α) axis) owner
    self := t'17
    let (unit_auth, unit_code) := t'16
    let t'19 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO axis VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) owner) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (code ++ "_AXIS_" ++ (toString (index + (1 : Int))))) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.Axis.name' (α := α) axis)) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.Axis.abbreviation' (α := α) axis)) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.Axis.direction' (α := α) axis)) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) owner) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "'," ++ (toString (index + (1 : Int))) ++ ",'" ++ ((Gen.iso19111.insert.quote (α := α)) unit_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) unit_code) ++ "');")
    self := t'19
  return ((owner, code), self)

@[nospecialize] def Gen.iso19111.insert.equivalent {α : Type} [Num α] (candidate : (Gen.iso19111.factory.AuthorityObject α)) (object : (Gen.iso19111.factory.AuthorityObject α)) : Bool :=
  match (candidate, object) with | (Gen.iso19111.factory.AuthorityObject.Ellipsoid known, Gen.iso19111.factory.AuthorityObject.Ellipsoid other) => (Gen.iso19111.equiv.ellipsoid_equivalent_loose (α := α)) known other | (Gen.iso19111.factory.AuthorityObject.PrimeMeridian known, Gen.iso19111.factory.AuthorityObject.PrimeMeridian other) => Gen.iso19111.model.PrimeMeridian.is_equivalent_to (α := α) known other | (Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic known), Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic other)) => Gen.iso19111.model.GeodeticReferenceFrame.is_equivalent_to (α := α) known other | (Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical known), Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical other)) => Gen.iso19111.model.VerticalReferenceFrame.is_equivalent_to (α := α) known other | (Gen.iso19111.factory.AuthorityObject.DatumEnsemble known, Gen.iso19111.factory.AuthorityObject.DatumEnsemble other) => Gen.iso19111.model.DatumEnsemble.is_equivalent_to (α := α) known other | _ => false

@[nospecialize] def Gen.iso19111.insert.identifiers_of {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) : (Array Gen.iso19111.model.Identifier) :=
  match object with | Gen.iso19111.factory.AuthorityObject.Ellipsoid ellipsoid => Gen.iso19111.model.Ellipsoid.identifiers (α := α) ellipsoid | Gen.iso19111.factory.AuthorityObject.PrimeMeridian meridian => Gen.iso19111.model.PrimeMeridian.identifiers (α := α) meridian | Gen.iso19111.factory.AuthorityObject.Datum datum => Gen.iso19111.model.Datum.identifiers (α := α) datum | Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble => Gen.iso19111.model.DatumEnsemble.identifiers (α := α) ensemble | _ => #[]

@[nospecialize] def Gen.iso19111.insert.object_type {α : Type} [Num α] (object : (Gen.iso19111.factory.AuthorityObject α)) : Gen.iso19111.factory.ObjectType :=
  match object with | Gen.iso19111.factory.AuthorityObject.Ellipsoid _ => Gen.iso19111.factory.ObjectType.Ellipsoid | Gen.iso19111.factory.AuthorityObject.PrimeMeridian _ => Gen.iso19111.factory.ObjectType.PrimeMeridian | Gen.iso19111.factory.AuthorityObject.DatumEnsemble _ => Gen.iso19111.factory.ObjectType.DatumEnsemble | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical _) => Gen.iso19111.factory.ObjectType.VerticalReferenceFrame | _ => Gen.iso19111.factory.ObjectType.GeodeticReferenceFrame

@[nospecialize] def Gen.iso19111.insert.same_kind {α : Type} [Num α] (factory : (Gen.iso19111.factory.AuthorityFactory α)) (object : (Gen.iso19111.factory.AuthorityObject α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.AuthorityObject α)) := do
  let mut t'1 : (Gen.iso19111.factory.AuthorityObject α) := default
  match object with
  | Gen.iso19111.factory.AuthorityObject.Ellipsoid _ =>
    let t'3 ← Gen.iso19111.factory.AuthorityFactory.create_ellipsoid (α := α) factory code
    t'1 := Gen.iso19111.factory.AuthorityObject.Ellipsoid t'3
  | Gen.iso19111.factory.AuthorityObject.PrimeMeridian _ =>
    let t'5 ← Gen.iso19111.factory.AuthorityFactory.create_prime_meridian (α := α) factory code
    t'1 := Gen.iso19111.factory.AuthorityObject.PrimeMeridian t'5
  | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic _) =>
    let t'7 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum (α := α) factory code
    t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic t'7)
  | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical _) =>
    let t'9 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_datum (α := α) factory code
    t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical t'9)
  | Gen.iso19111.factory.AuthorityObject.DatumEnsemble _ =>
    let t'11 ← Gen.iso19111.factory.AuthorityFactory.create_datum_ensemble (α := α) factory code
    t'1 := Gen.iso19111.factory.AuthorityObject.DatumEnsemble t'11
  | _ =>
    throw ((Gen.iso19111.insert.unsupported (α := α)) "this kind of object")
  return t'1

@[nospecialize] def Gen.iso19111.insert.Writer.existing {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (parent : String) (object : (Gen.iso19111.factory.AuthorityObject α)) : (Except Gen.iso19111.model.FactoryError (Option (String × String))) := do
  let authorities := Gen.iso19111.insert.Writer.authorities (α := α) self parent
  for id' in (Gen.iso19111.insert.identifiers_of (α := α)) object do
    if ¬ ((authorities.any (fun (authority : String) => decide (authority = (Gen.iso19111.model.Identifier.code_space' (α := α) id')))) = true) then
      continue
    let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db (Gen.iso19111.model.Identifier.code_space' (α := α) id')
    match (Gen.iso19111.insert.same_kind (α := α)) factory object (Gen.iso19111.model.Identifier.code' (α := α) id') with
    | .ok candidate =>
      if ((Gen.iso19111.insert.equivalent (α := α)) candidate object) = true then
        return some (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')
    | _ =>
      pure ()
  match object with
  | Gen.iso19111.factory.AuthorityObject.PrimeMeridian meridian =>
    for authority in authorities do
      let t'2 ← Gen.iso19111.factory.DatabaseContext.text_rows (α := α) self.db "SELECT code FROM prime_meridian WHERE auth_name = ? AND name = ?" #[authority, Gen.iso19111.model.PrimeMeridian.name (α := α) meridian]
      let rows := t'2
      let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db authority
      for row in rows do
        let some code := Rs.getO row 0
          | continue
        if ((Option.map (fun (known : (Gen.iso19111.model.PrimeMeridian α)) => Gen.iso19111.model.PrimeMeridian.is_equivalent_to (α := α) known meridian) (Gen.iso19111.factory.AuthorityFactory.create_prime_meridian (α := α) factory code).toOption).getD false) = true then
          return some (authority, code)
    return none
  | _ =>
    pure ()
  for authority in authorities do
    let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db authority
    let t'5 ← Gen.iso19111.factory.AuthorityFactory.create_objects_from_name (α := α) factory (Gen.iso19111.factory.AuthorityObject.name (α := α) object) #[(Gen.iso19111.insert.object_type (α := α)) object] Gen.iso19111.factory.NameMatch.Exact (0 : Int)
    let candidates := t'5
    for candidate in candidates do
      let some id' := Rs.getO ((Gen.iso19111.insert.identifiers_of (α := α)) candidate) 0
        | continue
      if ((Gen.iso19111.insert.equivalent (α := α)) candidate object) = true then
        return some (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')
  return none

@[nospecialize] def Gen.iso19111.insert.Writer.celestial_body {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (semi_major : α) (name : String) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError ((String × String) × (Gen.iso19111.insert.Writer α))) := do
  let mut self := self
  let TOLERANCE : α := (0.005 : α)
  let t'1 ← Gen.iso19111.factory.DatabaseContext.text_rows (α := α) self.db ("SELECT auth_name, code, (ABS(semi_major_axis - ?) / semi_major_axis) AS rel_error FROM celestial_body WHERE rel_error <= " ++ (Num.disp TOLERANCE)) #[Num.disp semi_major]
  let rows := t'1
  match Rs.getO rows 0 with
  | some row =>
    let t'3 := row
    let part__4 := t'3
    if ((2 ≤ part__4.size)) then
      let body_auth := Rs.idx part__4 0
      let body_code := Rs.idx part__4 1
      return ((body_auth, body_code), self)
    else
      match t'3 with
      | _ =>
        pure ()
  | _ =>
    pure ()
  let t'8 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO celestial_body VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) name) ++ "'," ++ ((Gen.iso19111.insert.number (α := α)) semi_major) ++ ");")
  self := t'8
  return ((auth, code), self)

@[nospecialize] def Gen.iso19111.insert.Writer.ellipsoid {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) := do
  let mut self := self
  let object := Gen.iso19111.factory.AuthorityObject.Ellipsoid ellipsoid
  let t'1 ← Gen.iso19111.insert.Writer.existing (α := α) self auth object
  if t'1 = (some (auth, code)) then
    return self
  let major := Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) ellipsoid
  let body_code := "BODY_" ++ code
  let (t'2, t'3) ← Gen.iso19111.insert.Writer.celestial_body (α := α) self (Gen.iso19111.model.Measure.si_value (α := α) major) ("Body of " ++ (Gen.iso19111.model.Ellipsoid.name (α := α) ellipsoid)) auth body_code
  self := t'3
  let (body_auth, body_code'4) := t'2
  let (t'5, t'6) ← Gen.iso19111.insert.Writer.unit (α := α) self (Gen.iso19111.model.Measure.unit' (α := α) major) auth
  self := t'6
  let (unit_auth, unit_code) := t'5
  let (inverse_flattening, semi_minor) := if ((Gen.iso19111.model.Ellipsoid.is_sphere (α := α) ellipsoid) = true) ∨ ((Gen.iso19111.model.Ellipsoid.semi_minor_axis (α := α) ellipsoid).isSome = true) then (let minor := (let t'7 := Gen.iso19111.model.Ellipsoid.semi_minor_axis (α := α) ellipsoid; match t'7 with | some minor => Gen.iso19111.model.Measure.value' (α := α) minor | none => (if ((Gen.iso19111.model.Ellipsoid.is_sphere (α := α) ellipsoid) = true) then (Gen.iso19111.model.Measure.value' (α := α) major) else (match t'7 with | none => (Gen.iso19111.model.Measure.value' (α := α) major) * ((1.0 : α) - ((1.0 : α) / (Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) ellipsoid))) | _ => default)) | _ => (match t'7 with | none => (Gen.iso19111.model.Measure.value' (α := α) major) * ((1.0 : α) - ((1.0 : α) / (Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) ellipsoid))) | _ => default)); ("NULL", (Gen.iso19111.insert.number (α := α)) minor)) else ((Gen.iso19111.insert.number (α := α)) (Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) ellipsoid), "NULL")
  let t'9 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO ellipsoid VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.Ellipsoid.name (α := α) ellipsoid)) ++ "','','" ++ ((Gen.iso19111.insert.quote (α := α)) body_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) body_code'4) ++ "'," ++ ((Gen.iso19111.insert.number (α := α)) (Gen.iso19111.model.Measure.value' (α := α) major)) ++ ",'" ++ ((Gen.iso19111.insert.quote (α := α)) unit_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) unit_code) ++ "'," ++ inverse_flattening ++ "," ++ semi_minor ++ ",0);")
  self := t'9
  return self

@[nospecialize] def Gen.iso19111.insert.Writer.prime_meridian {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (meridian : (Gen.iso19111.model.PrimeMeridian α)) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) := do
  let mut self := self
  let object := Gen.iso19111.factory.AuthorityObject.PrimeMeridian meridian
  let t'1 ← Gen.iso19111.insert.Writer.existing (α := α) self auth object
  if t'1 = (some (auth, code)) then
    return self
  let longitude := Gen.iso19111.model.PrimeMeridian.longitude' (α := α) meridian
  let (t'2, t'3) ← Gen.iso19111.insert.Writer.unit (α := α) self (Gen.iso19111.model.Measure.unit' (α := α) longitude) auth
  self := t'3
  let (unit_auth, unit_code) := t'2
  let t'5 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO prime_meridian VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.PrimeMeridian.name (α := α) meridian)) ++ "'," ++ ((Gen.iso19111.insert.number (α := α)) (Gen.iso19111.model.Measure.value' (α := α) longitude)) ++ ",'" ++ ((Gen.iso19111.insert.quote (α := α)) unit_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) unit_code) ++ "',0);")
  self := t'5
  return self

@[nospecialize] def Gen.iso19111.insert.optional {α : Type} [Num α] (text : (Option String)) : String :=
  match text with | some text'1 => "'" ++ ((Gen.iso19111.insert.quote (α := α)) text'1) ++ "'" | none => "NULL"

@[nospecialize] def Gen.iso19111.insert.Writer.geodetic_datum {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) := do
  let mut self := self
  let object := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic datum)
  let t'1 ← Gen.iso19111.insert.Writer.existing (α := α) self auth object
  if t'1 = (some (auth, code)) then
    return self
  let ellipsoid := Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) datum
  let mut t'2 : (String × String) := default
  let t'3 ← Gen.iso19111.insert.Writer.existing (α := α) self auth (Gen.iso19111.factory.AuthorityObject.Ellipsoid ellipsoid)
  match t'3 with
  | some known =>
    t'2 := known
  | none =>
    let object'4 := Gen.iso19111.factory.AuthorityObject.Ellipsoid ellipsoid
    let t'5 ← Gen.iso19111.insert.Writer.part_code (α := α) self object'4 auth (fun (_ : Unit) => "ELLPS_" ++ code)
    let ellipsoid_code := t'5
    let t'7 ← Gen.iso19111.insert.Writer.ellipsoid (α := α) self ellipsoid auth ellipsoid_code
    self := t'7
    t'2 := (auth, ellipsoid_code)
  let (ellipsoid_auth, ellipsoid_code) := t'2
  let meridian := Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) datum
  let mut t'8 : (String × String) := default
  let t'9 ← Gen.iso19111.insert.Writer.existing (α := α) self auth (Gen.iso19111.factory.AuthorityObject.PrimeMeridian meridian)
  match t'9 with
  | some known =>
    t'8 := known
  | none =>
    let object'10 := Gen.iso19111.factory.AuthorityObject.PrimeMeridian meridian
    let t'11 ← Gen.iso19111.insert.Writer.part_code (α := α) self object'10 auth (fun (_ : Unit) => "PM_" ++ code)
    let meridian_code := t'11
    let t'13 ← Gen.iso19111.insert.Writer.prime_meridian (α := α) self meridian auth meridian_code
    self := t'13
    t'8 := (auth, meridian_code)
  let (meridian_auth, meridian_code) := t'8
  let frame_epoch := (Option.map (Gen.iso19111.insert.number (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.frame_reference_epoch (α := α) datum)).getD ((fun (_ : Unit) => "NULL") ())
  let anchor := (Gen.iso19111.model.GeodeticReferenceFrame.anchor (α := α) datum).filter (fun (text : String) => !text.isEmpty)
  let anchor_epoch := (Option.map (fun (epoch : α) => Num.fixed 3 epoch) (Gen.iso19111.model.GeodeticReferenceFrame.anchor_epoch (α := α) datum)).getD ((fun (_ : Unit) => "NULL") ())
  let t'15 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO geodetic_datum VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) datum)) ++ "','','" ++ ((Gen.iso19111.insert.quote (α := α)) ellipsoid_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) ellipsoid_code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) meridian_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) meridian_code) ++ "'," ++ ((Gen.iso19111.insert.optional (α := α)) (Gen.iso19111.model.GeodeticReferenceFrame.publication_date (α := α) datum)) ++ "," ++ frame_epoch ++ ",NULL," ++ ((Gen.iso19111.insert.optional (α := α)) anchor) ++ "," ++ anchor_epoch ++ ",0);")
  self := t'15
  let t'18 := Gen.iso19111.insert.Writer.usages (α := α) self (Gen.iso19111.model.GeodeticReferenceFrame.domains (α := α) datum) "geodetic_datum" auth code
  match t'18 with
  | .ok t'17 =>
    self := t'17
  | .error _ => pure ()
  Except.map (fun _ => ()) t'18
  return self

@[nospecialize] def Gen.iso19111.insert.Writer.vertical_datum {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) := do
  let mut self := self
  let object := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical datum)
  let t'1 ← Gen.iso19111.insert.Writer.existing (α := α) self auth object
  if t'1 = (some (auth, code)) then
    return self
  let frame_epoch := (Option.map (Gen.iso19111.insert.number (α := α)) (Gen.iso19111.model.VerticalReferenceFrame.frame_reference_epoch (α := α) datum)).getD ((fun (_ : Unit) => "NULL") ())
  let anchor := (Gen.iso19111.model.VerticalReferenceFrame.anchor (α := α) datum).filter (fun (text : String) => !text.isEmpty)
  let anchor_epoch := (Option.map (fun (epoch : α) => Num.fixed 3 epoch) (Gen.iso19111.model.VerticalReferenceFrame.anchor_epoch (α := α) datum)).getD ((fun (_ : Unit) => "NULL") ())
  let t'3 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO vertical_datum VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.VerticalReferenceFrame.name (α := α) datum)) ++ "',''," ++ ((Gen.iso19111.insert.optional (α := α)) (Gen.iso19111.model.VerticalReferenceFrame.publication_date (α := α) datum)) ++ "," ++ frame_epoch ++ ",NULL," ++ ((Gen.iso19111.insert.optional (α := α)) anchor) ++ "," ++ anchor_epoch ++ ",0);")
  self := t'3
  let t'6 := Gen.iso19111.insert.Writer.usages (α := α) self (Gen.iso19111.model.VerticalReferenceFrame.domains (α := α) datum) "vertical_datum" auth code
  match t'6 with
  | .ok t'5 =>
    self := t'5
  | .error _ => pure ()
  Except.map (fun _ => ()) t'6
  return self

@[nospecialize] def Gen.iso19111.insert.Writer.statements_of_datum {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (datum : (Gen.iso19111.model.Datum α)) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) := do
  let mut self := self
  match datum with
  | Gen.iso19111.model.Datum.Geodetic geodetic =>
    let t'4 := Gen.iso19111.insert.Writer.geodetic_datum (α := α) self geodetic auth code
    match t'4 with
    | .ok t'3 =>
      self := t'3
    | .error _ => pure ()
    Except.map (fun _ => ()) t'4
    return self
  | Gen.iso19111.model.Datum.Vertical vertical =>
    let t'8 := Gen.iso19111.insert.Writer.vertical_datum (α := α) self vertical auth code
    match t'8 with
    | .ok t'7 =>
      self := t'7
    | .error _ => pure ()
    Except.map (fun _ => ()) t'8
    return self
  | Gen.iso19111.model.Datum.Engineering _ =>
    throw ((Gen.iso19111.insert.unsupported (α := α)) "an engineering datum")

@[nospecialize] def Gen.iso19111.insert.Writer.datum_ensemble {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (ensemble : (Gen.iso19111.model.DatumEnsemble α)) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) := do
  let mut self := self
  let object := Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble
  let t'1 ← Gen.iso19111.insert.Writer.existing (α := α) self auth object
  if t'1 = (some (auth, code)) then
    return self
  let mut members_id : (Array (String × String)) := #[]
  for (position, member) in (Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble).mapIdx fun k x => ((k : Int), x) do
    let member_object := Gen.iso19111.factory.AuthorityObject.Datum member
    let mut t'2 : (String × String) := default
    let t'3 ← Gen.iso19111.insert.Writer.existing (α := α) self auth member_object
    match t'3 with
    | some known =>
      t'2 := known
    | none =>
      let t'4 ← Gen.iso19111.insert.Writer.part_code (α := α) self member_object auth (fun (_ : Unit) => "MEMBER_" ++ (toString (position + (1 : Int))) ++ "_OF_" ++ code)
      let member_code := t'4
      let t'6 ← Gen.iso19111.insert.Writer.statements_of_datum (α := α) self member auth member_code
      self := t'6
      t'2 := (auth, member_code)
    let (member_auth, member_code) := t'2
    members_id := members_id.push (member_auth, member_code)
  let t'7 ← Rs.okOr (Rs.getO members_id 0) (Gen.iso19111.model.FactoryError.Format "a datum ensemble without members")
  let first := t'7
  let is_geodetic := match Rs.getO (Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble) 0 with | some (Gen.iso19111.model.Datum.Geodetic _) => true | _ => false
  let accuracy := Num.fixed 6 (Gen.iso19111.model.DatumEnsemble.positional_accuracy (α := α) ensemble)
  let table := if is_geodetic = true then "geodetic_datum" else "vertical_datum"
  if is_geodetic = true then
    let t'8 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db first.1) first.2
    let first_datum := t'8
    let t'9 ← Rs.okOr (Option.map (fun (id' : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')) (Rs.getO (Gen.iso19111.model.Ellipsoid.identifiers (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.ellipsoid' (α := α) first_datum)) 0)) ((Gen.iso19111.insert.unsupported (α := α)) "an ellipsoid without identifier")
    let (ellipsoid_auth, ellipsoid_code) := t'9
    let t'10 ← Rs.okOr (Option.map (fun (id' : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')) (Rs.getO (Gen.iso19111.model.PrimeMeridian.identifiers (α := α) (Gen.iso19111.model.GeodeticReferenceFrame.prime_meridian' (α := α) first_datum)) 0)) ((Gen.iso19111.insert.unsupported (α := α)) "a prime meridian without identifier")
    let (meridian_auth, meridian_code) := t'10
    let t'12 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO geodetic_datum VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble)) ++ "','','" ++ ((Gen.iso19111.insert.quote (α := α)) ellipsoid_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) ellipsoid_code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) meridian_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) meridian_code) ++ "',NULL,NULL," ++ accuracy ++ "," ++ ((Gen.iso19111.insert.optional (α := α)) ((Gen.iso19111.model.GeodeticReferenceFrame.anchor (α := α) first_datum).filter (fun (text : String) => !text.isEmpty))) ++ "," ++ ((Option.map (fun (epoch : α) => Num.fixed 3 epoch) (Gen.iso19111.model.GeodeticReferenceFrame.anchor_epoch (α := α) first_datum)).getD ((fun (_ : Unit) => "NULL") ())) ++ ",0);")
    self := t'12
  else
    let t'13 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_datum (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db first.1) first.2
    let first_datum := t'13
    let t'15 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO vertical_datum VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble)) ++ "','',NULL,NULL," ++ accuracy ++ "," ++ ((Gen.iso19111.insert.optional (α := α)) ((Gen.iso19111.model.VerticalReferenceFrame.anchor (α := α) first_datum).filter (fun (text : String) => !text.isEmpty))) ++ "," ++ ((Option.map (fun (epoch : α) => Num.fixed 3 epoch) (Gen.iso19111.model.VerticalReferenceFrame.anchor_epoch (α := α) first_datum)).getD ((fun (_ : Unit) => "NULL") ())) ++ ",0);")
    self := t'15
  let t'17 ← Gen.iso19111.insert.Writer.usages (α := α) self (Gen.iso19111.model.DatumEnsemble.domains (α := α) ensemble) table auth code
  self := t'17
  let member_table := if is_geodetic = true then "geodetic_datum_ensemble_member" else "vertical_datum_ensemble_member"
  for (position, (member_auth, member_code)) in members_id.mapIdx fun k x => ((k : Int), x) do
    let t'19 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO " ++ member_table ++ " VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) member_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) member_code) ++ "'," ++ (toString (position + (1 : Int))) ++ ");")
    self := t'19
  return self

@[nospecialize] def Gen.iso19111.insert.Writer.geodetic {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (crs : (Gen.iso19111.model.GeodeticCRS α)) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) := do
  let mut self := self
  let mut t'1 : (String × String) := default
  match Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) crs with
  | some ensemble =>
    let object := Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble
    let t'3 ← Gen.iso19111.insert.Writer.existing (α := α) self auth object
    match t'3 with
    | some known =>
      t'1 := known
    | none =>
      let t'4 ← Gen.iso19111.insert.Writer.part_code (α := α) self object auth (fun (_ : Unit) => "GEODETIC_DATUM_" ++ code)
      let datum_code := t'4
      let t'6 ← Gen.iso19111.insert.Writer.datum_ensemble (α := α) self ensemble auth datum_code
      self := t'6
      t'1 := (auth, datum_code)
  | _ =>
    match Gen.iso19111.model.GeodeticCRS.datum (α := α) crs with
    | some datum =>
      let object := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic datum)
      let t'9 ← Gen.iso19111.insert.Writer.existing (α := α) self auth object
      match t'9 with
      | some known =>
        t'1 := known
      | none =>
        let t'10 ← Gen.iso19111.insert.Writer.part_code (α := α) self object auth (fun (_ : Unit) => "GEODETIC_DATUM_" ++ code)
        let datum_code := t'10
        let t'12 ← Gen.iso19111.insert.Writer.geodetic_datum (α := α) self datum auth datum_code
        self := t'12
        t'1 := (auth, datum_code)
    | _ =>
      throw ((Gen.iso19111.insert.unsupported (α := α)) "a geodetic CRS without a datum")
  let (datum_auth, datum_code) := t'1
  let (t'14, t'15) ← Gen.iso19111.insert.Writer.coordinate_system (α := α) self (Gen.iso19111.model.GeodeticCRS.coordinate_system (α := α) crs) "GEODETIC_CRS" auth code
  self := t'15
  let (cs_auth, cs_code) := t'14
  let axes := Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.GeodeticCRS.coordinate_system (α := α) crs)).size
  let mut t'16 : String := default
  let t'17 := crs
  match t'17 with
  | Gen.iso19111.model.GeodeticCRS.Geographic _ =>
    if (axes = (3 : Int)) then
      t'16 := "geographic 3D"
    else
      match t'17 with
      | Gen.iso19111.model.GeodeticCRS.Geocentric _ =>
        if (axes = (3 : Int)) then
          t'16 := "geocentric"
        else
          match t'17 with
          | Gen.iso19111.model.GeodeticCRS.Geographic _ =>
            t'16 := "geographic 2D"
          | Gen.iso19111.model.GeodeticCRS.Geocentric _ | Gen.iso19111.model.GeodeticCRS.Spherical _ =>
            throw ((Gen.iso19111.insert.unsupported (α := α)) "this kind of geodetic CRS")
          | _ =>
            throw default
      | _ =>
        match t'17 with
        | Gen.iso19111.model.GeodeticCRS.Geographic _ =>
          t'16 := "geographic 2D"
        | Gen.iso19111.model.GeodeticCRS.Geocentric _ | Gen.iso19111.model.GeodeticCRS.Spherical _ =>
          throw ((Gen.iso19111.insert.unsupported (α := α)) "this kind of geodetic CRS")
        | _ =>
          throw default
  | _ =>
    match t'17 with
    | Gen.iso19111.model.GeodeticCRS.Geocentric _ =>
      if (axes = (3 : Int)) then
        t'16 := "geocentric"
      else
        match t'17 with
        | Gen.iso19111.model.GeodeticCRS.Geographic _ =>
          t'16 := "geographic 2D"
        | Gen.iso19111.model.GeodeticCRS.Geocentric _ | Gen.iso19111.model.GeodeticCRS.Spherical _ =>
          throw ((Gen.iso19111.insert.unsupported (α := α)) "this kind of geodetic CRS")
        | _ =>
          throw default
    | _ =>
      match t'17 with
      | Gen.iso19111.model.GeodeticCRS.Geographic _ =>
        t'16 := "geographic 2D"
      | Gen.iso19111.model.GeodeticCRS.Geocentric _ | Gen.iso19111.model.GeodeticCRS.Spherical _ =>
        throw ((Gen.iso19111.insert.unsupported (α := α)) "this kind of geodetic CRS")
      | _ =>
        throw default
  let kind := t'16
  let t'30 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO geodetic_crs VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.GeodeticCRS.name (α := α) crs)) ++ "','','" ++ kind ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) cs_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) cs_code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) datum_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) datum_code) ++ "',NULL,0);")
  self := t'30
  let t'33 := Gen.iso19111.insert.Writer.usages (α := α) self (Gen.iso19111.model.GeodeticCRS.domains (α := α) crs) "geodetic_crs" auth code
  match t'33 with
  | .ok t'32 =>
    self := t'32
  | .error _ => pure ()
  Except.map (fun _ => ()) t'33
  return self

@[nospecialize] def Gen.iso19111.insert.Writer.conversion {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (conversion : (Gen.iso19111.model.Conversion α)) (domains : (Array (Gen.iso19111.model.ObjectDomain α))) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) := do
  let mut self := self
  let MAX_PARAMS : Int := (7 : Int)
  let method := Gen.iso19111.model.Conversion.method' (α := α) conversion
  let mut t'1 : (String × String) := default
  match Rs.getO (Gen.iso19111.model.OperationMethod.identifiers (α := α) method) 0 with
  | some id' =>
    t'1 := (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')
  | none =>
    let t'4 := (Gen.iso19111.parammap.method_by_name (α := α)) (Gen.iso19111.model.OperationMethod.name' (α := α) method)
    match t'4 with
    | some map =>
      if (map.epsg_code > (0 : Int)) then
        t'1 := ("EPSG", toString map.epsg_code)
      else
        match t'4 with
        | some ({ proj_name := some proj, proj_aux := proj_aux, .. }) =>
          t'1 := ("PROJ", match proj_aux with | some aux => proj ++ " " ++ aux | none => proj)
        | _ =>
          throw (Gen.iso19111.model.FactoryError.Format "Cannot insert projection with method without identifier")
    | _ =>
      match t'4 with
      | some ({ proj_name := some proj, proj_aux := proj_aux, .. }) =>
        t'1 := ("PROJ", match proj_aux with | some aux => proj ++ " " ++ aux | none => proj)
      | _ =>
        throw (Gen.iso19111.model.FactoryError.Format "Cannot insert projection with method without identifier")
  let (method_auth, method_code) := t'1
  let mapping := if method_auth = "EPSG" then ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) method_code).toOption.bind (Gen.iso19111.parammap.method_by_code (α := α))) else ((Gen.iso19111.parammap.method_by_name (α := α)) (Gen.iso19111.model.OperationMethod.name' (α := α) method))
  let sources := Gen.iso19111.model.Conversion.parameters' (α := α) conversion
  if (Int.ofNat sources.size) > MAX_PARAMS then
    throw (Gen.iso19111.model.FactoryError.Format ("Cannot insert projection with more than " ++ (toString MAX_PARAMS) ++ " parameters"))
  let mut ordered : (Array (Gen.iso19111.model.Parameter α)) := #[]
  match mapping with
  | some map =>
    for wanted in map.params do
      ordered := ordered ++ (sources.filter (fun (parameter : (Gen.iso19111.model.Parameter α)) => decide ((Gen.iso19111.model.Parameter.name' (α := α) parameter) = wanted.wkt2_name)))
  | _ =>
    pure ()
  if (Int.ofNat ordered.size) ≠ (Int.ofNat sources.size) then
    ordered := sources
  let mut sql := "INSERT INTO conversion VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.Conversion.name (α := α) conversion)) ++ "','','" ++ ((Gen.iso19111.insert.quote (α := α)) method_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) method_code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.OperationMethod.name' (α := α) method)) ++ "'"
  for parameter in ordered do
    let mut t'7 : (String × String) := default
    if (Gen.iso19111.model.Parameter.code_space' (α := α) parameter).isEmpty = true then
      let epsg := (Option.map (fun (param : Gen.iso19111.parammap.ParamMap) => param.epsg_code) (mapping.bind (fun (map : Gen.iso19111.parammap.MethodMap) => map.params.find? (fun (p : Gen.iso19111.parammap.ParamMap) => decide (p.wkt2_name = (Gen.iso19111.model.Parameter.name' (α := α) parameter)))))).getD (0 : Int)
      if epsg = (0 : Int) then
        throw (Gen.iso19111.model.FactoryError.Format "Cannot insert projection with method parameter without identifier")
      t'7 := ("EPSG", toString epsg)
    else
      t'7 := (Gen.iso19111.model.Parameter.code_space' (α := α) parameter, Gen.iso19111.model.Parameter.code' (α := α) parameter)
    let (param_auth, param_code) := t'7
    let Gen.iso19111.model.ParameterValue.Measure measure := Gen.iso19111.model.Parameter.value' (α := α) parameter
      | throw (Gen.iso19111.model.FactoryError.Format "Cannot insert projection with non-numeric parameter value")
    let (t'9, t'10) ← Gen.iso19111.insert.Writer.unit (α := α) self (Gen.iso19111.model.Measure.unit' (α := α) measure) auth
    self := t'10
    let (unit_auth, unit_code) := t'9
    sql := sql ++ (",'" ++ ((Gen.iso19111.insert.quote (α := α)) param_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) param_code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.Parameter.name' (α := α) parameter)) ++ "'," ++ ((Gen.iso19111.insert.number (α := α)) (Gen.iso19111.model.Measure.value' (α := α) measure)) ++ ",'" ++ ((Gen.iso19111.insert.quote (α := α)) unit_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) unit_code) ++ "'")
  for _ in Rs.rangeI (Int.ofNat ordered.size) MAX_PARAMS do
    sql := sql ++ ",NULL,NULL,NULL,NULL,NULL,NULL"
  sql := sql ++ ",0);"
  let t'12 ← Gen.iso19111.insert.Writer.push (α := α) self sql
  self := t'12
  let t'15 := Gen.iso19111.insert.Writer.usages (α := α) self domains "conversion" auth code
  match t'15 with
  | .ok t'14 =>
    self := t'14
  | .error _ => pure ()
  Except.map (fun _ => ()) t'15
  return self

@[nospecialize] def Gen.iso19111.insert.Writer.vertical_crs {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (crs : (Gen.iso19111.model.VerticalCRS α)) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) := do
  let mut self := self
  let mut t'1 : (String × String) := default
  match Gen.iso19111.model.VerticalCRS.datum_ensemble (α := α) crs with
  | some ensemble =>
    let object := Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble
    let t'3 ← Gen.iso19111.insert.Writer.existing (α := α) self auth object
    match t'3 with
    | some known =>
      t'1 := known
    | none =>
      let t'4 ← Gen.iso19111.insert.Writer.part_code (α := α) self object auth (fun (_ : Unit) => "VERTICAL_DATUM_" ++ code)
      let datum_code := t'4
      let t'6 ← Gen.iso19111.insert.Writer.datum_ensemble (α := α) self ensemble auth datum_code
      self := t'6
      t'1 := (auth, datum_code)
  | _ =>
    match Gen.iso19111.model.VerticalCRS.datum' (α := α) crs with
    | some datum =>
      let object := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical datum)
      let t'9 ← Gen.iso19111.insert.Writer.existing (α := α) self auth object
      match t'9 with
      | some known =>
        t'1 := known
      | none =>
        let t'10 ← Gen.iso19111.insert.Writer.part_code (α := α) self object auth (fun (_ : Unit) => "VERTICAL_DATUM_" ++ code)
        let datum_code := t'10
        let t'12 ← Gen.iso19111.insert.Writer.vertical_datum (α := α) self datum auth datum_code
        self := t'12
        t'1 := (auth, datum_code)
    | _ =>
      throw ((Gen.iso19111.insert.unsupported (α := α)) "a vertical CRS without a datum")
  let (datum_auth, datum_code) := t'1
  let (t'14, t'15) ← Gen.iso19111.insert.Writer.coordinate_system (α := α) self (Gen.iso19111.model.CoordinateSystem.Vertical (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) crs)) "VERTICAL_CRS" auth code
  self := t'15
  let (cs_auth, cs_code) := t'14
  let t'17 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO vertical_crs VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.VerticalCRS.name (α := α) crs)) ++ "','','" ++ ((Gen.iso19111.insert.quote (α := α)) cs_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) cs_code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) datum_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) datum_code) ++ "',0);")
  self := t'17
  let t'20 := Gen.iso19111.insert.Writer.usages (α := α) self (Gen.iso19111.model.VerticalCRS.domains (α := α) crs) "vertical_crs" auth code
  match t'20 with
  | .ok t'19 =>
    self := t'19
  | .error _ => pure ()
  Except.map (fun _ => ()) t'20
  return self

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.iso19111.insert.Writer.compound_crs.Cycle (α : Type) [Num α] where
  iso19111_insert_Writer_compound_crs : ∀ (self : (Gen.iso19111.insert.Writer α)) (crs : (Gen.iso19111.model.CompoundCRS α)) (auth : String) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α))
  iso19111_insert_Writer_crs : ∀ (self : (Gen.iso19111.insert.Writer α)) (crs : (Gen.iso19111.model.Crs α)) (auth : String) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α))
  iso19111_insert_Writer_projected : ∀ (self : (Gen.iso19111.insert.Writer α)) (crs : (Gen.iso19111.model.ProjectedCRS α)) (auth : String) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α))

@[nospecialize] def Gen.iso19111.insert.Writer.compound_crs.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.insert.Writer.compound_crs.Cycle α) (self : (Gen.iso19111.insert.Writer α)) (crs : (Gen.iso19111.model.CompoundCRS α)) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) := do
  let mut self := self
  let components := Gen.iso19111.model.CompoundCRS.components' (α := α) crs
  let t'1 := components
  if ¬ ((t'1.size = 2)) then
    throw (Gen.iso19111.model.FactoryError.Format "Cannot insert compound CRS with number of components != 2")
  let first := Rs.idx t'1 0
  let second := Rs.idx t'1 1
  let mut authorities := self.allowed
  authorities := authorities.push auth
  let mut components_id : (Array (String × String)) := #[]
  for (position, component) in #[first, second].mapIdx fun k x => ((k : Int), x) do
    let mut found : (Option (String × String)) := none
    for authority in authorities do
      let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db authority
      for (candidate, confidence) in Gen.iso19111.model.Crs.identify_with (α := α) component (some factory) do
        if confidence = (100 : Int) then
          match Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) candidate) 0 with
          | some id' =>
            found := some (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')
            break
          | _ =>
            pure ()
        if found.isSome = true then
          break
    let mut t'4 : (String × String) := default
    match found with
    | some known =>
      t'4 := known
    | none =>
      let object := Gen.iso19111.factory.AuthorityObject.Crs component
      let t'7 ← Gen.iso19111.insert.Writer.part_code (α := α) self object auth (fun (_ : Unit) => "COMPONENT_" ++ code ++ "_" ++ (toString (position + (1 : Int))))
      let component_code := t'7
      let t'9 ← (rec' ()).iso19111_insert_Writer_crs self component auth component_code
      self := t'9
      t'4 := (auth, component_code)
    let (component_auth, component_code) := t'4
    components_id := components_id.push (component_auth, component_code)
  let t'10 := components_id
  if ¬ ((t'10.size = 2)) then
    throw ((Gen.iso19111.insert.unsupported (α := α)) "a compound CRS with other than two components")
  let first_auth := (Rs.idx t'10 0).1
  let first_code := (Rs.idx t'10 0).2
  let second_auth := (Rs.idx t'10 1).1
  let second_code := (Rs.idx t'10 1).2
  let t'12 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO compound_crs VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.CompoundCRS.name (α := α) crs)) ++ "','','" ++ ((Gen.iso19111.insert.quote (α := α)) first_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) first_code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) second_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) second_code) ++ "',0);")
  self := t'12
  let t'15 := Gen.iso19111.insert.Writer.usages (α := α) self (Gen.iso19111.model.CompoundCRS.domains (α := α) crs) "compound_crs" auth code
  match t'15 with
  | .ok t'14 =>
    self := t'14
  | .error _ => pure ()
  Except.map (fun _ => ()) t'15
  return self

@[nospecialize] def Gen.iso19111.insert.Writer.crs.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.insert.Writer.compound_crs.Cycle α) (self : (Gen.iso19111.insert.Writer α)) (crs : (Gen.iso19111.model.Crs α)) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) := do
  let mut self := self
  for authority in Gen.iso19111.insert.Writer.authorities (α := α) self auth do
    let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db authority
    for (candidate, confidence) in Gen.iso19111.model.Crs.identify_with (α := α) crs (some factory) do
      if confidence ≠ (100 : Int) then
        continue
      let known := (Gen.iso19111.model.Crs.identifiers (α := α) candidate).any (fun (id' : Gen.iso19111.model.Identifier) => (decide ((Gen.iso19111.model.Identifier.code_space' (α := α) id') = auth)) && (decide ((Gen.iso19111.model.Identifier.code' (α := α) id') = code)))
      if known = true then
        return self
  match crs with
  | Gen.iso19111.model.Crs.Geographic geographic =>
    let t'4 := Gen.iso19111.insert.Writer.geodetic (α := α) self (Gen.iso19111.model.GeodeticCRS.Geographic geographic) auth code
    match t'4 with
    | .ok t'3 =>
      self := t'3
    | .error _ => pure ()
    Except.map (fun _ => ()) t'4
    return self
  | Gen.iso19111.model.Crs.Geodetic geodetic =>
    let t'8 := Gen.iso19111.insert.Writer.geodetic (α := α) self geodetic auth code
    match t'8 with
    | .ok t'7 =>
      self := t'7
    | .error _ => pure ()
    Except.map (fun _ => ()) t'8
    return self
  | Gen.iso19111.model.Crs.Projected projected =>
    let t'12 := (rec' ()).iso19111_insert_Writer_projected self projected auth code
    match t'12 with
    | .ok t'11 =>
      self := t'11
    | .error _ => pure ()
    Except.map (fun _ => ()) t'12
    return self
  | Gen.iso19111.model.Crs.Vertical vertical =>
    let t'16 := Gen.iso19111.insert.Writer.vertical_crs (α := α) self vertical auth code
    match t'16 with
    | .ok t'15 =>
      self := t'15
    | .error _ => pure ()
    Except.map (fun _ => ()) t'16
    return self
  | Gen.iso19111.model.Crs.Compound compound =>
    let t'20 := (rec' ()).iso19111_insert_Writer_compound_crs self compound auth code
    match t'20 with
    | .ok t'19 =>
      self := t'19
    | .error _ => pure ()
    Except.map (fun _ => ()) t'20
    return self
  | Gen.iso19111.model.Crs.Bound bound =>
    let base := Gen.iso19111.model.BoundCRS.source_crs (α := α) bound
    let t'24 := (rec' ()).iso19111_insert_Writer_crs self base auth code
    match t'24 with
    | .ok t'23 =>
      self := t'23
    | .error _ => pure ()
    Except.map (fun _ => ()) t'24
    return self
  | _ =>
    throw ((Gen.iso19111.insert.unsupported (α := α)) "this kind of CRS")

@[nospecialize] def Gen.iso19111.insert.Writer.projected.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.insert.Writer.compound_crs.Cycle α) (self : (Gen.iso19111.insert.Writer α)) (crs : (Gen.iso19111.model.ProjectedCRS α)) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) := do
  let mut self := self
  let base := Gen.iso19111.model.ProjectedCRS.base_crs (α := α) crs
  let mut known_base : (Option (String × String)) := none
  for authority in Gen.iso19111.insert.Writer.authorities (α := α) self auth do
    if known_base.isSome = true then
      break
    let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db authority
    for (candidate, confidence) in Gen.iso19111.model.GeodeticCRS.identify_with (α := α) base (some factory) do
      if confidence ≠ (100 : Int) then
        continue
      match Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) candidate) 0 with
      | some id' =>
        known_base := some (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')
        break
      | _ =>
        pure ()
  let mut t'3 : (String × String) := default
  match known_base with
  | some known =>
    t'3 := known
  | none =>
    let base_code := "GEODETIC_CRS_" ++ code
    let t'7 ← (rec' ()).iso19111_insert_Writer_crs self (Gen.iso19111.model.Crs.Geodetic base) auth base_code
    self := t'7
    t'3 := (auth, base_code)
  let (base_auth, base_code) := t'3
  let conversion := Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) crs
  let t'8 ← Gen.iso19111.insert.Writer.part_code (α := α) self (Gen.iso19111.factory.AuthorityObject.Operation (Gen.iso19111.model.CoordinateOperation.Conversion conversion)) auth (fun (_ : Unit) => "CONVERSION_" ++ code)
  let conversion_code := t'8
  let t'10 ← Gen.iso19111.insert.Writer.conversion (α := α) self conversion (Gen.iso19111.model.ProjectedCRS.domains (α := α) crs) auth conversion_code
  self := t'10
  let (t'11, t'12) ← Gen.iso19111.insert.Writer.coordinate_system (α := α) self (Gen.iso19111.model.CoordinateSystem.Cartesian (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) crs)) "PROJECTED_CRS" auth code
  self := t'12
  let (cs_auth, cs_code) := t'11
  let t'14 ← Gen.iso19111.insert.Writer.push (α := α) self ("INSERT INTO projected_crs VALUES('" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) (Gen.iso19111.model.ProjectedCRS.name (α := α) crs)) ++ "','','" ++ ((Gen.iso19111.insert.quote (α := α)) cs_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) cs_code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) base_auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) base_code) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) auth) ++ "','" ++ ((Gen.iso19111.insert.quote (α := α)) conversion_code) ++ "',NULL,0);")
  self := t'14
  let t'17 := Gen.iso19111.insert.Writer.usages (α := α) self (Gen.iso19111.model.ProjectedCRS.domains (α := α) crs) "projected_crs" auth code
  match t'17 with
  | .ok t'16 =>
    self := t'16
  | .error _ => pure ()
  Except.map (fun _ => ()) t'17
  return self

@[nospecialize] def Gen.iso19111.insert.Writer.compound_crs.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.iso19111.insert.Writer.compound_crs.Cycle α :=
  match n with
  | 0 => fun _ => {
      iso19111_insert_Writer_compound_crs := fun self crs auth code => default
      iso19111_insert_Writer_crs := fun self crs auth code => default
      iso19111_insert_Writer_projected := fun self crs auth code => default
    }
  | n + 1 => fun _ => {
      iso19111_insert_Writer_compound_crs := fun self crs auth code => Gen.iso19111.insert.Writer.compound_crs.once (α := α) (Gen.iso19111.insert.Writer.compound_crs.deep (α := α) n) self crs auth code
      iso19111_insert_Writer_crs := fun self crs auth code => Gen.iso19111.insert.Writer.crs.once (α := α) (Gen.iso19111.insert.Writer.compound_crs.deep (α := α) n) self crs auth code
      iso19111_insert_Writer_projected := fun self crs auth code => Gen.iso19111.insert.Writer.projected.once (α := α) (Gen.iso19111.insert.Writer.compound_crs.deep (α := α) n) self crs auth code
    }

@[nospecialize] def Gen.iso19111.insert.Writer.compound_crs {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (crs : (Gen.iso19111.model.CompoundCRS α)) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) :=
  Gen.iso19111.insert.Writer.compound_crs.once (α := α) (Gen.iso19111.insert.Writer.compound_crs.deep (α := α) Rs.loopFuel) self crs auth code

@[nospecialize] def Gen.iso19111.insert.Writer.crs {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (crs : (Gen.iso19111.model.Crs α)) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) :=
  Gen.iso19111.insert.Writer.crs.once (α := α) (Gen.iso19111.insert.Writer.compound_crs.deep (α := α) Rs.loopFuel) self crs auth code

@[nospecialize] def Gen.iso19111.insert.Writer.projected {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (crs : (Gen.iso19111.model.ProjectedCRS α)) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) :=
  Gen.iso19111.insert.Writer.projected.once (α := α) (Gen.iso19111.insert.Writer.compound_crs.deep (α := α) Rs.loopFuel) self crs auth code

@[nospecialize] def Gen.iso19111.insert.Writer.object {α : Type} [Num α] (self : (Gen.iso19111.insert.Writer α)) (object : (Gen.iso19111.factory.AuthorityObject α)) (auth : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.insert.Writer α)) := do
  let mut self := self
  match object with
  | Gen.iso19111.factory.AuthorityObject.Ellipsoid ellipsoid =>
    let t'4 := Gen.iso19111.insert.Writer.ellipsoid (α := α) self ellipsoid auth code
    match t'4 with
    | .ok t'3 =>
      self := t'3
    | .error _ => pure ()
    Except.map (fun _ => ()) t'4
    return self
  | Gen.iso19111.factory.AuthorityObject.PrimeMeridian meridian =>
    let t'8 := Gen.iso19111.insert.Writer.prime_meridian (α := α) self meridian auth code
    match t'8 with
    | .ok t'7 =>
      self := t'7
    | .error _ => pure ()
    Except.map (fun _ => ()) t'8
    return self
  | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic datum) =>
    let t'12 := Gen.iso19111.insert.Writer.geodetic_datum (α := α) self datum auth code
    match t'12 with
    | .ok t'11 =>
      self := t'11
    | .error _ => pure ()
    Except.map (fun _ => ()) t'12
    return self
  | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical datum) =>
    let t'16 := Gen.iso19111.insert.Writer.vertical_datum (α := α) self datum auth code
    match t'16 with
    | .ok t'15 =>
      self := t'15
    | .error _ => pure ()
    Except.map (fun _ => ()) t'16
    return self
  | Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble =>
    let t'20 := Gen.iso19111.insert.Writer.datum_ensemble (α := α) self ensemble auth code
    match t'20 with
    | .ok t'19 =>
      self := t'19
    | .error _ => pure ()
    Except.map (fun _ => ()) t'20
    return self
  | Gen.iso19111.factory.AuthorityObject.Crs crs =>
    let t'24 := Gen.iso19111.insert.Writer.crs (α := α) self crs auth code
    match t'24 with
    | .ok t'23 =>
      self := t'23
    | .error _ => pure ()
    Except.map (fun _ => ()) t'24
    return self
  | _ =>
    throw ((Gen.iso19111.insert.unsupported (α := α)) "this kind of object")

@[nospecialize] def Gen.iso19111.insert.InsertSession.statements_for {α : Type} [Num α] (self : (Gen.iso19111.insert.InsertSession α)) (object : (Gen.iso19111.factory.AuthorityObject α)) (auth_name : String) (code : String) (components : Gen.iso19111.insert.ComponentCodes) (allowed : (Array String)) : (Except Gen.iso19111.model.FactoryError (Array String)) := do
  let mut writer := ({ db := self.db, allowed := allowed, components := components, statements := #[] } : (Gen.iso19111.insert.Writer α))
  let t'2 ← Gen.iso19111.insert.Writer.object (α := α) writer object auth_name code
  writer := t'2
  return writer.statements

@[nospecialize] def Gen.iso19111.insert.insert_statements {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (object : (Gen.iso19111.factory.AuthorityObject α)) (auth_name : String) (code : String) (components : Gen.iso19111.insert.ComponentCodes) (allowed : (Array String)) : (Except Gen.iso19111.model.FactoryError (Array String)) := do
  let t'1 ← (Gen.iso19111.insert.InsertSession.start (α := α)) db
  Gen.iso19111.insert.InsertSession.statements_for (α := α) t'1 object auth_name code components allowed

@[nospecialize] def Gen.iso19111.insert.InsertSession.drop {α : Type} [Num α] (self : (Gen.iso19111.insert.InsertSession α)) : (Gen.iso19111.insert.InsertSession α) := Id.run do
  let mut self := self
  self := ({ self with db := ({ self.db with insert_session := false } : (Gen.iso19111.factory.DatabaseContext α)) } : (Gen.iso19111.insert.InsertSession α))
  return self

end ProjModel

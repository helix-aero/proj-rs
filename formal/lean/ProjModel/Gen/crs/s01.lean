-- Written by formal/extract from src/crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s00
import ProjModel.Gen.engine.s00
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.crs.init_section_from_text {α : Type} [Num α] (text : String) (section' : String) : (Except Gen.engine.CreateError String) := do
  let header := "<" ++ section' ++ ">"
  let mut lines := (Rs.lines text).map (Gen.crs.chomp_init_line (α := α))
  let t'1 ← Rs.okOr (lines.findSome? (fun (line : String) => Rs.stripPrefix line (Rs.pStr header))) (Gen.engine.CreateError.IllegalValue "init")
  let first := t'1
  let mut body := first
  for line in lines do
    if (Rs.contains body (Rs.pChar '<')) = true then
      break
    body := body.push ' '
    body := body ++ line
  let body'2 : String := (Rs.getO (Rs.split body (Rs.pChar '<')) 0).getD default
  return Rs.join (Rs.words body'2) " "

@[nospecialize] def Gen.crs.column_text_opt {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option String)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) row index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Integer value =>
    return some (toString value)
  | Gen.outside.ValueRef.Real value =>
    return some ((Gen.crs.format_f64 (α := α)) value)
  | Gen.outside.ValueRef.Text bytes =>
    return some (Rs.fromUtf8Lossy bytes)
  | Gen.outside.ValueRef.Blob _ =>
    return none

@[nospecialize] def Gen.crs.column_text {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError String) := do
  let t'1 ← (Gen.crs.column_text_opt (α := α)) row index
  Rs.okOr t'1 (Gen.outside.SqlError.InvalidColumnType index "null" Gen.outside.Type'.Null)

@[nospecialize] def Gen.crs.column_f64_opt {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option α)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) row index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Real value =>
    return some value
  | Gen.outside.ValueRef.Integer value =>
    return some ((Gen.crs.i64_to_f64 (α := α)) value)
  | Gen.outside.ValueRef.Text bytes =>
    let text := Rs.fromUtf8Lossy bytes
    Except.mapError (fun (error : Unit) => Gen.outside.SqlError.ToSqlConversionFailure "") (Except.map some (Rs.parseF text : Except Unit α))
  | Gen.outside.ValueRef.Blob _ =>
    return none

@[nospecialize] def Gen.crs.column_f64 {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError α) := do
  let t'1 ← (Gen.crs.column_f64_opt (α := α)) row index
  Rs.okOr t'1 (Gen.outside.SqlError.InvalidColumnType index "null" Gen.outside.Type'.Null)

@[nospecialize] def Gen.crs.earth_of {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : Int) : (Except Gen.outside.SqlError (Gen.crs.Earth α)) :=
  (Gen.outside.Connection.query_row (α := α) connection "SELECT d.auth_name, d.code,\n                e.semi_major_axis, e.inv_flattening, e.semi_minor_axis,\n                u.conv_factor\n         FROM geodetic_crs g\n         JOIN geodetic_datum d\n           ON d.auth_name = g.datum_auth_name AND d.code = g.datum_code\n         JOIN ellipsoid e\n           ON e.auth_name = d.ellipsoid_auth_name AND e.code = d.ellipsoid_code\n         JOIN unit_of_measure u\n           ON u.auth_name = e.uom_auth_name AND u.code = e.uom_code\n         WHERE g.auth_name = 'EPSG' AND g.code = ?1" #[(Gen.outside.ValueRef.Integer code)] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← (Gen.crs.column_f64_opt (α := α)) row (5 : Int)
          let factor := t'1.getD (1.0 : α)
          let t'2 ← (Gen.crs.column_f64 (α := α)) row (2 : Int)
          let a := t'2 * factor
          let t'3 ← (Gen.crs.column_f64_opt (α := α)) row (3 : Int)
          let rf := t'3
          let t'4 ← (Gen.crs.column_f64_opt (α := α)) row (4 : Int)
          let b := Option.map (fun (axis : α) => axis * factor) t'4
          let t'5 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'6 ← (Gen.crs.column_text (α := α)) row (1 : Int)
          return ({ a := a, rf := rf, b := b, datum_auth := t'5, datum_code := t'6 } : (Gen.crs.Earth α)))) : (Except Gen.outside.SqlError (Gen.crs.Earth α)))

@[nospecialize] def Gen.crs.unsupported {α : Type} [Num α] (message : String) : Gen.outside.SqlError :=
  Gen.outside.SqlError.ToSqlConversionFailure (Gen.outside.IoError.to_string (α := α) ((Gen.outside.IoError.other (α := α)) message))

@[nospecialize] def Gen.crs.load_geodetic {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : Int) (crs_type : String) : (Except Gen.outside.SqlError (Gen.crs.Loaded α)) := do
  let mut t'1 : String := default
  match crs_type with
  | "geographic 2D" | "geographic 3D" =>
    t'1 := "longlat"
  | "geocentric" =>
    t'1 := "cart"
  | _ =>
    throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString code) ++ " (" ++ crs_type ++ ") is not built"))
  let proj := t'1
  let kind := if proj = "cart" then Gen.crs.LoadedKind.Geocentric else Gen.crs.LoadedKind.Geographic
  let t'5 ← (Gen.crs.earth_of (α := α)) connection code
  let earth := t'5
  return ({ definition := "+proj=" ++ proj ++ " " ++ ((Gen.crs.ellipsoid_clause (α := α)) earth) ++ " +no_defs", kind := kind, datum_auth := earth.datum_auth, datum_code := earth.datum_code, a := earth.a, rf := earth.rf, b := earth.b } : (Gen.crs.Loaded α))

@[nospecialize] def Gen.crs.column_i64_opt {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option Int)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) row index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Integer value =>
    return some value
  | Gen.outside.ValueRef.Text bytes =>
    let text := Rs.fromUtf8Lossy bytes
    Except.mapError (fun (error : Unit) => Gen.outside.SqlError.ToSqlConversionFailure "") (Except.map some (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) text))
  | Gen.outside.ValueRef.Real value =>
    if ¬ Num.eq (value - Num.trunc value) (0.0 : α) then
      throw (Gen.outside.SqlError.InvalidColumnType index "real" Gen.outside.Type'.Real)
    return some ((Gen.crs.real_to_i64 (α := α)) value)
  | Gen.outside.ValueRef.Blob _ =>
    return none

@[nospecialize] def Gen.crs.column_i64 {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError Int) := do
  let t'1 ← (Gen.crs.column_i64_opt (α := α)) row index
  Rs.okOr t'1 (Gen.outside.SqlError.InvalidColumnType index "null" Gen.outside.Type'.Null)

@[nospecialize] def Gen.crs.unit_of {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : String) (code : String) : (Except Gen.outside.SqlError (String × (Option α) × String)) :=
  (Gen.outside.Connection.query_row (α := α) connection "SELECT type, conv_factor, name FROM unit_of_measure WHERE auth_name = ?1 AND code = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'2 ← (Gen.crs.column_f64_opt (α := α)) row (1 : Int)
          let t'3 ← (Gen.crs.column_text (α := α)) row (2 : Int)
          return (t'1, t'2, t'3))) : (Except Gen.outside.SqlError (String × (Option α) × String)))

@[nospecialize] def Gen.crs.conversion_row {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : String) : (Except Gen.outside.SqlError (Int × (Array (Gen.crs.RawParam α)))) := do
  let t'6 ← (Gen.outside.Connection.query_row (α := α) connection "SELECT method_code,\n                param1_code, param1_value, param1_uom_auth_name, param1_uom_code,\n                param2_code, param2_value, param2_uom_auth_name, param2_uom_code,\n                param3_code, param3_value, param3_uom_auth_name, param3_uom_code,\n                param4_code, param4_value, param4_uom_auth_name, param4_uom_code,\n                param5_code, param5_value, param5_uom_auth_name, param5_uom_code,\n                param6_code, param6_value, param6_uom_auth_name, param6_uom_code,\n                param7_code, param7_value, param7_uom_auth_name, param7_uom_code\n         FROM conversion WHERE auth_name = 'EPSG' AND code = ?1" #[(Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← (Gen.crs.column_i64 (α := α)) row (0 : Int)
          let method := t'1
          let mut slots : (Array (Int × α × (Option String) × (Option String))) := #[]
          for slot in Rs.rangeI (0 : Int) (7 : Int) do
            let base := (1 : Int) + (slot * (4 : Int))
            let t'2 ← (Gen.crs.column_i64_opt (α := α)) row base
            let some param_code := t'2
              | continue
            let t'3 ← (Gen.crs.column_f64_opt (α := α)) row (base + (1 : Int))
            let some value := t'3
              | continue
            let t'4 ← (Gen.crs.column_text_opt (α := α)) row (base + (2 : Int))
            let t'5 ← (Gen.crs.column_text_opt (α := α)) row (base + (3 : Int))
            slots := slots.push (param_code, value, t'4, t'5)
          return (method, slots))) : (Except Gen.outside.SqlError (Int × (Array (Int × α × (Option String) × (Option String))))))
  let (method, slots) := t'6
  let mut params : (Array (Gen.crs.RawParam α)) := #[]
  for (code'7, value, uom_auth, uom_code) in slots do
    let mut t'8 : (String × (Option α) × String) := default
    match (uom_auth, uom_code) with
    | (some auth, some unit) =>
      let t'9 ← (Gen.crs.unit_of (α := α)) connection auth unit
      t'8 := t'9
    | _ =>
      t'8 := ("", none, "")
    let (unit_type, conv, unit_name) := t'8
    params := params.push ({ code := code'7, value := value, unit_type := unit_type, conv := conv, unit_name := unit_name } : (Gen.crs.RawParam α))
  return (method, params)

@[nospecialize] def Gen.crs.conversion_proj {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (conversion : String) (earth : (Gen.crs.Earth α)) (crs : Int) : (Except Gen.outside.SqlError String) := do
  let t'1 ← (Gen.crs.conversion_row (α := α)) connection conversion
  let (method, params) := t'1
  let some spec := (Gen.crs.method_spec (α := α)) method
    | throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString crs) ++ " method " ++ (toString method) ++ " is not built"))
  let mut parts : (Array String) := #[]
  parts := parts.push ("+proj=" ++ spec.proj)
  for flag in spec.flags do
    parts := parts.push ("+" ++ flag)
  for param in params do
    match (Gen.crs.param_use (α := α)) method param.code with
    | Gen.crs.ParamUse.Skip =>
      pure ()
    | Gen.crs.ParamUse.Reject =>
      throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString crs) ++ " parameter " ++ (toString param.code) ++ " is not built"))
    | Gen.crs.ParamUse.Key key =>
      let t'2 ← Except.mapError (Gen.crs.unsupported (α := α)) ((Gen.crs.param_number (α := α)) param key)
      let number := t'2
      if (method = (9801 : Int)) ∧ (param.code = (8801 : Int)) then
        parts := parts.push ("+lat_0=" ++ ((Gen.crs.format_f64 (α := α)) number))
        parts := parts.push ("+lat_1=" ++ ((Gen.crs.format_f64 (α := α)) number))
      else
        if (method = (9804 : Int)) ∧ (param.code = (8801 : Int)) then
          if ¬ Num.eq number (0.0 : α) then
            throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString crs) ++ " Mercator latitude of origin " ++ (Num.disp number) ++ " is not built"))
        else
          parts := parts.push ("+" ++ key ++ "=" ++ ((Gen.crs.format_f64 (α := α)) number))
  if spec.sphere_radius = true then
    parts := parts.push ("+a=" ++ ((Gen.crs.format_f64 (α := α)) earth.a))
    parts := parts.push ("+b=" ++ ((Gen.crs.format_f64 (α := α)) earth.a))
  else
    parts := parts.push ((Gen.crs.ellipsoid_clause (α := α)) earth)
  parts := parts.push "+units=m"
  parts := parts.push "+no_defs"
  return Rs.join parts " "

@[nospecialize] def Gen.crs.missing {α : Type} [Num α] (code : Int) : Gen.outside.SqlError :=
  Gen.outside.SqlError.ToSqlConversionFailure (Gen.outside.IoError.to_string (α := α) ((Gen.outside.IoError.new (α := α)) Gen.outside.ErrorKind.NotFound ("EPSG:" ++ (toString code) ++ " is not a CRS in proj.db")))

@[nospecialize] def Gen.crs.u32_code {α : Type} [Num α] (code : Int) : (Except Gen.outside.SqlError Int) :=
  Except.mapError (fun (_ : Unit) => (Gen.crs.unsupported (α := α)) ("CRS code " ++ (toString code) ++ " does not fit u32")) (if 0 ≤ code ∧ code ≤ (2 ^ 32 - 1) then Except.ok code else Except.error ())

@[nospecialize] def Gen.crs.with_linear_unit {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : Int) (definition : String) : (Except Gen.outside.SqlError String) := do
  let without_metres := Rs.replace definition (Rs.pStr " +units=m") ""
  if ((Rs.contains without_metres (Rs.pStr "units=")) = true) ∨ ((Rs.contains without_metres (Rs.pStr "to_meter=")) = true) then
    return definition
  let t'1 ← Gen.outside.optional (α := α) (Gen.outside.Connection.query_row (α := α) connection "SELECT u.conv_factor\n             FROM projected_crs p\n             JOIN axis a\n               ON a.coordinate_system_auth_name = p.coordinate_system_auth_name\n              AND a.coordinate_system_code = p.coordinate_system_code\n             JOIN unit_of_measure u\n               ON u.auth_name = a.uom_auth_name AND u.code = a.uom_code\n             WHERE p.auth_name = 'EPSG' AND p.code = ?1\n             ORDER BY a.coordinate_system_order LIMIT 1" #[(Gen.outside.ValueRef.Integer code)] (fun (row : (Gen.outside.Row α)) => (Gen.crs.column_f64_opt (α := α)) row (0 : Int)) : (Except Gen.outside.SqlError (Option α)))
  let factor := t'1.join
  let t'2 := factor
  match t'2 with
  | some factor'3 =>
    if ((Num.abs (factor'3 - (1.0 : α))) > (Num.epsilon : α)) then
      return without_metres ++ " +to_meter=" ++ ((Gen.crs.format_f64 (α := α)) factor'3)
    else
      match t'2 with
      | _ =>
        return definition
  | _ =>
    match t'2 with
    | _ =>
      return definition

@[nospecialize] def Gen.crs.load_projected {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : Int) : (Except Gen.outside.SqlError (Gen.crs.Loaded α)) := do
  let t'7 ← (Gen.outside.optional (α := α) (Gen.outside.Connection.query_row (α := α) connection "SELECT geodetic_crs_code, conversion_code, text_definition\n             FROM projected_crs WHERE auth_name = 'EPSG' AND code = ?1" #[(Gen.outside.ValueRef.Integer code)] (fun (row : (Gen.outside.Row α)) => (do
          let t'4 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'5 ← (Gen.crs.column_text_opt (α := α)) row (1 : Int)
          let t'6 ← (Gen.crs.column_text_opt (α := α)) row (2 : Int)
          return (t'4, t'5, t'6))) : (Except Gen.outside.SqlError (String × (Option String) × (Option String)))))
  let row := t'7
  let some (base_code, conversion, text) := row
    | throw ((Gen.crs.missing (α := α)) code)
  match text.filter (fun (item : String) => !item.isEmpty) with
  | some text'8 =>
    if ¬ ((Rs.contains text'8 (Rs.pStr "proj=")) = true) then
      throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString code) ++ " text definition is not a PROJ string"))
    let base := (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) base_code).toOption
    let mut t'9 : (Gen.crs.Earth α) := default
    match base with
    | some base'10 =>
      let t'12 ← (Gen.crs.u32_code (α := α)) base'10
      let t'13 ← (Gen.crs.earth_of (α := α)) connection t'12
      t'9 := t'13
    | _ =>
      throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString code) ++ " has no base geodetic CRS"))
    let earth := t'9
    let t'15 ← (Gen.crs.with_linear_unit (α := α)) connection code text'8
    return ({ kind := Gen.crs.LoadedKind.Projected, definition := t'15, datum_auth := earth.datum_auth, datum_code := earth.datum_code, a := earth.a, rf := earth.rf, b := earth.b } : (Gen.crs.Loaded α))
  | _ =>
    pure ()
  let some conversion'16 := conversion
    | throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString code) ++ " has no conversion"))
  let t'17 ← Except.mapError (fun (_ : Unit) => (Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString code) ++ " base CRS `" ++ base_code ++ "` is not numeric")) (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) base_code)
  let base := t'17
  let t'18 ← (Gen.crs.u32_code (α := α)) base
  let t'19 ← (Gen.crs.earth_of (α := α)) connection t'18
  let earth := t'19
  let t'20 ← (Gen.crs.conversion_proj (α := α)) connection conversion'16 earth code
  let definition := t'20
  let t'21 ← (Gen.crs.with_linear_unit (α := α)) connection code definition
  let definition'22 := t'21
  return ({ kind := Gen.crs.LoadedKind.Projected, definition := definition'22, datum_auth := earth.datum_auth, datum_code := earth.datum_code, a := earth.a, rf := earth.rf, b := earth.b } : (Gen.crs.Loaded α))

@[nospecialize] def Gen.crs.load_crs {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : Int) : (Except Gen.outside.SqlError (Gen.crs.Loaded α)) := do
  let t'5 ← (Gen.outside.optional (α := α) (Gen.outside.Connection.query_row (α := α) connection "SELECT table_name, type FROM crs_view WHERE auth_name = 'EPSG' AND code = ?1" #[(Gen.outside.ValueRef.Integer code)] (fun (row : (Gen.outside.Row α)) => (do
          let t'3 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'4 ← (Gen.crs.column_text (α := α)) row (1 : Int)
          return (t'3, t'4))) : (Except Gen.outside.SqlError (String × String))))
  let kind_name := t'5
  let some (table, crs_type) := kind_name
    | throw ((Gen.crs.missing (α := α)) code)
  match table with
  | "geodetic_crs" =>
    (Gen.crs.load_geodetic (α := α)) connection code crs_type
  | "projected_crs" =>
    (Gen.crs.load_projected (α := α)) connection code
  | _ =>
    throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString code) ++ " (" ++ crs_type ++ ") is not built"))

@[nospecialize] def Gen.crs.accuracy_rows {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (from_datums : (Array (String × String))) (to_datums : (Array (String × String))) (allowed : (Array String)) (table : String) (alias : String) : (Except Gen.outside.SqlError (Array (Gen.crs.Blocker α))) := do
  if (¬ (((Gen.crs.safe_ident (α := α)) table) = true)) ∨ (¬ (((Gen.crs.safe_ident (α := α)) alias) = true)) then
    throw ((Gen.crs.unsupported (α := α)) "CRS axis order is not built")
  let mut binds : (Array String) := #[]
  let (t'1, t'2) := Gen.crs.datum_predicate (α := α) "s" from_datums binds
  binds := t'2
  let from_sql := t'1
  let (t'3, t'4) := Gen.crs.datum_predicate (α := α) "t" to_datums binds
  binds := t'4
  let to_sql := t'3
  let (t'5, t'6) := Gen.crs.datum_predicate (α := α) "t" from_datums binds
  binds := t'6
  let from_rev := t'5
  let (t'7, t'8) := Gen.crs.datum_predicate (α := α) "s" to_datums binds
  binds := t'8
  let to_rev := t'7
  let sql := "SELECT " ++ alias ++ ".auth_name, " ++ alias ++ ".accuracy\n         FROM " ++ table ++ " " ++ alias ++ "\n         JOIN geodetic_crs s\n           ON s.auth_name = " ++ alias ++ ".source_crs_auth_name AND s.code = " ++ alias ++ ".source_crs_code\n         JOIN geodetic_crs t\n           ON t.auth_name = " ++ alias ++ ".target_crs_auth_name AND t.code = " ++ alias ++ ".target_crs_code\n         WHERE " ++ alias ++ ".deprecated = 0\n           AND (((" ++ from_sql ++ ") AND (" ++ to_sql ++ ")) OR ((" ++ from_rev ++ ") AND (" ++ to_rev ++ ")))"
  let t'9 ← Gen.outside.Connection.prepare (α := α) connection sql
  let mut statement := t'9
  let t'12 ← (Gen.outside.Statement.query_map (α := α) statement (binds.map fun x => (Gen.outside.ValueRef.Text (Rs.bytes x))) (fun (row : (Gen.outside.Row α)) => (do
          let t'10 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'11 ← (Gen.crs.column_f64_opt (α := α)) row (1 : Int)
          return (t'10, t'11.getD (1.7976931348623157e308 : α)))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError (String × α)))))
  let mapped := t'12
  let mut blockers : (Array (Gen.crs.Blocker α)) := #[]
  for row in mapped do
    let t'13 ← row
    let (auth, accuracy) := t'13
    if ((Gen.crs.authority_kept (α := α)) auth allowed).isNone = true then
      continue
    blockers := blockers.push ({ grid := true, accuracy := accuracy } : (Gen.crs.Blocker α))
  return blockers

@[nospecialize] def Gen.crs.allowed_authorities {α : Type} [Num α] (connection : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError (Array String)) := do
  let t'1 ← Gen.outside.optional (α := α) (Gen.outside.Connection.query_row (α := α) connection "SELECT allowed_authorities FROM authority_to_authority_preference\n             WHERE source_auth_name = 'EPSG' AND target_auth_name = 'EPSG'" #[] (fun (row : (Gen.outside.Row α)) => (Gen.crs.column_text (α := α)) row (0 : Int)) : (Except Gen.outside.SqlError String))
  let text := t'1
  return (Option.map (fun (item : String) => ((Rs.split item (Rs.pChar ',')).map (fun (part : String) => Rs.trim part)).filter (fun (part : String) => !part.isEmpty)) text).getD #["any"]

@[nospecialize] def Gen.crs.angular_unit {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : Int) : (Except Gen.outside.SqlError Gen.crs.AngleUnit) := do
  let t'5 ← (Gen.outside.optional (α := α) (Gen.outside.Connection.query_row (α := α) connection "SELECT u.name, u.conv_factor\n             FROM geodetic_crs g\n             JOIN axis a\n               ON a.coordinate_system_auth_name = g.coordinate_system_auth_name\n              AND a.coordinate_system_code = g.coordinate_system_code\n             JOIN unit_of_measure u\n               ON u.auth_name = a.uom_auth_name AND u.code = a.uom_code\n             WHERE g.auth_name = 'EPSG' AND g.code = ?1\n             ORDER BY a.coordinate_system_order\n             LIMIT 1" #[(Gen.outside.ValueRef.Integer code)] (fun (row : (Gen.outside.Row α)) => (do
          let t'3 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'4 ← (Gen.crs.column_f64_opt (α := α)) row (1 : Int)
          return (t'3, t'4))) : (Except Gen.outside.SqlError (String × (Option α)))))
  let found := t'5
  let some (name, conv) := found
    | return Gen.crs.AngleUnit.Degree
  let folded := Rs.lower name
  if ((Rs.contains folded (Rs.pStr "grad")) = true) ∨ (folded = "gon") then
    return Gen.crs.AngleUnit.Grad
  if ((Option.map (fun (factor : α) => decide ((Num.abs (factor - ((Num.pi : α) / (200.0 : α)))) < (1.0e-12 : α))) conv).getD false) = true then
    return Gen.crs.AngleUnit.Grad
  return Gen.crs.AngleUnit.Degree

@[nospecialize] def Gen.crs.axes_of {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : String) (code : String) : (Except Gen.outside.SqlError (Array Gen.crs.AxisKind)) := do
  let t'1 ← Gen.outside.Connection.prepare (α := α) connection "SELECT name, orientation FROM axis\n         WHERE coordinate_system_auth_name = ?1 AND coordinate_system_code = ?2\n         ORDER BY coordinate_system_order"
  let mut statement := t'1
  let t'4 ← (Gen.outside.Statement.query_map (α := α) statement #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (do
          let t'2 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'3 ← (Gen.crs.column_text (α := α)) row (1 : Int)
          return (t'2, t'3))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError (String × String)))))
  let rows := t'4
  let mut axes : (Array Gen.crs.AxisKind) := #[]
  for row in rows do
    let t'5 ← row
    let (name, orientation) := t'5
    let t'6 ← Rs.okOr ((Gen.crs.classify_axis (α := α)) name orientation) ((Gen.crs.unsupported (α := α)) ("axis `" ++ name ++ "` is not built"))
    let kind := t'6
    axes := axes.push kind
  if axes.isEmpty = true then
    throw ((Gen.crs.unsupported (α := α)) "CRS axis order is not built")
  return axes

@[nospecialize] def Gen.crs.axis_swap {α : Type} [Num α] (axes : (Array Gen.crs.AxisKind)) (plane : Gen.crs.Plane) : (Except Gen.outside.SqlError Bool) := do
  let mut t'1 : Bool := default
  match (plane, Rs.getO axes 0, Rs.getO axes (1 : Int)) with
  | (Gen.crs.Plane.Geographic, some Gen.crs.AxisKind.Lat, some Gen.crs.AxisKind.Lon) =>
    t'1 := true
  | (Gen.crs.Plane.Geographic, some Gen.crs.AxisKind.Lon, some Gen.crs.AxisKind.Lat) =>
    t'1 := false
  | (Gen.crs.Plane.Projected, some Gen.crs.AxisKind.North, some Gen.crs.AxisKind.East) =>
    t'1 := true
  | (Gen.crs.Plane.Projected, some Gen.crs.AxisKind.East, some Gen.crs.AxisKind.North) =>
    t'1 := false
  | (Gen.crs.Plane.Geocentric, some Gen.crs.AxisKind.X, some Gen.crs.AxisKind.Y) =>
    t'1 := false
  | (Gen.crs.Plane.Geocentric, some Gen.crs.AxisKind.Y, some Gen.crs.AxisKind.X) =>
    t'1 := true
  | _ =>
    throw ((Gen.crs.unsupported (α := α)) "CRS axis order is not built")
  let swap := t'1
  match Rs.getO axes (2 : Int) with
  | some third =>
    let legal := match plane with | Gen.crs.Plane.Geocentric => (match third with | Gen.crs.AxisKind.Z => true | _ => false) | Gen.crs.Plane.Geographic | Gen.crs.Plane.Projected => (match third with | Gen.crs.AxisKind.Up | Gen.crs.AxisKind.Z => true | _ => false)
    if ¬ (legal = true) then
      throw ((Gen.crs.unsupported (α := α)) "CRS axis order is not built")
  | _ =>
    pure ()
  if (Int.ofNat axes.size) > (3 : Int) then
    throw ((Gen.crs.unsupported (α := α)) "CRS axis order is not built")
  return swap

@[nospecialize] def Gen.crs.grid_blockers {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (from_datums : (Array (String × String))) (to_datums : (Array (String × String))) (allowed : (Array String)) : (Except Gen.outside.SqlError (Array (Gen.crs.Blocker α))) :=
  (Gen.crs.accuracy_rows (α := α)) connection from_datums to_datums allowed "grid_transformation" "g"

@[nospecialize] def Gen.crs.other_blockers {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (from_datums : (Array (String × String))) (to_datums : (Array (String × String))) (allowed : (Array String)) : (Except Gen.outside.SqlError (Array (Gen.crs.Blocker α))) := do
  let mut binds : (Array String) := #[]
  let (t'1, t'2) := Gen.crs.datum_predicate (α := α) "s" from_datums binds
  binds := t'2
  let from_sql := t'1
  let (t'3, t'4) := Gen.crs.datum_predicate (α := α) "t" to_datums binds
  binds := t'4
  let to_sql := t'3
  let (t'5, t'6) := Gen.crs.datum_predicate (α := α) "t" from_datums binds
  binds := t'6
  let from_rev := t'5
  let (t'7, t'8) := Gen.crs.datum_predicate (α := α) "s" to_datums binds
  binds := t'8
  let to_rev := t'7
  let sql := "SELECT o.auth_name, o.accuracy, o.grid_name, o.method_name\n         FROM other_transformation o\n         JOIN geodetic_crs s\n           ON s.auth_name = o.source_crs_auth_name AND s.code = o.source_crs_code\n         JOIN geodetic_crs t\n           ON t.auth_name = o.target_crs_auth_name AND t.code = o.target_crs_code\n         WHERE o.deprecated = 0\n           AND (((" ++ from_sql ++ ") AND (" ++ to_sql ++ ")) OR ((" ++ from_rev ++ ") AND (" ++ to_rev ++ ")))"
  let t'9 ← Gen.outside.Connection.prepare (α := α) connection sql
  let mut statement := t'9
  let t'14 ← (Gen.outside.Statement.query_map (α := α) statement (binds.map fun x => (Gen.outside.ValueRef.Text (Rs.bytes x))) (fun (row : (Gen.outside.Row α)) => (do
          let t'10 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let auth := t'10
          let t'11 ← (Gen.crs.column_f64_opt (α := α)) row (1 : Int)
          let accuracy := t'11.getD (1.7976931348623157e308 : α)
          let t'12 ← (Gen.crs.column_text_opt (α := α)) row (2 : Int)
          let grid_name := t'12
          let t'13 ← (Gen.crs.column_text_opt (α := α)) row (3 : Int)
          let method : String := t'13.getD default
          return (auth, accuracy, grid_name, method))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError (String × α × (Option String) × String)))))
  let mapped := t'14
  let mut blockers : (Array (Gen.crs.Blocker α)) := #[]
  for row in mapped do
    let t'15 ← row
    let (auth, accuracy, grid_name, method) := t'15
    if ((Gen.crs.authority_kept (α := α)) auth allowed).isNone = true then
      continue
    blockers := blockers.push ({ grid := ((Option.map (fun (text : String) => !text.isEmpty) grid_name).getD false) || ((Gen.crs.grid_method (α := α)) method), accuracy := accuracy } : (Gen.crs.Blocker α))
  return blockers

@[nospecialize] def Gen.crs.blockers_of {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (from_datums : (Array (String × String))) (to_datums : (Array (String × String))) (allowed : (Array String)) : (Except Gen.outside.SqlError (Array (Gen.crs.Blocker α))) := do
  let t'1 ← (Gen.crs.grid_blockers (α := α)) connection from_datums to_datums allowed
  let mut blockers := t'1
  let t'2 ← (Gen.crs.other_blockers (α := α)) connection from_datums to_datums allowed
  blockers := blockers ++ t'2
  return blockers

@[nospecialize] def Gen.crs.require_up {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : String) (code : String) : (Except Gen.outside.SqlError Unit) := do
  let t'1 ← (Gen.outside.Connection.query_row (α := α) connection "SELECT a.orientation FROM vertical_crs v\n         JOIN axis a\n           ON a.coordinate_system_auth_name = v.coordinate_system_auth_name\n          AND a.coordinate_system_code = v.coordinate_system_code\n         WHERE v.auth_name = ?1 AND v.code = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (Gen.crs.column_text (α := α)) row (0 : Int)) : (Except Gen.outside.SqlError String))
  let orientation := t'1
  if (Rs.eqIgnoreCase orientation "up") = true then
    return ()
  else
    throw ((Gen.crs.unsupported (α := α)) ("vertical axis `" ++ orientation ++ "` is not built"))

@[nospecialize] def Gen.crs.prime_degrees {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (earth : (Gen.crs.Earth α)) : (Except Gen.outside.SqlError α) := do
  let t'4 ← (Gen.outside.Connection.query_row (α := α) connection "SELECT pm.longitude, u.conv_factor, u.name\n         FROM geodetic_datum d\n         JOIN prime_meridian pm\n           ON pm.auth_name = d.prime_meridian_auth_name AND pm.code = d.prime_meridian_code\n         JOIN unit_of_measure u\n           ON u.auth_name = pm.uom_auth_name AND u.code = pm.uom_code\n         WHERE d.auth_name = ?1 AND d.code = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes earth.datum_auth)), (Gen.outside.ValueRef.Text (Rs.bytes earth.datum_code))] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← (Gen.crs.column_f64 (α := α)) row (0 : Int)
          let t'2 ← (Gen.crs.column_f64_opt (α := α)) row (1 : Int)
          let t'3 ← (Gen.crs.column_text (α := α)) row (2 : Int)
          return (t'1, t'2, t'3))) : (Except Gen.outside.SqlError (α × (Option α) × String)))
  let (longitude, conv, name) := t'4
  Except.mapError (Gen.crs.unsupported (α := α)) ((Gen.crs.to_degrees (α := α)) longitude conv name)

@[nospecialize] def Gen.crs.geodetic_bound {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : Int) (crs_type : String) : (Except Gen.outside.SqlError (Gen.crs.Bound α)) := do
  let t'3 ← (Gen.outside.Connection.query_row (α := α) connection "SELECT coordinate_system_auth_name, coordinate_system_code\n         FROM geodetic_crs WHERE auth_name = 'EPSG' AND code = ?1" #[(Gen.outside.ValueRef.Integer code)] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'2 ← (Gen.crs.column_text (α := α)) row (1 : Int)
          return (t'1, t'2))) : (Except Gen.outside.SqlError (String × String)))
  let (cs_auth, cs_code) := t'3
  let t'4 ← (Gen.crs.earth_of (α := α)) connection code
  let earth := t'4
  let t'5 ← (Gen.crs.prime_degrees (α := α)) connection earth
  let pm_deg := t'5
  let t'6 ← (Gen.crs.angular_unit (α := α)) connection code
  let angle := t'6
  let t'7 ← (Gen.crs.axes_of (α := α)) connection cs_auth cs_code
  let axes := t'7
  let mut t'8 : (Gen.crs.Horizontal × Gen.crs.Plane) := default
  match crs_type with
  | "geographic 2D" | "geographic 3D" =>
    t'8 := (Gen.crs.Horizontal.Geographic, Gen.crs.Plane.Geographic)
  | "geocentric" =>
    t'8 := (Gen.crs.Horizontal.Geocentric, Gen.crs.Plane.Geocentric)
  | _ =>
    throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString code) ++ " (" ++ crs_type ++ ") is not built"))
  let (horizontal, plane) := t'8
  let t'12 ← (Gen.crs.axis_swap (α := α)) axes plane
  let swap := t'12
  let height := if crs_type = "geographic 3D" then Gen.crs.Height.Ellipsoidal else Gen.crs.Height.None
  return ({ horizontal := horizontal, swap := swap, earth := earth, height := height, pm_deg := pm_deg, angle := angle } : (Gen.crs.Bound α))

@[nospecialize] def Gen.crs.projected_bound {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : Int) : (Except Gen.outside.SqlError (Gen.crs.Bound α)) := do
  let t'1 ← (Gen.crs.load_projected (α := α)) connection code
  let loaded := t'1
  let t'4 ← (Gen.outside.Connection.query_row (α := α) connection "SELECT coordinate_system_auth_name, coordinate_system_code\n         FROM projected_crs WHERE auth_name = 'EPSG' AND code = ?1" #[(Gen.outside.ValueRef.Integer code)] (fun (row : (Gen.outside.Row α)) => (do
          let t'2 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'3 ← (Gen.crs.column_text (α := α)) row (1 : Int)
          return (t'2, t'3))) : (Except Gen.outside.SqlError (String × String)))
  let (cs_auth, cs_code) := t'4
  let t'5 ← (Gen.crs.axes_of (α := α)) connection cs_auth cs_code
  let axes := t'5
  let t'6 ← (Gen.crs.axis_swap (α := α)) axes Gen.crs.Plane.Projected
  let swap := t'6
  let earth := ({ a := loaded.a, rf := loaded.rf, b := loaded.b, datum_auth := loaded.datum_auth, datum_code := loaded.datum_code } : (Gen.crs.Earth α))
  let t'7 ← (Gen.crs.prime_degrees (α := α)) connection earth
  let pm_deg := t'7
  let mut definition := loaded.definition
  if (Num.abs pm_deg) > (1.0e-12 : α) then
    definition := definition ++ " +pm="
    definition := definition ++ ((Gen.crs.format_f64 (α := α)) pm_deg)
  return ({ horizontal := Gen.crs.Horizontal.Projected definition, swap := swap, earth := earth, height := Gen.crs.Height.None, pm_deg := pm_deg, angle := Gen.crs.AngleUnit.Degree } : (Gen.crs.Bound α))

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.crs.bound_of.Cycle (α : Type) [Num α] where
  crs_bound_of : ∀ (connection : (Gen.outside.Connection α)) (code : Int), (Except Gen.outside.SqlError (Gen.crs.Bound α))
  crs_compound_bound : ∀ (connection : (Gen.outside.Connection α)) (code : Int), (Except Gen.outside.SqlError (Gen.crs.Bound α))

@[nospecialize] def Gen.crs.bound_of.once {α : Type} [Num α] (rec' : Unit → Gen.crs.bound_of.Cycle α) (connection : (Gen.outside.Connection α)) (code : Int) : (Except Gen.outside.SqlError (Gen.crs.Bound α)) := do
  let t'5 ← (Gen.outside.optional (α := α) (Gen.outside.Connection.query_row (α := α) connection "SELECT table_name, type FROM crs_view WHERE auth_name = 'EPSG' AND code = ?1" #[(Gen.outside.ValueRef.Integer code)] (fun (row : (Gen.outside.Row α)) => (do
          let t'3 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'4 ← (Gen.crs.column_text (α := α)) row (1 : Int)
          return (t'3, t'4))) : (Except Gen.outside.SqlError (String × String))))
  let found := t'5
  let some (table, crs_type) := found
    | throw ((Gen.crs.missing (α := α)) code)
  match table with
  | "geodetic_crs" =>
    (Gen.crs.geodetic_bound (α := α)) connection code crs_type
  | "projected_crs" =>
    (Gen.crs.projected_bound (α := α)) connection code
  | "compound_crs" =>
    ((rec' ()).crs_compound_bound) connection code
  | _ =>
    throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString code) ++ " (" ++ crs_type ++ ") is not built"))

@[nospecialize] def Gen.crs.compound_bound.once {α : Type} [Num α] (rec' : Unit → Gen.crs.bound_of.Cycle α) (connection : (Gen.outside.Connection α)) (code : Int) : (Except Gen.outside.SqlError (Gen.crs.Bound α)) := do
  let t'5 ← (Gen.outside.Connection.query_row (α := α) connection "SELECT horiz_crs_auth_name, horiz_crs_code, vertical_crs_auth_name, vertical_crs_code\n         FROM compound_crs WHERE auth_name = 'EPSG' AND code = ?1" #[(Gen.outside.ValueRef.Integer code)] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'2 ← (Gen.crs.column_text (α := α)) row (1 : Int)
          let t'3 ← (Gen.crs.column_text (α := α)) row (2 : Int)
          let t'4 ← (Gen.crs.column_text (α := α)) row (3 : Int)
          return (t'1, t'2, t'3, t'4))) : (Except Gen.outside.SqlError (String × String × String × String)))
  let (horiz_auth, horiz_code, vert_auth, vert_code) := t'5
  if (horiz_auth ≠ "EPSG") ∨ (vert_auth ≠ "EPSG") then
    throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString code) ++ " compound authorities are not built"))
  let t'6 ← Except.mapError (fun (_ : Unit) => (Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString code) ++ " horizontal code is not numeric")) (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) horiz_code)
  let horiz := t'6
  let t'7 ← (Gen.crs.u32_code (α := α)) horiz
  let t'8 ← ((rec' ()).crs_bound_of) connection t'7
  let mut bound := t'8
  if ¬ ((match bound.height with | Gen.crs.Height.None => true | _ => false) = true) then
    throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString code) ++ " horizontal CRS is not a 2D CRS"))
  let t'9 ← (Gen.crs.require_up (α := α)) connection vert_auth vert_code
  bound := ({ bound with height := Gen.crs.Height.Vertical vert_auth vert_code } : (Gen.crs.Bound α))
  return bound

@[nospecialize] def Gen.crs.bound_of.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.crs.bound_of.Cycle α :=
  match n with
  | 0 => fun _ => {
      crs_bound_of := fun connection code => default
      crs_compound_bound := fun connection code => default
    }
  | n + 1 => fun _ => {
      crs_bound_of := fun connection code => Gen.crs.bound_of.once (α := α) (Gen.crs.bound_of.deep (α := α) n) connection code
      crs_compound_bound := fun connection code => Gen.crs.compound_bound.once (α := α) (Gen.crs.bound_of.deep (α := α) n) connection code
    }

@[nospecialize] def Gen.crs.bound_of {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : Int) : (Except Gen.outside.SqlError (Gen.crs.Bound α)) :=
  Gen.crs.bound_of.once (α := α) (Gen.crs.bound_of.deep (α := α) Rs.loopFuel) connection code

@[nospecialize] def Gen.crs.compound_bound {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : Int) : (Except Gen.outside.SqlError (Gen.crs.Bound α)) :=
  Gen.crs.compound_bound.once (α := α) (Gen.crs.bound_of.deep (α := α) Rs.loopFuel) connection code

@[nospecialize] def Gen.crs.conv_of {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : (Option String)) (code : (Option String)) : (Except Gen.outside.SqlError (Option α)) := do
  match (auth, code) with
  | (some auth'1, some code'2) =>
    let t'3 ← (Gen.crs.unit_of (α := α)) connection auth'1 code'2
    let (_, conv, _) := t'3
    return conv
  | _ =>
    return none

@[nospecialize] def Gen.crs.datum_family {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : String) (code : String) : (Except Gen.outside.SqlError (Array (String × String))) := do
  let mut family := #[(auth, code)]
  let t'1 ← Gen.outside.Connection.prepare (α := α) connection "SELECT member_auth_name, member_code FROM geodetic_datum_ensemble_member\n         WHERE ensemble_auth_name = ?1 AND ensemble_code = ?2\n         UNION\n         SELECT ensemble_auth_name, ensemble_code FROM geodetic_datum_ensemble_member\n         WHERE member_auth_name = ?1 AND member_code = ?2"
  let mut statement := t'1
  let t'4 ← (Gen.outside.Statement.query_map (α := α) statement #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (do
          let t'2 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'3 ← (Gen.crs.column_text (α := α)) row (1 : Int)
          return (t'2, t'3))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError (String × String)))))
  let rows := t'4
  for row in rows do
    let t'5 ← row
    family := family.push t'5
  return family

@[nospecialize] def Gen.crs.scale_unit {α : Type} [Num α] (value : α) (factor : (Option α)) (target : α) : (Except Gen.outside.SqlError α) := do
  if Num.eq value (0.0 : α) then
    return (0.0 : α)
  let t'1 ← Rs.okOr factor ((Gen.crs.unsupported (α := α)) "helmert unit is missing")
  let factor'2 := t'1
  if ((Num.eq target (0.0 : α)) ∨ (¬ ((Num.isFinite factor'2) = true))) ∨ (¬ ((Num.isFinite target) = true)) then
    throw ((Gen.crs.unsupported (α := α)) "helmert unit is missing")
  let scaled := (value * factor'2) / target
  if (Num.isFinite scaled) = true then
    return scaled
  else
    throw ((Gen.crs.unsupported (α := α)) "helmert unit is missing")

@[nospecialize] def Gen.crs.helmert_candidate {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (raw : (Gen.crs.HelmertRaw α)) (from_datums : (Array (String × String))) (factors : (Gen.crs.UnitFactors α)) (allowed : (Array String)) : (Except Gen.outside.SqlError (Option (Gen.crs.HelmertCandidate α))) := do
  let some rank := (Gen.crs.authority_kept (α := α)) raw.auth allowed
    | return none
  let some convention := (Gen.crs.bridge_convention (α := α)) raw.method
    | return none
  if ((¬ Num.eq raw.px (0.0 : α)) ∨ (¬ Num.eq raw.py (0.0 : α))) ∨ (¬ Num.eq raw.pz (0.0 : α)) then
    return none
  let t'1 ← (Gen.crs.conv_of (α := α)) connection raw.translation.1 raw.translation.2
  let translation := t'1
  let t'2 ← (Gen.crs.conv_of (α := α)) connection raw.rotation.1 raw.rotation.2
  let rotation := t'2
  let t'3 ← (Gen.crs.conv_of (α := α)) connection raw.scale_unit.1 raw.scale_unit.2
  let scale := t'3
  let t'4 ← (Gen.crs.conv_of (α := α)) connection raw.rate_translation.1 raw.rate_translation.2
  let rate_translation := t'4
  let t'5 ← (Gen.crs.conv_of (α := α)) connection raw.rate_rotation.1 raw.rate_rotation.2
  let rate_rotation := t'5
  let t'6 ← (Gen.crs.conv_of (α := α)) connection raw.rate_scale.1 raw.rate_scale.2
  let rate_scale := t'6
  let t'7 ← (Gen.crs.conv_of (α := α)) connection raw.epoch_unit.1 raw.epoch_unit.2
  let epoch_unit := t'7
  let t'8 ← (Gen.crs.scale_unit (α := α)) raw.dx rate_translation factors.metre_per_year
  let dx := t'8
  let t'9 ← (Gen.crs.scale_unit (α := α)) raw.dy rate_translation factors.metre_per_year
  let dy := t'9
  let t'10 ← (Gen.crs.scale_unit (α := α)) raw.dz rate_translation factors.metre_per_year
  let dz := t'10
  let t'11 ← (Gen.crs.scale_unit (α := α)) raw.drx rate_rotation factors.arcsec_per_year
  let drx := t'11
  let t'12 ← (Gen.crs.scale_unit (α := α)) raw.dry rate_rotation factors.arcsec_per_year
  let dry := t'12
  let t'13 ← (Gen.crs.scale_unit (α := α)) raw.drz rate_rotation factors.arcsec_per_year
  let drz := t'13
  let t'14 ← (Gen.crs.scale_unit (α := α)) raw.ds rate_scale factors.ppm_per_year
  let ds := t'14
  let rated := ((((((decide (¬ Num.eq dx (0.0 : α))) || (decide (¬ Num.eq dy (0.0 : α)))) || (decide (¬ Num.eq dz (0.0 : α)))) || (decide (¬ Num.eq drx (0.0 : α)))) || (decide (¬ Num.eq dry (0.0 : α)))) || (decide (¬ Num.eq drz (0.0 : α)))) || (decide (¬ Num.eq ds (0.0 : α)))
  let mut t'15 : α := default
  if rated = true then
    let t'16 ← (Gen.crs.scale_unit (α := α)) raw.epoch epoch_unit factors.year
    t'15 := t'16
  else
    t'15 := (0.0 : α)
  let epoch := t'15
  let t'17 ← (Gen.crs.scale_unit (α := α)) raw.tx translation factors.metre
  let t'18 ← (Gen.crs.scale_unit (α := α)) raw.ty translation factors.metre
  let t'19 ← (Gen.crs.scale_unit (α := α)) raw.tz translation factors.metre
  let t'20 ← (Gen.crs.scale_unit (α := α)) raw.rx rotation factors.arcsec
  let t'21 ← (Gen.crs.scale_unit (α := α)) raw.ry rotation factors.arcsec
  let t'22 ← (Gen.crs.scale_unit (α := α)) raw.rz rotation factors.arcsec
  let t'23 ← (Gen.crs.scale_unit (α := α)) raw.scale scale factors.ppm
  let shift := ({ forward := from_datums.any (fun (datum : (String × String)) => decide (datum = raw.source)), x := t'17, y := t'18, z := t'19, rx := t'20, ry := t'21, rz := t'22, scale := t'23, dx := dx, dy := dy, dz := dz, drx := drx, dry := dry, drz := drz, ds := ds, epoch := epoch, rated := rated, convention := convention } : (Gen.crs.TimeShift α))
  return some ({ accuracy := raw.accuracy.getD (1.7976931348623157e308 : α), rank := rank, step := Gen.crs.TimeShift.step (α := α) shift } : (Gen.crs.HelmertCandidate α))

@[nospecialize] def Gen.crs.pair_text {α : Type} [Num α] (row : (Gen.outside.Row α)) (auth : Int) (code : Int) : (Except Gen.outside.SqlError ((Option String) × (Option String))) := do
  let t'1 ← (Gen.crs.column_text_opt (α := α)) row auth
  let t'2 ← (Gen.crs.column_text_opt (α := α)) row code
  return (t'1, t'2)

@[nospecialize] def Gen.crs.read_helmert_raw {α : Type} [Num α] (row : (Gen.outside.Row α)) : (Except Gen.outside.SqlError (Gen.crs.HelmertRaw α)) := do
  let t'1 ← (Gen.crs.column_text (α := α)) row (0 : Int)
  let t'2 ← (Gen.crs.column_i64 (α := α)) row (1 : Int)
  let t'3 ← (Gen.crs.column_f64_opt (α := α)) row (2 : Int)
  let t'4 ← (Gen.crs.column_f64_opt (α := α)) row (3 : Int)
  let t'5 ← (Gen.crs.column_f64_opt (α := α)) row (4 : Int)
  let t'6 ← (Gen.crs.column_f64_opt (α := α)) row (5 : Int)
  let t'7 ← (Gen.crs.pair_text (α := α)) row (6 : Int) (7 : Int)
  let t'8 ← (Gen.crs.column_f64_opt (α := α)) row (8 : Int)
  let t'9 ← (Gen.crs.column_f64_opt (α := α)) row (9 : Int)
  let t'10 ← (Gen.crs.column_f64_opt (α := α)) row (10 : Int)
  let t'11 ← (Gen.crs.pair_text (α := α)) row (11 : Int) (12 : Int)
  let t'12 ← (Gen.crs.column_f64_opt (α := α)) row (13 : Int)
  let t'13 ← (Gen.crs.pair_text (α := α)) row (14 : Int) (15 : Int)
  let t'14 ← (Gen.crs.column_f64_opt (α := α)) row (16 : Int)
  let t'15 ← (Gen.crs.column_f64_opt (α := α)) row (17 : Int)
  let t'16 ← (Gen.crs.column_f64_opt (α := α)) row (18 : Int)
  let t'17 ← (Gen.crs.pair_text (α := α)) row (19 : Int) (20 : Int)
  let t'18 ← (Gen.crs.column_f64_opt (α := α)) row (21 : Int)
  let t'19 ← (Gen.crs.column_f64_opt (α := α)) row (22 : Int)
  let t'20 ← (Gen.crs.column_f64_opt (α := α)) row (23 : Int)
  let t'21 ← (Gen.crs.pair_text (α := α)) row (24 : Int) (25 : Int)
  let t'22 ← (Gen.crs.column_f64_opt (α := α)) row (26 : Int)
  let t'23 ← (Gen.crs.pair_text (α := α)) row (27 : Int) (28 : Int)
  let t'24 ← (Gen.crs.column_f64_opt (α := α)) row (29 : Int)
  let t'25 ← (Gen.crs.pair_text (α := α)) row (30 : Int) (31 : Int)
  let t'26 ← (Gen.crs.column_f64_opt (α := α)) row (32 : Int)
  let t'27 ← (Gen.crs.column_f64_opt (α := α)) row (33 : Int)
  let t'28 ← (Gen.crs.column_f64_opt (α := α)) row (34 : Int)
  let t'29 ← (Gen.crs.column_text (α := α)) row (35 : Int)
  let t'30 ← (Gen.crs.column_text (α := α)) row (36 : Int)
  return ({ auth := t'1, method := t'2, accuracy := t'3, tx := t'4.getD (0.0 : α), ty := t'5.getD (0.0 : α), tz := t'6.getD (0.0 : α), translation := t'7, rx := t'8.getD (0.0 : α), ry := t'9.getD (0.0 : α), rz := t'10.getD (0.0 : α), rotation := t'11, scale := t'12.getD (0.0 : α), scale_unit := t'13, dx := t'14.getD (0.0 : α), dy := t'15.getD (0.0 : α), dz := t'16.getD (0.0 : α), rate_translation := t'17, drx := t'18.getD (0.0 : α), dry := t'19.getD (0.0 : α), drz := t'20.getD (0.0 : α), rate_rotation := t'21, ds := t'22.getD (0.0 : α), rate_scale := t'23, epoch := t'24.getD (0.0 : α), epoch_unit := t'25, px := t'26.getD (0.0 : α), py := t'27.getD (0.0 : α), pz := t'28.getD (0.0 : α), source := (t'29, t'30) } : (Gen.crs.HelmertRaw α))

@[nospecialize] def Gen.crs.factor_of {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : String) : (Except Gen.outside.SqlError α) := do
  let t'1 ← (Gen.crs.unit_of (α := α)) connection "EPSG" code
  let (_, conv, _) := t'1
  Rs.okOr conv ((Gen.crs.unsupported (α := α)) ("EPSG unit " ++ code ++ " has no conversion factor"))

@[nospecialize] def Gen.crs.unit_factors {α : Type} [Num α] (connection : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError (Gen.crs.UnitFactors α)) := do
  let t'1 ← (Gen.crs.factor_of (α := α)) connection "9001"
  let t'2 ← (Gen.crs.factor_of (α := α)) connection "9104"
  let t'3 ← (Gen.crs.factor_of (α := α)) connection "9202"
  let t'4 ← (Gen.crs.factor_of (α := α)) connection "1042"
  let t'5 ← (Gen.crs.factor_of (α := α)) connection "1043"
  let t'6 ← (Gen.crs.factor_of (α := α)) connection "1041"
  let t'7 ← (Gen.crs.factor_of (α := α)) connection "1029"
  return ({ metre := t'1, arcsec := t'2, ppm := t'3, metre_per_year := t'4, arcsec_per_year := t'5, ppm_per_year := t'6, year := t'7 } : (Gen.crs.UnitFactors α))

@[nospecialize] def Gen.crs.helmert_candidates {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (from_datums : (Array (String × String))) (to_datums : (Array (String × String))) (allowed : (Array String)) : (Except Gen.outside.SqlError (Array (Gen.crs.HelmertCandidate α))) := do
  let mut t'1 : (Array (Gen.crs.HelmertRaw α)) := default
  if True then
    let mut binds : (Array String) := #[]
    let (t'2, t'3) := Gen.crs.datum_predicate (α := α) "s" from_datums binds
    binds := t'3
    let from_sql := t'2
    let (t'4, t'5) := Gen.crs.datum_predicate (α := α) "t" to_datums binds
    binds := t'5
    let to_sql := t'4
    let (t'6, t'7) := Gen.crs.datum_predicate (α := α) "t" from_datums binds
    binds := t'7
    let from_rev := t'6
    let (t'8, t'9) := Gen.crs.datum_predicate (α := α) "s" to_datums binds
    binds := t'9
    let to_rev := t'8
    let sql := "SELECT h.auth_name, h.method_code, h.accuracy,\n                    h.tx, h.ty, h.tz, h.translation_uom_auth_name, h.translation_uom_code,\n                    h.rx, h.ry, h.rz, h.rotation_uom_auth_name, h.rotation_uom_code,\n                    h.scale_difference, h.scale_difference_uom_auth_name, h.scale_difference_uom_code,\n                    h.rate_tx, h.rate_ty, h.rate_tz, h.rate_translation_uom_auth_name, h.rate_translation_uom_code,\n                    h.rate_rx, h.rate_ry, h.rate_rz, h.rate_rotation_uom_auth_name, h.rate_rotation_uom_code,\n                    h.rate_scale_difference, h.rate_scale_difference_uom_auth_name, h.rate_scale_difference_uom_code,\n                    h.epoch, h.epoch_uom_auth_name, h.epoch_uom_code,\n                    h.px, h.py, h.pz,\n                    s.datum_auth_name, s.datum_code\n             FROM helmert_transformation h\n             JOIN geodetic_crs s\n               ON s.auth_name = h.source_crs_auth_name AND s.code = h.source_crs_code\n             JOIN geodetic_crs t\n               ON t.auth_name = h.target_crs_auth_name AND t.code = h.target_crs_code\n             WHERE h.deprecated = 0\n               AND (((" ++ from_sql ++ ") AND (" ++ to_sql ++ ")) OR ((" ++ from_rev ++ ") AND (" ++ to_rev ++ ")))"
    let t'10 ← Gen.outside.Connection.prepare (α := α) connection sql
    let mut statement := t'10
    let t'11 ← (Gen.outside.Statement.query_map (α := α) statement (binds.map fun x => (Gen.outside.ValueRef.Text (Rs.bytes x))) (Gen.crs.read_helmert_raw (α := α)) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError (Gen.crs.HelmertRaw α)))))
    let mapped := t'11
    let t'12 ← Rs.sequence mapped
    t'1 := t'12
  let raws := t'1
  let t'13 ← (Gen.crs.unit_factors (α := α)) connection
  let factors := t'13
  let mut candidates : (Array (Gen.crs.HelmertCandidate α)) := #[]
  for raw in raws do
    let t'14 ← (Gen.crs.helmert_candidate (α := α)) connection raw from_datums factors allowed
    match t'14 with
    | some candidate =>
      candidates := candidates.push candidate
    | _ =>
      pure ()
  return candidates

end ProjModel

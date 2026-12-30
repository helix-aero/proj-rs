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
  (Gen.outside.Connection.query_row (α := α) connection "SELECT e.semi_major_axis, e.inv_flattening, e.semi_minor_axis, u.conv_factor\n         FROM geodetic_crs g\n         JOIN geodetic_datum d\n           ON d.auth_name = g.datum_auth_name AND d.code = g.datum_code\n         JOIN ellipsoid e\n           ON e.auth_name = d.ellipsoid_auth_name AND e.code = d.ellipsoid_code\n         JOIN unit_of_measure u\n           ON u.auth_name = e.uom_auth_name AND u.code = e.uom_code\n         WHERE g.auth_name = 'EPSG' AND g.code = ?1" #[(Gen.outside.ValueRef.Integer code)] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← (Gen.crs.column_f64_opt (α := α)) row (3 : Int)
          let factor := t'1.getD (1.0 : α)
          let t'2 ← (Gen.crs.column_f64 (α := α)) row (0 : Int)
          let a := t'2 * factor
          let t'3 ← (Gen.crs.column_f64_opt (α := α)) row (1 : Int)
          let rf := t'3
          let t'4 ← (Gen.crs.column_f64_opt (α := α)) row (2 : Int)
          let b := Option.map (fun (axis : α) => axis * factor) t'4
          return ({ a := a, rf := rf, b := b } : (Gen.crs.Earth α)))) : (Except Gen.outside.SqlError (Gen.crs.Earth α)))

@[nospecialize] def Gen.crs.unsupported {α : Type} [Num α] (message : String) : Gen.outside.SqlError :=
  Gen.outside.SqlError.ToSqlConversionFailure (Gen.outside.IoError.to_string (α := α) ((Gen.outside.IoError.other (α := α)) message))

@[nospecialize] def Gen.crs.load_geodetic {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : Int) (crs_type : String) : (Except Gen.outside.SqlError Gen.crs.Loaded) := do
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
  return ({ definition := "+proj=" ++ proj ++ " " ++ ((Gen.crs.ellipsoid_clause (α := α)) earth) ++ " +no_defs", kind := kind } : Gen.crs.Loaded)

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

@[nospecialize] def Gen.crs.conversion_cells {α : Type} [Num α] (row : (Gen.outside.Row α)) : (Except Gen.outside.SqlError (Int × (Array (Int × α × (Option String) × (Option String))))) := do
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
  return (method, slots)

@[nospecialize] def Gen.crs.unit_of {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : String) (code : String) : (Except Gen.outside.SqlError (String × (Option α) × String)) :=
  (Gen.outside.Connection.query_row (α := α) connection "SELECT type, conv_factor, name FROM unit_of_measure WHERE auth_name = ?1 AND code = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'2 ← (Gen.crs.column_f64_opt (α := α)) row (1 : Int)
          let t'3 ← (Gen.crs.column_text (α := α)) row (2 : Int)
          return (t'1, t'2, t'3))) : (Except Gen.outside.SqlError (String × (Option α) × String)))

@[nospecialize] def Gen.crs.conversion_row {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : String) : (Except Gen.outside.SqlError (Int × (Array (Gen.crs.RawParam α)))) := do
  let t'1 ← (Gen.outside.Connection.query_row (α := α) connection "SELECT method_code,\n                param1_code, param1_value, param1_uom_auth_name, param1_uom_code,\n                param2_code, param2_value, param2_uom_auth_name, param2_uom_code,\n                param3_code, param3_value, param3_uom_auth_name, param3_uom_code,\n                param4_code, param4_value, param4_uom_auth_name, param4_uom_code,\n                param5_code, param5_value, param5_uom_auth_name, param5_uom_code,\n                param6_code, param6_value, param6_uom_auth_name, param6_uom_code,\n                param7_code, param7_value, param7_uom_auth_name, param7_uom_code\n         FROM conversion WHERE auth_name = 'EPSG' AND code = ?1" #[(Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (Gen.crs.conversion_cells (α := α)) row) : (Except Gen.outside.SqlError (Int × (Array (Int × α × (Option String) × (Option String))))))
  let (method, slots) := t'1
  let mut params : (Array (Gen.crs.RawParam α)) := #[]
  for (code'2, value, uom_auth, uom_code) in slots do
    let mut t'3 : (String × (Option α) × String) := default
    match (uom_auth, uom_code) with
    | (some auth, some unit) =>
      let t'4 ← (Gen.crs.unit_of (α := α)) connection auth unit
      t'3 := t'4
    | _ =>
      t'3 := ("", none, "")
    let (unit_type, conv, unit_name) := t'3
    params := params.push ({ code := code'2, value := value, unit_type := unit_type, conv := conv, unit_name := unit_name } : (Gen.crs.RawParam α))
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

@[nospecialize] def Gen.crs.load_projected {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : Int) : (Except Gen.outside.SqlError Gen.crs.Loaded) := do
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
    let some base'9 := base
      | throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString code) ++ " has no base geodetic CRS"))
    let t'10 ← (Gen.crs.u32_code (α := α)) base'9
    let t'11 ← (Gen.crs.earth_of (α := α)) connection t'10
    let t'12 ← (Gen.crs.with_linear_unit (α := α)) connection code text'8
    return ({ kind := Gen.crs.LoadedKind.Projected, definition := t'12 } : Gen.crs.Loaded)
  | _ =>
    pure ()
  let some conversion'13 := conversion
    | throw ((Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString code) ++ " has no conversion"))
  let t'14 ← Except.mapError (fun (_ : Unit) => (Gen.crs.unsupported (α := α)) ("EPSG:" ++ (toString code) ++ " base CRS `" ++ base_code ++ "` is not numeric")) (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) base_code)
  let base := t'14
  let t'15 ← (Gen.crs.u32_code (α := α)) base
  let t'16 ← (Gen.crs.earth_of (α := α)) connection t'15
  let earth := t'16
  let t'17 ← (Gen.crs.conversion_proj (α := α)) connection conversion'13 earth code
  let definition := t'17
  let t'18 ← (Gen.crs.with_linear_unit (α := α)) connection code definition
  let definition'19 := t'18
  return ({ kind := Gen.crs.LoadedKind.Projected, definition := definition'19 } : Gen.crs.Loaded)

@[nospecialize] def Gen.crs.load_crs {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : Int) : (Except Gen.outside.SqlError Gen.crs.Loaded) := do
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

end ProjModel

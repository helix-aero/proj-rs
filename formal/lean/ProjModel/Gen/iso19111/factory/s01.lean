-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.factory.layout_from_rows {α : Type} [Num α] (rows : (Array (String × String))) (path : String) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.factory.Layout) := do
  if (Int.ofNat rows.size) ≠ (2 : Int) then
    throw (Gen.iso19111.model.FactoryError.Sql (path ++ " lacks DATABASE.LAYOUT.VERSION.MAJOR / DATABASE.LAYOUT.VERSION.MINOR metadata. It comes from another PROJ installation."))
  let mut major := (0 : Int)
  let mut minor := (0 : Int)
  for (key, value) in rows do
    let number := (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) (Rs.trim value)).toOption.getD (0 : Int)
    if key = "DATABASE.LAYOUT.VERSION.MAJOR" then
      major := number
    else
      minor := number
  if major ≠ (Gen.iso19111.factory.LAYOUT_MAJOR (α := α) : Int) then
    throw (Gen.iso19111.model.FactoryError.Sql (path ++ " contains DATABASE.LAYOUT.VERSION.MAJOR = " ++ (toString major) ++ " whereas " ++ (toString (Gen.iso19111.factory.LAYOUT_MAJOR (α := α) : Int)) ++ " is expected. It comes from another PROJ installation."))
  if minor < (Gen.iso19111.factory.LAYOUT_MINOR (α := α) : Int) then
    throw (Gen.iso19111.model.FactoryError.Sql (path ++ " contains DATABASE.LAYOUT.VERSION.MINOR = " ++ (toString minor) ++ " whereas a number >= " ++ (toString (Gen.iso19111.factory.LAYOUT_MINOR (α := α) : Int)) ++ " is expected. It comes from another PROJ installation."))
  return ({ major := major, minor := minor } : Gen.iso19111.factory.Layout)

@[nospecialize] def Gen.iso19111.factory.db_error {α : Type} [Num α] (error : Gen.outside.SqlError) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Sql (Gen.outside.SqlError.to_string (α := α) error)

@[nospecialize] def Gen.iso19111.factory.layout_rows {α : Type} [Num α] (conn : (Gen.outside.Connection α)) (schema : String) : (Except Gen.iso19111.model.FactoryError (Array (String × String))) := do
  let sql := "SELECT key, CAST(value AS TEXT) FROM " ++ schema ++ "metadata WHERE key IN ('DATABASE.LAYOUT.VERSION.MAJOR', 'DATABASE.LAYOUT.VERSION.MINOR')"
  let t'1 ← Except.mapError (Gen.iso19111.factory.db_error (α := α)) (Gen.outside.Connection.prepare (α := α) conn sql)
  let mut statement := t'1
  let t'2 ← Except.mapError (Gen.iso19111.factory.db_error (α := α)) (Gen.outside.Statement.query (α := α) statement #[])
  let mut rows := t'2
  let mut out : (Array (String × String)) := #[]
  for _ in [0:Rs.loopFuel] do
    let t'5 := Gen.outside.Rows.next (α := α) rows
    match t'5 with
    | .ok (t'3, t'4) =>
      rows := t'4
    | .error _ => pure ()
    let t'6 ← Except.mapError (Gen.iso19111.factory.db_error (α := α)) (Except.map (fun x => x.1) t'5)
    let some row := t'6
      | break
    let t'7 ← Except.mapError (Gen.iso19111.factory.db_error (α := α)) (Gen.outside.Row.get_text (α := α) row (0 : Int))
    let key := t'7
    let t'8 ← Except.mapError (Gen.iso19111.factory.db_error (α := α)) (Gen.outside.Row.get_text (α := α) row (1 : Int))
    let value := t'8
    out := out.push (key, value)
  return out

@[nospecialize] def Gen.iso19111.factory.check_main_layout {α : Type} [Num α] (conn : (Gen.outside.Connection α)) (schema : String) (path : String) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.factory.Layout) := do
  let t'1 ← (Gen.iso19111.factory.layout_rows (α := α)) conn schema
  (Gen.iso19111.factory.layout_from_rows (α := α)) t'1 path

@[nospecialize] def Gen.iso19111.factory.attach {α : Type} [Num α] (conn : (Gen.outside.Connection α)) (schema : String) (path : String) : (Except Gen.iso19111.model.FactoryError Unit) := do
  let label := path
  let some file := some path
    | throw (Gen.iso19111.model.FactoryError.Sql ("Open of " ++ label ++ " failed: not UTF-8"))
  Except.mapError (fun (error : Gen.outside.SqlError) => Gen.iso19111.model.FactoryError.Sql ("Open of " ++ label ++ " failed: " ++ (Gen.outside.SqlError.to_string (α := α) error))) (Except.map (fun (_ : Int) => ()) (Gen.outside.Connection.execute (α := α) conn ("ATTACH DATABASE ? AS " ++ schema) #[(Gen.outside.ValueRef.Text (Rs.bytes file))]))

@[nospecialize] def Gen.iso19111.factory.check_auxiliary_layout {α : Type} [Num α] (conn : (Gen.outside.Connection α)) (schema : String) (path : String) (main_path : String) (main : Gen.iso19111.factory.Layout) : (Except Gen.iso19111.model.FactoryError Unit) := do
  let t'1 ← Except.mapError (Gen.iso19111.factory.db_error (α := α)) (Gen.outside.Connection.query_row (α := α) conn ("SELECT COUNT(*) FROM " ++ schema ++ ".sqlite_master WHERE name = 'metadata'") #[] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_int (α := α) row (0 : Int)) : (Except Gen.outside.SqlError Int))
  let has_metadata := t'1
  if has_metadata = (0 : Int) then
    return ()
  let t'2 ← (Gen.iso19111.factory.layout_rows (α := α)) conn (schema ++ ".")
  let rows := t'2
  if rows.isEmpty = true then
    return ()
  let t'3 ← (Gen.iso19111.factory.layout_from_rows (α := α)) rows path
  let layout := t'3
  if layout ≠ main then
    throw (Gen.iso19111.model.FactoryError.Sql ("Auxiliary database " ++ path ++ " contains a DATABASE.LAYOUT.VERSION =  " ++ (toString layout.major) ++ "." ++ (toString layout.minor) ++ " which is different from the one from the main database " ++ main_path ++ " which is " ++ (toString main.major) ++ "." ++ (toString main.minor)))
  return ()

@[nospecialize] def Gen.iso19111.factory.create_temp_views {α : Type} [Num α] (conn : (Gen.outside.Connection α)) (databases : Int) : (Except Gen.iso19111.model.FactoryError Unit) := do
  let mut t'1 : (Array (String × String × String)) := default
  if True then
    let t'2 ← Except.mapError (Gen.iso19111.factory.db_error (α := α)) (Gen.outside.Connection.prepare (α := α) conn "SELECT name, type, sql FROM db_0.sqlite_master WHERE type IN ('table', 'view') AND name NOT LIKE 'sqlite_stat%' ORDER BY rowid")
    let mut statement := t'2
    let t'9 ← (Except.mapError (Gen.iso19111.factory.db_error (α := α)) (Gen.outside.Statement.query_map (α := α) statement #[] (fun (row : (Gen.outside.Row α)) => (do
            let t'6 ← Gen.outside.Row.get_text (α := α) row (0 : Int)
            let t'7 ← Gen.outside.Row.get_text (α := α) row (1 : Int)
            let t'8 ← Gen.outside.Row.get_text (α := α) row (2 : Int)
            return (t'6, t'7, t'8))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError (String × String × String))))))
    let rows := t'9
    let t'10 ← Except.mapError (Gen.iso19111.factory.db_error (α := α)) (Rs.sequence rows)
    t'1 := t'10
  let objects := t'1
  for (name, kind, sql) in objects do
    if kind ≠ "table" then
      let t'11 ← Except.mapError (Gen.iso19111.factory.db_error (α := α)) (Gen.outside.Connection.execute_batch (α := α) conn (Rs.replace sql (Rs.pStr "CREATE VIEW") "CREATE TEMP VIEW"))
      continue
    let quoted := (Gen.iso19111.factory.quote_identifier (α := α)) name
    let mut t'12 : String := default
    if True then
      let t'13 ← Except.mapError (Gen.iso19111.factory.db_error (α := α)) (Gen.outside.Connection.prepare (α := α) conn ("PRAGMA db_0.table_info(" ++ ((Gen.iso19111.factory.quote_identifier (α := α)) name) ++ ")"))
      let mut statement := t'13
      let t'14 ← Except.mapError (Gen.iso19111.factory.db_error (α := α)) (Gen.outside.Statement.query_map (α := α) statement #[] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text (α := α) row (1 : Int)) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError String))))
      let rows := t'14
      let t'15 ← Except.mapError (Gen.iso19111.factory.db_error (α := α)) (Rs.sequence rows)
      let names := t'15
      let quoted'16 := names.map (fun (column : String) => (Gen.iso19111.factory.quote_identifier (α := α)) column)
      t'12 := Rs.join quoted'16 ", "
    let columns := t'12
    let mut view := "CREATE TEMP VIEW " ++ quoted ++ " AS "
    let mut first := true
    for index in Rs.rangeI (0 : Int) databases do
      let select := "SELECT " ++ columns ++ " FROM db_" ++ (toString index) ++ "." ++ quoted
      if (Gen.outside.Connection.prepare (α := α) conn (select ++ " LIMIT 0")).toOption.isNone = true then
        continue
      if ¬ (first = true) then
        view := view ++ (if name = "conversion_method" then " UNION " else " UNION ALL ")
      view := view ++ select
      first := false
    let t'17 ← Except.mapError (Gen.iso19111.factory.db_error (α := α)) (Gen.outside.Connection.execute_batch (α := α) conn view)
  return ()

@[nospecialize] def Gen.iso19111.factory.Cell.f64 {α : Type} [Num α] (self : (Gen.iso19111.factory.Cell α)) : (Except Gen.iso19111.model.FactoryError α) :=
  match self with | Gen.iso19111.factory.Cell.Real value => .ok value | Gen.iso19111.factory.Cell.Text value => Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid ("expected a number, got " ++ value)) (Rs.parseF value : Except Unit α) | Gen.iso19111.factory.Cell.Empty => .error (Gen.iso19111.model.FactoryError.Invalid "expected a number")

@[nospecialize] def Gen.iso19111.factory.Cell.read {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.Cell α)) := do
  let t'1 ← Except.mapError (fun (error : Gen.outside.SqlError) => Gen.iso19111.model.FactoryError.Sql (Gen.outside.SqlError.to_string (α := α) error)) (Gen.outside.Row.get_ref (α := α) row index)
  let value := t'1
  return match value with | Gen.outside.ValueRef.Null => Gen.iso19111.factory.Cell.Empty | Gen.outside.ValueRef.Integer value'2 => Gen.iso19111.factory.Cell.Text (toString value'2) | Gen.outside.ValueRef.Real value'3 => Gen.iso19111.factory.Cell.Real value'3 | Gen.outside.ValueRef.Text value'4 => Gen.iso19111.factory.Cell.Text (Rs.fromUtf8Lossy value'4) | Gen.outside.ValueRef.Blob _ => Gen.iso19111.factory.Cell.Empty

@[nospecialize] def Gen.iso19111.factory.domain_from_extent {α : Type} [Num α] (description : String) (south : (Gen.iso19111.factory.Cell α)) (north : (Gen.iso19111.factory.Cell α)) (west : (Gen.iso19111.factory.Cell α)) (east : (Gen.iso19111.factory.Cell α)) (scope : (Option String)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ObjectDomain α)) := do
  let mut t'1 : ((Option α) × (Option α) × (Option α) × (Option α)) := default
  if (Gen.iso19111.factory.Cell.empty (α := α) south) = true then
    t'1 := (none, none, none, none)
  else
    let t'2 ← Gen.iso19111.factory.Cell.f64 (α := α) south
    let t'3 ← Gen.iso19111.factory.Cell.f64 (α := α) west
    let t'4 ← Gen.iso19111.factory.Cell.f64 (α := α) north
    let t'5 ← Gen.iso19111.factory.Cell.f64 (α := α) east
    t'1 := (some t'2, some t'3, some t'4, some t'5)
  let bbox := t'1
  return ({ scope := Option.map (fun (x__ : String) => x__) (scope.filter (fun (text : String) => !text.isEmpty)), area := if description.isEmpty = true then none else (some description), south := bbox.1, west := bbox.2.1, north := bbox.2.2.1, east := bbox.2.2.2, vertical := none, temporal := none } : (Gen.iso19111.model.ObjectDomain α))

@[nospecialize] def Gen.iso19111.factory.normalize_measure {α : Type} [Num α] (unit_code : String) (value : String) : (Except Gen.iso19111.model.FactoryError (α × String)) := do
  if unit_code = "9110" then
    let t'1 ← Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid ("sexagesimal value " ++ value ++ " is not numeric")) (Rs.parseF value : Except Unit α)
    let number := t'1
    let sign := if (Num.isSignNegative number) = true then (-1.0 : α) else (1.0 : α)
    let text := Num.fixed 12 number
    let digits := (Rs.getO (Rs.split text (Rs.pChar '.')) (1 : Int)).getD "000000000000"
    let minutes := (Rs.parseF ((Rs.getStr digits 0 (2 : Int)).getD "0") : Except Unit α).toOption.getD (0.0 : α)
    let seconds_digits := (Rs.getStr digits (2 : Int) (Rs.slen digits)).getD "0"
    let seconds := (Rs.parseF seconds_digits : Except Unit α).toOption.getD (0.0 : α)
    let scale := Num.powi (10.0 : α) ((if (-(2 ^ 31)) ≤ (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Rs.slen seconds_digits) - (2 : Int)))) ∧ (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Rs.slen seconds_digits) - (2 : Int)))) ≤ (2 ^ 31 - 1) then Except.ok (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Rs.slen seconds_digits) - (2 : Int)))) else Except.error ()).toOption.getD (0 : Int))
    let degrees := ((Num.floor (Num.abs number)) + (minutes / (60.0 : α))) + ((seconds / scale) / (3600.0 : α))
    return (sign * degrees, "9102")
  let mut t'2 : α := default
  if value.isEmpty = true then
    t'2 := (0.0 : α)
  else
    let t'3 ← Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid ("value " ++ value ++ " is not numeric")) (Rs.parseF value : Except Unit α)
    t'2 := t'3
  let number := t'2
  return (number, unit_code)

@[nospecialize] def Gen.iso19111.factory.accuracy_of {α : Type} [Num α] (cell : (Gen.iso19111.factory.Cell α)) : (Option α) := do
  if (Gen.iso19111.factory.Cell.empty (α := α) cell) = true then
    return (← none)
  let t'1 ← (Gen.iso19111.factory.Cell.f64 (α := α) cell).toOption
  let value := t'1
  if Num.eq value (999.0 : α) then
    none
  else
    some value

@[nospecialize] def Gen.iso19111.factory.helmert_parameter {α : Type} [Num α] (name : String) (code : String) (value : (Gen.iso19111.factory.Cell α)) (unit : (Gen.iso19111.model.UnitOfMeasure α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Parameter α)) := do
  let mut t'1 : α := default
  if (Gen.iso19111.factory.Cell.empty (α := α) value) = true then
    t'1 := (0.0 : α)
  else
    let t'2 ← Gen.iso19111.factory.Cell.f64 (α := α) value
    t'1 := t'2
  return ({ name := name, code_space := "EPSG", code := code, value := Gen.iso19111.model.ParameterValue.Measure ({ value := t'1, unit := unit } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.Parameter α))

@[nospecialize] def Gen.iso19111.factory.order_of_identifiers {α : Type} [Num α] (left : (Array Gen.iso19111.model.Identifier)) (right : (Array Gen.iso19111.model.Identifier)) : Ordering := Id.run do
  for (left_id, right_id) in left.zip right do
    let space := Rs.cmpS (Gen.iso19111.model.Identifier.code_space' (α := α) left_id) (Gen.iso19111.model.Identifier.code_space' (α := α) right_id)
    if space ≠ Ordering.eq then
      return space
    let code := Rs.cmpS (Gen.iso19111.model.Identifier.code' (α := α) left_id) (Gen.iso19111.model.Identifier.code' (α := α) right_id)
    if code ≠ Ordering.eq then
      return code
  return Ordering.eq

@[nospecialize] def Gen.iso19111.factory.intersect_extents {α : Type} [Num α] (sofar : (Gen.iso19111.model.ObjectDomain α)) (part : (Gen.iso19111.model.ObjectDomain α)) : (Option (Gen.iso19111.model.ObjectDomain α)) := do
  match (Gen.iso19111.model.ObjectDomain.bounding_box (α := α) sofar, Gen.iso19111.model.ObjectDomain.bounding_box (α := α) part) with
  | (some left, some right) =>
    if (Gen.iso19111.model.BoundingBox.contains (α := α) left right) = true then
      return (← some part)
    if (Gen.iso19111.model.BoundingBox.contains (α := α) right left) = true then
      return (← some sofar)
    let t'1 ← Gen.iso19111.model.BoundingBox.extent_intersection (α := α) left right
    some ((Gen.iso19111.model.ObjectDomain.from_bounding_box (α := α)) t'1)
  | _ =>
    some sofar

@[nospecialize] def Gen.iso19111.factory.extent_of {α : Type} [Num α] (domain : (Gen.iso19111.model.ObjectDomain α)) : (Gen.iso19111.model.ObjectDomain α) :=
  ({ domain with scope := none } : (Gen.iso19111.model.ObjectDomain α))

@[nospecialize] def Gen.iso19111.factory.world_extent {α : Type} [Num α] : (Gen.iso19111.model.ObjectDomain α) :=
  ({ scope := none, area := some "World", south := some (-90.0 : α), west := some (-180.0 : α), north := some (90.0 : α), east := some (180.0 : α), vertical := none, temporal := none } : (Gen.iso19111.model.ObjectDomain α))

structure Gen.iso19111.factory.OperationRow (α : Type) where
  source : (String × String)
  target : (String × String)
  auth : String
  code : String
  table : String
  bbox : (Option (Gen.iso19111.model.BoundingBox α))
  area : α
  accuracy_missing : Bool
  accuracy : α
  replacement : (Option (String × String))
  replacement_is_unknown_grid : Bool
deriving Inhabited

@[nospecialize] def Gen.iso19111.factory.pseudo_area {α : Type} [Num α] (south : (Gen.iso19111.factory.Cell α)) (west : (Gen.iso19111.factory.Cell α)) (north : (Gen.iso19111.factory.Cell α)) (east : (Gen.iso19111.factory.Cell α)) : α := Id.run do
  let .ok south'1 := Gen.iso19111.factory.Cell.f64 (α := α) south
    | return (0.0 : α)
  let .ok west'3 := Gen.iso19111.factory.Cell.f64 (α := α) west
    | return (0.0 : α)
  let .ok north'5 := Gen.iso19111.factory.Cell.f64 (α := α) north
    | return (0.0 : α)
  let mut east'7 := (Gen.iso19111.factory.Cell.f64 (α := α) east).toOption.getD west'3
  if east'7 < west'3 then
    east'7 := east'7 + (360.0 : α)
  let south_rad := south'1 * (Gen.iso19111.factory.DEGREE_SI (α := α) : α)
  let north_rad := north'5 * (Gen.iso19111.factory.DEGREE_SI (α := α) : α)
  return (east'7 - west'3) * ((Num.sin north_rad) - (Num.sin south_rad))

@[nospecialize] def Gen.iso19111.factory.row_box {α : Type} [Num α] (south : (Gen.iso19111.factory.Cell α)) (west : (Gen.iso19111.factory.Cell α)) (north : (Gen.iso19111.factory.Cell α)) (east : (Gen.iso19111.factory.Cell α)) : (Option (Gen.iso19111.model.BoundingBox α)) := do
  let t'1 ← (Gen.iso19111.factory.Cell.f64 (α := α) west).toOption
  let t'2 ← (Gen.iso19111.factory.Cell.f64 (α := α) south).toOption
  let t'3 ← (Gen.iso19111.factory.Cell.f64 (α := α) east).toOption
  let t'4 ← (Gen.iso19111.factory.Cell.f64 (α := α) north).toOption
  some ((Gen.iso19111.model.BoundingBox.new (α := α)) t'1 t'2 t'3 t'4)

structure Gen.iso19111.factory.SortExtents (α : Type) where
  area : (Option (Gen.iso19111.model.ObjectDomain α))
  source : (Option (Gen.iso19111.model.ObjectDomain α))
  target : (Option (Gen.iso19111.model.ObjectDomain α))
deriving Inhabited

@[nospecialize] def Gen.iso19111.factory.extent_pseudo_area {α : Type} [Num α] (extent : (Gen.iso19111.model.ObjectDomain α)) : α :=
  (Option.map (fun (bbox : (Gen.iso19111.model.BoundingBox α)) => Gen.iso19111.model.BoundingBox.pseudo_area (α := α) bbox) (Gen.iso19111.model.ObjectDomain.bounding_box (α := α) extent)).getD (0.0 : α)

@[nospecialize] def Gen.iso19111.factory.extent_contains {α : Type} [Num α] (extent : (Gen.iso19111.model.ObjectDomain α)) (other : (Gen.iso19111.model.ObjectDomain α)) : Bool :=
  match (Gen.iso19111.model.ObjectDomain.bounding_box (α := α) extent, Gen.iso19111.model.ObjectDomain.bounding_box (α := α) other) with | (some left, some right) => Gen.iso19111.model.BoundingBox.contains (α := α) left right | _ => true

@[nospecialize] def Gen.iso19111.factory.extent_intersects {α : Type} [Num α] (extent : (Gen.iso19111.model.ObjectDomain α)) (other : (Gen.iso19111.model.ObjectDomain α)) : Bool :=
  match (Gen.iso19111.model.ObjectDomain.bounding_box (α := α) extent, Gen.iso19111.model.ObjectDomain.bounding_box (α := α) other) with | (some left, some right) => Gen.iso19111.model.BoundingBox.intersects (α := α) left right | _ => true

structure Gen.iso19111.factory.DatumTrfm (α : Type) where
  situation : String
  table : String
  auth : String
  code : String
  bbox : (Gen.iso19111.model.BoundingBox α)
deriving Inhabited

@[nospecialize] def Gen.iso19111.factory.DatumTrfm.key {α : Type} [Num α] (self : (Gen.iso19111.factory.DatumTrfm α)) : (String × String × String) :=
  (self.table, self.auth, self.code)

@[nospecialize] def Gen.iso19111.factory.epsg_code_of_identifiers {α : Type} [Num α] (identifiers : (Array Gen.iso19111.model.Identifier)) : Int :=
  ((identifiers.find? (fun (identifier : Gen.iso19111.model.Identifier) => decide ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = "EPSG"))).bind (fun (identifier : Gen.iso19111.model.Identifier) => (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.Identifier.code' (α := α) identifier)).toOption)).getD (0 : Int)

@[nospecialize] def Gen.iso19111.factory.epsg_code_of_parameter {α : Type} [Num α] (parameter : (Gen.iso19111.model.Parameter α)) : Int :=
  if (Gen.iso19111.model.Parameter.code_space' (α := α) parameter) = "EPSG" then ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.Parameter.code' (α := α) parameter)).toOption.getD (0 : Int)) else (0 : Int)

@[nospecialize] def Gen.iso19111.factory.same_unit {α : Type} [Num α] (left : (Gen.iso19111.model.UnitOfMeasure α)) (right : (Gen.iso19111.model.UnitOfMeasure α)) : Bool :=
  (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) left) = (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) right))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) left) - (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) right))) ≤ ((1.0e-15 : α) * (Num.abs (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) right)))))

inductive Gen.iso19111.factory.Access (α : Type) where
  | Shared (f0 : (Gen.outside.Connection α))
  | Own (f0 : (Option (Gen.outside.Connection α)))
deriving Inhabited

@[nospecialize] def Gen.iso19111.factory.Access.deref {α : Type} [Num α] (self : (Gen.iso19111.factory.Access α)) : (Gen.outside.Connection α) :=
  match self with | Gen.iso19111.factory.Access.Shared guard => guard | Gen.iso19111.factory.Access.Own guard => guard.getD default

@[nospecialize] def Gen.iso19111.factory.angular_unit {α : Type} [Num α] (name : (Option String)) (factor : α) : (Gen.iso19111.model.UnitOfMeasure α) :=
  (let t'1 := name; match t'1 with | none => Gen.iso19111.model.UnitOfMeasure.degree (α := α) | some name'2 => (if ((Rs.eqIgnoreCase name'2 "degree") = true) then (Gen.iso19111.model.UnitOfMeasure.degree (α := α)) else (match t'1 with | some name'3 => (if ((Rs.eqIgnoreCase name'3 "grad") = true) then (Gen.iso19111.model.UnitOfMeasure.grad (α := α)) else (match t'1 with | some name'4 => (Gen.iso19111.model.UnitOfMeasure.new (α := α)) name'4 factor Gen.iso19111.model.UnitKind.Angular | _ => default)) | _ => (match t'1 with | some name'5 => (Gen.iso19111.model.UnitOfMeasure.new (α := α)) name'5 factor Gen.iso19111.model.UnitKind.Angular | _ => default))) | _ => (match t'1 with | some name'6 => (if ((Rs.eqIgnoreCase name'6 "grad") = true) then (Gen.iso19111.model.UnitOfMeasure.grad (α := α)) else (match t'1 with | some name'7 => (Gen.iso19111.model.UnitOfMeasure.new (α := α)) name'7 factor Gen.iso19111.model.UnitKind.Angular | _ => default)) | _ => (match t'1 with | some name'8 => (Gen.iso19111.model.UnitOfMeasure.new (α := α)) name'8 factor Gen.iso19111.model.UnitKind.Angular | _ => default)))

@[nospecialize] def Gen.iso19111.factory.linear_unit {α : Type} [Num α] (name : (Option String)) (factor : α) : (Gen.iso19111.model.UnitOfMeasure α) :=
  (let t'1 := name; match t'1 with | none => Gen.iso19111.model.UnitOfMeasure.metre (α := α) | some name'2 => (if (((Rs.eqIgnoreCase name'2 "metre") = true) ∨ ((Rs.eqIgnoreCase name'2 "meter") = true)) then (Gen.iso19111.model.UnitOfMeasure.metre (α := α)) else (match t'1 with | some name'3 => (Gen.iso19111.model.UnitOfMeasure.new (α := α)) name'3 factor Gen.iso19111.model.UnitKind.Linear | _ => default)) | _ => (match t'1 with | some name'4 => (Gen.iso19111.model.UnitOfMeasure.new (α := α)) name'4 factor Gen.iso19111.model.UnitKind.Linear | _ => default))

end ProjModel

-- Written by formal/extract from src/iso19111/factory.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound_ops.s02
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.esri_parammap.s00
import ProjModel.Gen.iso19111.esri_parammap.s02
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.search_cache.s02
import ProjModel.Gen.iso19111.shared.s02
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projdb.s00
import ProjModel.Gen.projdb.s01
import ProjModel.Gen.projdb.s02

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.factory.Connections (α : Type) where
  own : (Option (Gen.outside.Connection α))
  shared : (Option (Gen.outside.Connection α))
  search : (Gen.iso19111.search_cache.SearchCache α)
deriving Inhabited

structure Gen.iso19111.factory.DatabaseContext (α : Type) where
  conn : (Gen.iso19111.factory.Connections α)
  attachment : Gen.iso19111.factory.Attachment
  insert_session : Bool
deriving Inhabited

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.from_connection {α : Type} [Num α] (conn : (Gen.outside.Connection α)) (attachment : Gen.iso19111.factory.Attachment) : (Gen.iso19111.factory.DatabaseContext α) := Id.run do
  return ({ conn := ({ own := some conn, shared := none, search := (default : (Gen.iso19111.search_cache.SearchCache α)) } : (Gen.iso19111.factory.Connections α)), attachment := attachment, insert_session := false } : (Gen.iso19111.factory.DatabaseContext α))

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.create {α : Type} [Num α] : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.DatabaseContext α)) := do
  let sql_error := fun (error : Gen.projdb.DbFail) => Gen.iso19111.model.FactoryError.Sql ((Gen.projdb.DbFail.fmt (α := α) error "").toOption.getD "")
  let t'1 ← Except.mapError sql_error (Gen.projdb.shared_read_only (α := α))
  let some shared := t'1
    | let t'2 ← Except.mapError sql_error (Gen.projdb.open_connection (α := α))
      let conn := t'2
      let t'3 ← (Gen.iso19111.factory.check_main_layout (α := α)) conn "" "proj.db"
      return (Gen.iso19111.factory.DatabaseContext.from_connection (α := α)) conn Gen.iso19111.factory.Attachment.Direct
  let t'4 ← (Gen.iso19111.factory.check_main_layout (α := α)) ((.ok shared : Except Unit _).toOption.getD default) "" "proj.db"
  return ({ conn := ({ own := none, shared := some shared, search := (default : (Gen.iso19111.search_cache.SearchCache α)) } : (Gen.iso19111.factory.Connections α)), attachment := Gen.iso19111.factory.Attachment.Direct, insert_session := false } : (Gen.iso19111.factory.DatabaseContext α))

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.open' {α : Type} [Num α] (path : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.DatabaseContext α)) := do
  let label := path
  let t'1 ← Except.mapError (fun (error : Gen.outside.SqlError) => Gen.iso19111.model.FactoryError.Sql ("Open of " ++ label ++ " failed: " ++ (Gen.outside.SqlError.to_string (α := α) error))) ((Gen.outside.Connection.open_with_flags (α := α)) path (Rs.bitOr (Gen.outside.OpenFlags.SQLITE_OPEN_READ_ONLY (α := α) : Int) (Gen.outside.OpenFlags.SQLITE_OPEN_NO_MUTEX (α := α) : Int)))
  let conn := t'1
  let t'2 ← (Gen.iso19111.factory.check_main_layout (α := α)) conn "" label
  return (Gen.iso19111.factory.DatabaseContext.from_connection (α := α)) conn Gen.iso19111.factory.Attachment.Direct

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.create_with_auxiliary {α : Type} [Num α] (path : (Option String)) (auxiliary : (Array String)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.DatabaseContext α)) := do
  if auxiliary.isEmpty = true then
    match path with
    | some path'1 =>
      return (← (Gen.iso19111.factory.DatabaseContext.open' (α := α)) path'1)
    | none =>
      return (← Gen.iso19111.factory.DatabaseContext.create (α := α))
  let t'4 ← Except.mapError (Gen.iso19111.factory.db_error (α := α)) ((Gen.outside.Connection.open_with_flags (α := α)) ":memory:" (Rs.bitOr (Rs.bitOr (Gen.outside.OpenFlags.SQLITE_OPEN_READ_WRITE (α := α) : Int) (Gen.outside.OpenFlags.SQLITE_OPEN_NO_MUTEX (α := α) : Int)) (Gen.outside.OpenFlags.SQLITE_OPEN_URI (α := α) : Int)))
  let mut conn := t'4
  let mut t'5 : String := default
  match path with
  | some path'6 =>
    let t'8 ← (Gen.iso19111.factory.attach (α := α)) conn (Gen.iso19111.factory.MAIN_SCHEMA (α := α) : String) path'6
    t'5 := path'6
  | none =>
    let t'10 ← Except.mapError (Gen.iso19111.factory.db_error (α := α)) (Gen.outside.Connection.execute_batch (α := α) conn ("ATTACH DATABASE ':memory:' AS " ++ (Gen.iso19111.factory.MAIN_SCHEMA (α := α) : String)))
    let t'11 ← Except.mapError (Gen.iso19111.factory.db_error (α := α)) ((Gen.projdb.deserialize_embedded (α := α)) conn (Gen.iso19111.factory.MAIN_SCHEMA (α := α) : String))
    conn := t'11
    t'5 := "proj.db"
  let main_label := t'5
  let t'12 ← (Gen.iso19111.factory.check_main_layout (α := α)) conn "db_0." main_label
  let main := t'12
  for (index, path'13) in auxiliary.mapIdx fun k x => ((k : Int), x) do
    let schema := "db_" ++ (toString (index + (1 : Int)))
    let t'14 ← (Gen.iso19111.factory.attach (α := α)) conn schema path'13
    let t'15 ← (Gen.iso19111.factory.check_auxiliary_layout (α := α)) conn schema path'13 main_label main
  let t'16 ← (Gen.iso19111.factory.create_temp_views (α := α)) conn ((Int.ofNat auxiliary.size) + (1 : Int))
  return (Gen.iso19111.factory.DatabaseContext.from_connection (α := α)) conn Gen.iso19111.factory.Attachment.Auxiliary

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.open_with_vfs {α : Type} [Num α] (path : (Option String)) (vfs : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.DatabaseContext α)) := do
  let (conn, label) := match path with | some path'1 => ((Gen.projdb.open_file (α := α)) path'1 (some vfs), path'1) | none => ((Gen.projdb.open_embedded_with_vfs (α := α)) vfs, "proj.db")
  let t'2 ← Except.mapError (fun (error : Gen.projdb.DbFail) => Gen.iso19111.model.FactoryError.Sql ((Gen.projdb.DbFail.fmt (α := α) error "").toOption.getD "")) conn
  let conn'3 := t'2
  let t'4 ← (Gen.iso19111.factory.check_main_layout (α := α)) conn'3 "" label
  return (Gen.iso19111.factory.DatabaseContext.from_connection (α := α)) conn'3 Gen.iso19111.factory.Attachment.Direct

structure Gen.iso19111.factory.AuthorityFactory (α : Type) where
  db : (Gen.iso19111.factory.DatabaseContext α)
  authority : String
deriving Inhabited

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) : (Gen.iso19111.factory.AuthorityFactory α) :=
  ({ db := db, authority := authority } : (Gen.iso19111.factory.AuthorityFactory α))

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.query {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (sql : String) (params : (Array String)) : (Except Gen.iso19111.model.FactoryError (Array (Array (Gen.iso19111.factory.Cell α)))) := do
  let connection := Gen.outside.embedded (α := α)
  let t'1 ← Except.mapError (fun (error : Gen.outside.SqlError) => Gen.iso19111.model.FactoryError.Sql (Gen.outside.SqlError.to_string (α := α) error)) (Gen.outside.Connection.prepare (α := α) connection sql)
  let statement := t'1
  let t'2 ← Except.mapError (fun (error : Gen.outside.SqlError) => Gen.iso19111.model.FactoryError.Sql (Gen.outside.SqlError.to_string (α := α) error)) (Gen.outside.Statement.query (α := α) statement (params.map fun x => (Gen.outside.ValueRef.Text (Rs.bytes x))))
  let mut rows := t'2
  let mut out : (Array (Array (Gen.iso19111.factory.Cell α))) := #[]
  for _ in [0:Rs.loopFuel] do
    let t'5 := Gen.outside.Rows.next (α := α) rows
    match t'5 with
    | .ok (t'3, t'4) =>
      rows := t'4
    | .error _ => pure ()
    let t'6 ← Except.mapError (fun (error : Gen.outside.SqlError) => Gen.iso19111.model.FactoryError.Sql (Gen.outside.SqlError.to_string (α := α) error)) (Except.map (fun x => x.1) t'5)
    let some row := t'6
      | break
    let width := Gen.outside.Row.column_count (α := α) row
    let mut cells : (Array (Gen.iso19111.factory.Cell α)) := #[]
    for index in Rs.rangeI (0 : Int) width do
      let t'7 ← (Gen.iso19111.factory.Cell.read (α := α)) row index
      cells := cells.push t'7
    out := out.push cells
  return out

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.get_crs_info_list {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.factory.CrsInfo α))) := do
  let auth := self.authority
  let sql := "SELECT * FROM (SELECT c.auth_name, c.code, c.name, c.type, c.deprecated, a.west_lon, a.south_lat, a.east_lon, a.north_lat, a.description, NULL, cb.name FROM geodetic_crs c LEFT JOIN usage u ON u.object_table_name = 'geodetic_crs' AND u.object_auth_name = c.auth_name AND u.object_code = c.code LEFT JOIN extent a ON a.auth_name = u.extent_auth_name AND a.code = u.extent_code LEFT JOIN geodetic_datum gd ON gd.auth_name = c.datum_auth_name AND gd.code = c.datum_code LEFT JOIN ellipsoid e ON e.auth_name = gd.ellipsoid_auth_name AND e.code = gd.ellipsoid_code LEFT JOIN celestial_body cb ON cb.auth_name = e.celestial_body_auth_name AND cb.code = e.celestial_body_code WHERE (?1 = '' OR c.auth_name = ?1) UNION ALL SELECT c.auth_name, c.code, c.name, 'projected', c.deprecated, a.west_lon, a.south_lat, a.east_lon, a.north_lat, a.description, cm.name, cb.name FROM projected_crs c LEFT JOIN conversion_table conv ON c.conversion_auth_name = conv.auth_name AND c.conversion_code = conv.code LEFT JOIN conversion_method cm ON conv.method_auth_name = cm.auth_name AND conv.method_code = cm.code LEFT JOIN geodetic_crs gcrs ON gcrs.auth_name = c.geodetic_crs_auth_name AND gcrs.code = c.geodetic_crs_code LEFT JOIN usage u ON u.object_table_name = 'projected_crs' AND u.object_auth_name = c.auth_name AND u.object_code = c.code LEFT JOIN extent a ON a.auth_name = u.extent_auth_name AND a.code = u.extent_code LEFT JOIN geodetic_datum gd ON gd.auth_name = gcrs.datum_auth_name AND gd.code = gcrs.datum_code LEFT JOIN ellipsoid e ON e.auth_name = gd.ellipsoid_auth_name AND e.code = gd.ellipsoid_code LEFT JOIN celestial_body cb ON cb.auth_name = e.celestial_body_auth_name AND cb.code = e.celestial_body_code WHERE (?1 = '' OR c.auth_name = ?1) UNION ALL SELECT c.auth_name, c.code, c.name, 'vertical', c.deprecated, a.west_lon, a.south_lat, a.east_lon, a.north_lat, a.description, NULL, 'Earth' FROM vertical_crs c LEFT JOIN usage u ON u.object_table_name = 'vertical_crs' AND u.object_auth_name = c.auth_name AND u.object_code = c.code LEFT JOIN extent a ON a.auth_name = u.extent_auth_name AND a.code = u.extent_code WHERE (?1 = '' OR c.auth_name = ?1) UNION ALL SELECT c.auth_name, c.code, c.name, 'compound', c.deprecated, a.west_lon, a.south_lat, a.east_lon, a.north_lat, a.description, NULL, 'Earth' FROM compound_crs c LEFT JOIN usage u ON u.object_table_name = 'compound_crs' AND u.object_auth_name = c.auth_name AND u.object_code = c.code LEFT JOIN extent a ON a.auth_name = u.extent_auth_name AND a.code = u.extent_code WHERE (?1 = '' OR c.auth_name = ?1) UNION ALL SELECT c.auth_name, c.code, c.name, 'engineering', c.deprecated, a.west_lon, a.south_lat, a.east_lon, a.north_lat, a.description, NULL, 'Earth' FROM engineering_crs c LEFT JOIN usage u ON u.object_table_name = 'engineering_crs' AND u.object_auth_name = c.auth_name AND u.object_code = c.code LEFT JOIN extent a ON a.auth_name = u.extent_auth_name AND a.code = u.extent_code WHERE (?1 = '' OR c.auth_name = ?1) UNION ALL SELECT c.auth_name, c.code, c.name, 'derived projected', c.deprecated, a.west_lon, a.south_lat, a.east_lon, a.north_lat, a.description, NULL, 'Earth' FROM derived_projected_crs c LEFT JOIN usage u ON u.object_table_name = 'derived_projected_crs' AND u.object_auth_name = c.auth_name AND u.object_code = c.code LEFT JOIN extent a ON a.auth_name = u.extent_auth_name AND a.code = u.extent_code WHERE (?1 = '' OR c.auth_name = ?1)) r ORDER BY auth_name, code"
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql #[auth]
  let rows := t'1
  let mut list : (Array (Gen.iso19111.factory.CrsInfo α)) := #[]
  for row in rows do
    let mut t'2 : (Option (α × α × α × α)) := default
    if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (5 : Int))) = true then
      t'2 := none
    else
      let t'3 ← Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (5 : Int))
      let t'4 ← Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (6 : Int))
      let t'5 ← Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (7 : Int))
      let t'6 ← Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (8 : Int))
      t'2 := some (t'3, t'4, t'5, t'6)
    let bbox := t'2
    list := list.push ({ authority := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), code := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)), name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)), type_name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)), deprecated := Gen.iso19111.factory.Cell.flag (α := α) (Rs.idx row (4 : Int)), west_lon := Option.map (fun (value : (α × α × α × α)) => value.1) bbox, south_lat := Option.map (fun (value : (α × α × α × α)) => value.2.1) bbox, east_lon := Option.map (fun (value : (α × α × α × α)) => value.2.2.1) bbox, north_lat := Option.map (fun (value : (α × α × α × α)) => value.2.2.2) bbox, area_name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (9 : Int)), projection_method_name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (10 : Int)), celestial_body_name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (11 : Int)) } : (Gen.iso19111.factory.CrsInfo α))
  return list

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.metadata {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (key : String) : (Except Gen.iso19111.model.FactoryError (Option String)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT value FROM metadata WHERE key = ?" #[key]
  let rows := t'1
  return Option.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.getO rows 0)

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.child {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (authority : String) : (Gen.iso19111.factory.AuthorityFactory α) :=
  if (authority.isEmpty = true) ∨ (authority = self.authority) then self else ({ db := self.db, authority := authority } : (Gen.iso19111.factory.AuthorityFactory α))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.UnitOfMeasure α)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db "SELECT name, conv_factor, type FROM unit_of_measure WHERE auth_name = ? AND code = ?" #[self.authority, code]
  let row := t'1
  let some row'2 := Rs.getO row 0
    | throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "unit of measure" self.authority code)
  let mut name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row'2 (0 : Int))
  if name = "degree (supplier to define representation)" then
    name := "degree"
  let mut t'3 : α := default
  if (code = "9107") ∨ (code = "9108") then
    t'3 := (Gen.iso19111.factory.DEGREE_SI (α := α) : α)
  else
    let t'4 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.wrap (α := α)) "unit of measure" self.authority code ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row'2 (1 : Int)))
    t'3 := t'4
  let mut factor := t'3
  if (Num.abs (factor - (Gen.iso19111.factory.DEGREE_SI (α := α) : α))) < ((Gen.iso19111.factory.FACTOR_EPS (α := α) : α) * (Gen.iso19111.factory.DEGREE_SI (α := α) : α)) then
    factor := (Gen.iso19111.factory.DEGREE_SI (α := α) : α)
  else
    if (Num.abs (factor - (Gen.iso19111.factory.ARC_SECOND_SI (α := α) : α))) < ((Gen.iso19111.factory.FACTOR_EPS (α := α) : α) * (Gen.iso19111.factory.ARC_SECOND_SI (α := α) : α)) then
      factor := (Gen.iso19111.factory.ARC_SECOND_SI (α := α) : α)
  let kind := match Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row'2 (2 : Int)) with | "length" => Gen.iso19111.model.UnitKind.Linear | "angle" => Gen.iso19111.model.UnitKind.Angular | "scale" => Gen.iso19111.model.UnitKind.Scale | "time" => Gen.iso19111.model.UnitKind.Time | "parametric" => Gen.iso19111.model.UnitKind.Parametric | _ => Gen.iso19111.model.UnitKind.Unknown
  return ({ name := name, factor := factor, kind := kind, code_space := self.authority, code := code } : (Gen.iso19111.model.UnitOfMeasure α))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_coordinate_system {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateSystem α)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db "SELECT axis.name, abbrev, orientation, uom_auth_name, uom_code, cs.type FROM axis LEFT JOIN coordinate_system cs ON axis.coordinate_system_auth_name = cs.auth_name AND axis.coordinate_system_code = cs.code WHERE coordinate_system_auth_name = ? AND coordinate_system_code = ? ORDER BY coordinate_system_order" #[self.authority, code]
  let rows := t'1
  if rows.isEmpty = true then
    throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "coordinate system" self.authority code)
  let cs_type := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx (Rs.idx rows (0 : Int)) (5 : Int))
  let mut axes : (Array (Gen.iso19111.model.Axis α)) := #[]
  for row in rows do
    if ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (3 : Int))) = true) ∧ (cs_type ≠ "ordinal") then
      throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code "an axis has no unit")
    let mut t'2 : (Gen.iso19111.model.UnitOfMeasure α) := default
    if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (3 : Int))) = true then
      t'2 := ({ name := "", factor := (0.0 : α), kind := Gen.iso19111.model.UnitKind.None, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α))
    else
      let t'3 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))
      t'2 := t'3
    let unit := t'2
    let t'4 ← Except.mapError (fun (error : String) => (Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code error) ((Gen.iso19111.factory.axis_direction (α := α)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))))
    let (direction, meridian) := t'4
    let mut axis := (Gen.iso19111.model.Axis.new (α := α)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) direction unit
    match meridian with
    | some value =>
      axis := ({ axis with meridian := some ({ longitude := ({ value := value, unit := Gen.iso19111.model.UnitOfMeasure.degree (α := α) } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.Meridian α)) } : (Gen.iso19111.model.Axis α))
    | _ =>
      pure ()
    axes := axes.push axis
  let identified : (Gen.iso19111.model.Identified α) := Gen.iso19111.model.Identified.with_id (α := α) (Gen.iso19111.model.Identified.default' (α := α)) self.authority code
  let t'7 := cs_type
  match t'7 with
  | "ellipsoidal" =>
    if (((Int.ofNat axes.size) = (2 : Int)) ∨ ((Int.ofNat axes.size) = (3 : Int))) then
      return Gen.iso19111.model.CoordinateSystem.Ellipsoidal ({ identified := identified, axes := axes } : (Gen.iso19111.model.EllipsoidalCS α))
    else
      match t'7 with
      | "Cartesian" =>
        if (((Int.ofNat axes.size) = (2 : Int)) ∨ ((Int.ofNat axes.size) = (3 : Int))) then
          return Gen.iso19111.model.CoordinateSystem.Cartesian ({ identified := identified, axes := axes } : (Gen.iso19111.model.CartesianCS α))
        else
          match t'7 with
          | "spherical" =>
            if (((Int.ofNat axes.size) = (2 : Int)) ∨ ((Int.ofNat axes.size) = (3 : Int))) then
              return Gen.iso19111.model.CoordinateSystem.Spherical ({ identified := identified, axes := axes } : (Gen.iso19111.model.SphericalCS α))
            else
              match t'7 with
              | "vertical" =>
                if ((Int.ofNat axes.size) = (1 : Int)) then
                  let t'12 := (0 : Int)
                  let t'13 := Rs.idx axes t'12
                  axes := axes.eraseIdxIfInBounds t'12.toNat
                  return Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := identified, axis := t'13 } : (Gen.iso19111.model.VerticalCS α))
                else
                  match t'7 with
                  | "ordinal" =>
                    return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := identified, axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                  | other =>
                    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code ("unhandled coordinate system type " ++ other))
              | _ =>
                match t'7 with
                | "ordinal" =>
                  return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := identified, axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                | other =>
                  throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code ("unhandled coordinate system type " ++ other))
          | _ =>
            match t'7 with
            | "vertical" =>
              if ((Int.ofNat axes.size) = (1 : Int)) then
                let t'19 := (0 : Int)
                let t'20 := Rs.idx axes t'19
                axes := axes.eraseIdxIfInBounds t'19.toNat
                return Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := identified, axis := t'20 } : (Gen.iso19111.model.VerticalCS α))
              else
                match t'7 with
                | "ordinal" =>
                  return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := identified, axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                | other =>
                  throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code ("unhandled coordinate system type " ++ other))
            | _ =>
              match t'7 with
              | "ordinal" =>
                return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := identified, axes := axes } : (Gen.iso19111.model.OrdinalCS α))
              | other =>
                throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code ("unhandled coordinate system type " ++ other))
      | _ =>
        match t'7 with
        | "spherical" =>
          if (((Int.ofNat axes.size) = (2 : Int)) ∨ ((Int.ofNat axes.size) = (3 : Int))) then
            return Gen.iso19111.model.CoordinateSystem.Spherical ({ identified := identified, axes := axes } : (Gen.iso19111.model.SphericalCS α))
          else
            match t'7 with
            | "vertical" =>
              if ((Int.ofNat axes.size) = (1 : Int)) then
                let t'27 := (0 : Int)
                let t'28 := Rs.idx axes t'27
                axes := axes.eraseIdxIfInBounds t'27.toNat
                return Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := identified, axis := t'28 } : (Gen.iso19111.model.VerticalCS α))
              else
                match t'7 with
                | "ordinal" =>
                  return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := identified, axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                | other =>
                  throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code ("unhandled coordinate system type " ++ other))
            | _ =>
              match t'7 with
              | "ordinal" =>
                return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := identified, axes := axes } : (Gen.iso19111.model.OrdinalCS α))
              | other =>
                throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code ("unhandled coordinate system type " ++ other))
        | _ =>
          match t'7 with
          | "vertical" =>
            if ((Int.ofNat axes.size) = (1 : Int)) then
              let t'34 := (0 : Int)
              let t'35 := Rs.idx axes t'34
              axes := axes.eraseIdxIfInBounds t'34.toNat
              return Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := identified, axis := t'35 } : (Gen.iso19111.model.VerticalCS α))
            else
              match t'7 with
              | "ordinal" =>
                return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := identified, axes := axes } : (Gen.iso19111.model.OrdinalCS α))
              | other =>
                throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code ("unhandled coordinate system type " ++ other))
          | _ =>
            match t'7 with
            | "ordinal" =>
              return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := identified, axes := axes } : (Gen.iso19111.model.OrdinalCS α))
            | other =>
              throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code ("unhandled coordinate system type " ++ other))
  | _ =>
    match t'7 with
    | "Cartesian" =>
      if (((Int.ofNat axes.size) = (2 : Int)) ∨ ((Int.ofNat axes.size) = (3 : Int))) then
        return Gen.iso19111.model.CoordinateSystem.Cartesian ({ identified := identified, axes := axes } : (Gen.iso19111.model.CartesianCS α))
      else
        match t'7 with
        | "spherical" =>
          if (((Int.ofNat axes.size) = (2 : Int)) ∨ ((Int.ofNat axes.size) = (3 : Int))) then
            return Gen.iso19111.model.CoordinateSystem.Spherical ({ identified := identified, axes := axes } : (Gen.iso19111.model.SphericalCS α))
          else
            match t'7 with
            | "vertical" =>
              if ((Int.ofNat axes.size) = (1 : Int)) then
                let t'43 := (0 : Int)
                let t'44 := Rs.idx axes t'43
                axes := axes.eraseIdxIfInBounds t'43.toNat
                return Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := identified, axis := t'44 } : (Gen.iso19111.model.VerticalCS α))
              else
                match t'7 with
                | "ordinal" =>
                  return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := identified, axes := axes } : (Gen.iso19111.model.OrdinalCS α))
                | other =>
                  throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code ("unhandled coordinate system type " ++ other))
            | _ =>
              match t'7 with
              | "ordinal" =>
                return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := identified, axes := axes } : (Gen.iso19111.model.OrdinalCS α))
              | other =>
                throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code ("unhandled coordinate system type " ++ other))
        | _ =>
          match t'7 with
          | "vertical" =>
            if ((Int.ofNat axes.size) = (1 : Int)) then
              let t'50 := (0 : Int)
              let t'51 := Rs.idx axes t'50
              axes := axes.eraseIdxIfInBounds t'50.toNat
              return Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := identified, axis := t'51 } : (Gen.iso19111.model.VerticalCS α))
            else
              match t'7 with
              | "ordinal" =>
                return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := identified, axes := axes } : (Gen.iso19111.model.OrdinalCS α))
              | other =>
                throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code ("unhandled coordinate system type " ++ other))
          | _ =>
            match t'7 with
            | "ordinal" =>
              return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := identified, axes := axes } : (Gen.iso19111.model.OrdinalCS α))
            | other =>
              throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code ("unhandled coordinate system type " ++ other))
    | _ =>
      match t'7 with
      | "spherical" =>
        if (((Int.ofNat axes.size) = (2 : Int)) ∨ ((Int.ofNat axes.size) = (3 : Int))) then
          return Gen.iso19111.model.CoordinateSystem.Spherical ({ identified := identified, axes := axes } : (Gen.iso19111.model.SphericalCS α))
        else
          match t'7 with
          | "vertical" =>
            if ((Int.ofNat axes.size) = (1 : Int)) then
              let t'58 := (0 : Int)
              let t'59 := Rs.idx axes t'58
              axes := axes.eraseIdxIfInBounds t'58.toNat
              return Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := identified, axis := t'59 } : (Gen.iso19111.model.VerticalCS α))
            else
              match t'7 with
              | "ordinal" =>
                return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := identified, axes := axes } : (Gen.iso19111.model.OrdinalCS α))
              | other =>
                throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code ("unhandled coordinate system type " ++ other))
          | _ =>
            match t'7 with
            | "ordinal" =>
              return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := identified, axes := axes } : (Gen.iso19111.model.OrdinalCS α))
            | other =>
              throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code ("unhandled coordinate system type " ++ other))
      | _ =>
        match t'7 with
        | "vertical" =>
          if ((Int.ofNat axes.size) = (1 : Int)) then
            let t'65 := (0 : Int)
            let t'66 := Rs.idx axes t'65
            axes := axes.eraseIdxIfInBounds t'65.toNat
            return Gen.iso19111.model.CoordinateSystem.Vertical ({ identified := identified, axis := t'66 } : (Gen.iso19111.model.VerticalCS α))
          else
            match t'7 with
            | "ordinal" =>
              return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := identified, axes := axes } : (Gen.iso19111.model.OrdinalCS α))
            | other =>
              throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code ("unhandled coordinate system type " ++ other))
        | _ =>
          match t'7 with
          | "ordinal" =>
            return Gen.iso19111.model.CoordinateSystem.Ordinal ({ identified := identified, axes := axes } : (Gen.iso19111.model.OrdinalCS α))
          | other =>
            throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate system" self.authority code ("unhandled coordinate system type " ++ other))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.one {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (sql : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.factory.Cell α))) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql #[self.authority, code]
  let rows := t'1
  Rs.okOr (Rs.getO rows 0) ((Gen.iso19111.model.FactoryError.missing (α := α)) "object" self.authority code)

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.usages {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (table : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.ObjectDomain α))) := do
  let mut t'1 : (Array (Array (Gen.iso19111.factory.Cell α))) := default
  if ((table = "geodetic_crs") ∧ (code = "4326")) ∧ (self.authority = "EPSG") then
    let t'2 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db "SELECT extent.description, extent.south_lat, extent.north_lat, extent.west_lon, extent.east_lon, scope.scope FROM extent, scope WHERE extent.code = '1262' AND scope.code = '1183'" #[]
    t'1 := t'2
  else
    let t'3 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db "SELECT extent.description, extent.south_lat, extent.north_lat, extent.west_lon, extent.east_lon, scope.scope, (CASE WHEN scope.scope LIKE '%large scale%' THEN 0 ELSE 1 END), usage.auth_name, usage.code FROM usage JOIN extent ON usage.extent_auth_name = extent.auth_name AND usage.extent_code = extent.code JOIN scope ON usage.scope_auth_name = scope.auth_name AND usage.scope_code = scope.code WHERE object_table_name = ? AND object_auth_name = ? AND object_code = ? AND NOT (usage.extent_auth_name = 'PROJ' AND usage.extent_code = 'EXTENT_UNKNOWN') AND NOT (usage.scope_auth_name = 'PROJ' AND usage.scope_code = 'SCOPE_UNKNOWN')" #[table, self.authority, code]
    let mut rows := t'3
    rows := Rs.sortBy (fun (left : (Array (Gen.iso19111.factory.Cell α))) (right : (Array (Gen.iso19111.factory.Cell α))) => (let score_left := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx left (6 : Int)); let score_right := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx right (6 : Int)); Ordering.then (Ordering.then (Rs.cmpS score_left score_right) (Rs.cmpS (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx left (7 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx right (7 : Int))))) (Rs.cmpS (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx left (8 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx right (8 : Int)))))) rows
    t'1 := rows
  let rows := t'1
  let mut domains : (Array (Gen.iso19111.model.ObjectDomain α)) := #[]
  for row in rows do
    match (Gen.iso19111.factory.domain_from_extent (α := α)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (1 : Int)) (Rs.idx row (2 : Int)) (Rs.idx row (3 : Int)) (Rs.idx row (4 : Int)) (some (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int)))) with
    | .ok domain =>
      domains := domains.push domain
    | _ =>
      pure ()
  return domains

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.properties {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (name : String) (deprecated : (Gen.iso19111.factory.Cell α)) (remarks : String) (table : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Identified α)) := do
  let mut identified := Gen.iso19111.model.Identified.with_id (α := α) ((Gen.iso19111.model.Identified.named (α := α)) name) self.authority code
  identified := ({ identified with deprecated := Gen.iso19111.factory.Cell.flag (α := α) deprecated } : (Gen.iso19111.model.Identified α))
  identified := ({ identified with remarks := remarks } : (Gen.iso19111.model.Identified α))
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.usages (α := α) self table code
  identified := ({ identified with domains := t'1 } : (Gen.iso19111.model.Identified α))
  return identified

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_engineering_datum {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.EngineeringDatum α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "engineering datum" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, publication_date, anchor, anchor_epoch, deprecated FROM engineering_datum WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (4 : Int)) "" "engineering_datum"
  let mut identified := t'2
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (1 : Int))) = true) then
    identified := ({ identified with publication_date := some (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) } : (Gen.iso19111.model.Identified α))
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (2 : Int))) = true) then
    identified := ({ identified with anchor := some (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))) } : (Gen.iso19111.model.Identified α))
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (3 : Int))) = true) then
    let t'3 ← Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (3 : Int))
    identified := ({ identified with anchor_epoch := some t'3 } : (Gen.iso19111.model.Identified α))
  return ({ identified := identified } : (Gen.iso19111.model.EngineeringDatum α))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_ellipsoid {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Ellipsoid α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "ellipsoid" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT ellipsoid.name, ellipsoid.semi_major_axis, ellipsoid.uom_auth_name, ellipsoid.uom_code, ellipsoid.inv_flattening, ellipsoid.semi_minor_axis, celestial_body.name, ellipsoid.deprecated FROM ellipsoid JOIN celestial_body ON ellipsoid.celestial_body_auth_name = celestial_body.auth_name AND ellipsoid.celestial_body_code = celestial_body.code WHERE ellipsoid.auth_name = ? AND ellipsoid.code = ?" code)
  let row := t'1
  let t'2 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.wrap (α := α)) "ellipsoid" self.authority code ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (1 : Int)))
  let major := t'2
  let t'3 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.wrap (α := α)) "ellipsoid" self.authority code ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int))))
  let unit := t'3
  let mut t'4 : (Option α) := default
  if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (4 : Int))) = true then
    t'4 := none
  else
    let t'5 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.wrap (α := α)) "ellipsoid" self.authority code ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (4 : Int)))
    t'4 := some t'5
  let inverse := t'4
  let mut t'6 : (Option (Gen.iso19111.model.Measure α)) := default
  if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (5 : Int))) = true then
    t'6 := none
  else
    let t'7 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.wrap (α := α)) "ellipsoid" self.authority code ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (5 : Int)))
    let value := t'7
    t'6 := some ({ value := value, unit := unit } : (Gen.iso19111.model.Measure α))
  let minor := t'6
  let t'8 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (7 : Int)) "" "ellipsoid"
  return ({ identified := t'8, semi_major := ({ value := major, unit := unit } : (Gen.iso19111.model.Measure α)), inverse_flattening := inverse, semi_minor := minor, body := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int)) } : (Gen.iso19111.model.Ellipsoid α))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_prime_meridian {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.PrimeMeridian α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "prime meridian" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, longitude, uom_auth_name, uom_code, deprecated FROM prime_meridian WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  let t'2 ← (Gen.iso19111.factory.normalize_measure (α := α)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))
  let (value, unit_code) := t'2
  let t'3 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.wrap (α := α)) "prime meridian" self.authority code ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))) unit_code)
  let unit := t'3
  let t'4 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (4 : Int)) "" "prime_meridian"
  return ({ identified := t'4, longitude := ({ value := value, unit := unit } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.PrimeMeridian α))

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.iso19111.factory.AuthorityFactory.create_datum.Cycle (α : Type) [Num α] where
  iso19111_factory_AuthorityFactory_create_datum : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Datum α))
  iso19111_factory_AuthorityFactory_create_geodetic_datum : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticReferenceFrame α))
  iso19111_factory_AuthorityFactory_create_vertical_datum : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.VerticalReferenceFrame α))
  iso19111_factory_AuthorityFactory_ensemble_members : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (sql : String) (code : String), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Datum α)))
  iso19111_factory_AuthorityFactory_geodetic_datum : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (handling : Gen.iso19111.factory.EnsembleHandling), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.DatumOrEnsemble α))
  iso19111_factory_AuthorityFactory_vertical_datum : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (handling : Gen.iso19111.factory.EnsembleHandling), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.VerticalOrEnsemble α))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_datum.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.AuthorityFactory.create_datum.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Datum α)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db "SELECT 'geodetic_datum' FROM geodetic_datum WHERE auth_name = ? AND code = ? UNION ALL SELECT 'vertical_datum' FROM vertical_datum WHERE auth_name = ? AND code = ? UNION ALL SELECT 'engineering_datum' FROM engineering_datum WHERE auth_name = ? AND code = ?" #[self.authority, code, self.authority, code, self.authority, code]
  let rows := t'1
  let some row := Rs.getO rows 0
    | throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "datum" self.authority code)
  match Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)) with
  | "geodetic_datum" =>
    let t'3 ← (rec' ()).iso19111_factory_AuthorityFactory_create_geodetic_datum self code
    return Gen.iso19111.model.Datum.Geodetic t'3
  | "vertical_datum" =>
    let t'5 ← (rec' ()).iso19111_factory_AuthorityFactory_create_vertical_datum self code
    return Gen.iso19111.model.Datum.Vertical t'5
  | _ =>
    let t'7 ← Gen.iso19111.factory.AuthorityFactory.create_engineering_datum (α := α) self code
    return Gen.iso19111.model.Datum.Engineering t'7

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.AuthorityFactory.create_datum.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticReferenceFrame α)) := do
  let t'1 ← (rec' ()).iso19111_factory_AuthorityFactory_geodetic_datum self code Gen.iso19111.factory.EnsembleHandling.AsDatum
  match t'1 with
  | Gen.iso19111.factory.DatumOrEnsemble.Datum datum =>
    return datum
  | Gen.iso19111.factory.DatumOrEnsemble.Ensemble _ =>
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "geodetic datum" self.authority code "ensemble was not turned into a datum")

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_vertical_datum.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.AuthorityFactory.create_datum.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.VerticalReferenceFrame α)) := do
  let t'1 ← (rec' ()).iso19111_factory_AuthorityFactory_vertical_datum self code Gen.iso19111.factory.EnsembleHandling.AsDatum
  match t'1 with
  | Gen.iso19111.factory.VerticalOrEnsemble.Datum datum =>
    return datum
  | Gen.iso19111.factory.VerticalOrEnsemble.Ensemble _ =>
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "vertical datum" self.authority code "ensemble was not turned into a datum")

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.ensemble_members.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.AuthorityFactory.create_datum.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (sql : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Datum α))) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql #[self.authority, code]
  let rows := t'1
  let mut members : (Array (Gen.iso19111.model.Datum α)) := #[]
  for row in rows do
    let t'2 ← (rec' ()).iso19111_factory_AuthorityFactory_create_datum (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))
    members := members.push t'2
  return members

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.geodetic_datum.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.AuthorityFactory.create_datum.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (handling : Gen.iso19111.factory.EnsembleHandling) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.DatumOrEnsemble α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "geodetic datum" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, ellipsoid_auth_name, ellipsoid_code, prime_meridian_auth_name, prime_meridian_code, publication_date, frame_reference_epoch, ensemble_accuracy, anchor, anchor_epoch, deprecated, CAST(ensemble_accuracy AS TEXT) FROM geodetic_datum WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  let mut name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))
  if handling = Gen.iso19111.factory.EnsembleHandling.AsDatum then
    match (Gen.iso19111.model.ensemble_name_as_datum (α := α)) name with
    | some renamed =>
      name := renamed
    | _ =>
      pure ()
  if (handling = Gen.iso19111.factory.EnsembleHandling.Keep) ∧ (¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (7 : Int))) = true)) then
    let t'2 ← (rec' ()).iso19111_factory_AuthorityFactory_ensemble_members self "SELECT member_auth_name, member_code FROM geodetic_datum_ensemble_member WHERE ensemble_auth_name = ? AND ensemble_code = ? ORDER BY sequence" code
    let members := t'2
    let t'3 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code name (Rs.idx row (10 : Int)) "" "geodetic_datum"
    let identified := t'3
    let t'4 ← Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (7 : Int))
    return Gen.iso19111.factory.DatumOrEnsemble.Ensemble ({ identified := identified, members := members, accuracy := t'4, accuracy_text := some (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (11 : Int))) } : (Gen.iso19111.model.DatumEnsemble α))
  let t'5 ← Gen.iso19111.factory.AuthorityFactory.create_ellipsoid (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))
  let ellipsoid := t'5
  let t'6 ← Gen.iso19111.factory.AuthorityFactory.create_prime_meridian (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))
  let prime_meridian := t'6
  let t'7 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code name (Rs.idx row (10 : Int)) "" "geodetic_datum"
  let mut identified := t'7
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (5 : Int))) = true) then
    identified := ({ identified with publication_date := some (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int))) } : (Gen.iso19111.model.Identified α))
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (8 : Int))) = true) then
    identified := ({ identified with anchor := some (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (8 : Int))) } : (Gen.iso19111.model.Identified α))
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (9 : Int))) = true) then
    let t'8 ← Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (9 : Int))
    identified := ({ identified with anchor_epoch := some t'8 } : (Gen.iso19111.model.Identified α))
  let mut t'9 : (Option α) := default
  if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (6 : Int))) = true then
    t'9 := none
  else
    let t'10 ← Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (6 : Int))
    t'9 := some t'10
  let frame_epoch := t'9
  return Gen.iso19111.factory.DatumOrEnsemble.Datum ({ identified := identified, ellipsoid := ellipsoid, prime_meridian := prime_meridian, frame_epoch := frame_epoch, deformation_model := none } : (Gen.iso19111.model.GeodeticReferenceFrame α))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.vertical_datum.once {α : Type} [Num α] (rec' : Unit → Gen.iso19111.factory.AuthorityFactory.create_datum.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (handling : Gen.iso19111.factory.EnsembleHandling) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.VerticalOrEnsemble α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "vertical datum" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, publication_date, frame_reference_epoch, ensemble_accuracy, anchor, anchor_epoch, deprecated, CAST(ensemble_accuracy AS TEXT) FROM vertical_datum WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  if (handling = Gen.iso19111.factory.EnsembleHandling.Keep) ∧ (¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (3 : Int))) = true)) then
    let t'2 ← (rec' ()).iso19111_factory_AuthorityFactory_ensemble_members self "SELECT member_auth_name, member_code FROM vertical_datum_ensemble_member WHERE ensemble_auth_name = ? AND ensemble_code = ? ORDER BY sequence" code
    let members := t'2
    let t'3 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (6 : Int)) "" "vertical_datum"
    let t'4 ← Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (3 : Int))
    return Gen.iso19111.factory.VerticalOrEnsemble.Ensemble ({ identified := t'3, members := members, accuracy := t'4, accuracy_text := some (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (7 : Int))) } : (Gen.iso19111.model.DatumEnsemble α))
  let t'5 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (6 : Int)) "" "vertical_datum"
  let mut identified := t'5
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (1 : Int))) = true) then
    identified := ({ identified with publication_date := some (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) } : (Gen.iso19111.model.Identified α))
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (4 : Int))) = true) then
    identified := ({ identified with anchor := some (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int))) } : (Gen.iso19111.model.Identified α))
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (5 : Int))) = true) then
    let t'6 ← Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (5 : Int))
    identified := ({ identified with anchor_epoch := some t'6 } : (Gen.iso19111.model.Identified α))
  let wkt1_type := if (self.authority = "ESRI") ∧ ((Rs.startsWith code (Rs.pStr "from_geogdatum_")) = true) then "2002" else "2005"
  let mut t'7 : (Option α) := default
  if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (2 : Int))) = true then
    t'7 := none
  else
    let t'8 ← Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (2 : Int))
    t'7 := some t'8
  return Gen.iso19111.factory.VerticalOrEnsemble.Datum ({ realization_method := none, identified := identified, wkt1_type := wkt1_type, frame_epoch := t'7, deformation_model := none } : (Gen.iso19111.model.VerticalReferenceFrame α))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_datum.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.iso19111.factory.AuthorityFactory.create_datum.Cycle α :=
  match n with
  | 0 => fun _ => {
      iso19111_factory_AuthorityFactory_create_datum := fun self code => default
      iso19111_factory_AuthorityFactory_create_geodetic_datum := fun self code => default
      iso19111_factory_AuthorityFactory_create_vertical_datum := fun self code => default
      iso19111_factory_AuthorityFactory_ensemble_members := fun self sql code => default
      iso19111_factory_AuthorityFactory_geodetic_datum := fun self code handling => default
      iso19111_factory_AuthorityFactory_vertical_datum := fun self code handling => default
    }
  | n + 1 => fun _ => {
      iso19111_factory_AuthorityFactory_create_datum := fun self code => Gen.iso19111.factory.AuthorityFactory.create_datum.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_datum.deep (α := α) n) self code
      iso19111_factory_AuthorityFactory_create_geodetic_datum := fun self code => Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_datum.deep (α := α) n) self code
      iso19111_factory_AuthorityFactory_create_vertical_datum := fun self code => Gen.iso19111.factory.AuthorityFactory.create_vertical_datum.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_datum.deep (α := α) n) self code
      iso19111_factory_AuthorityFactory_ensemble_members := fun self sql code => Gen.iso19111.factory.AuthorityFactory.ensemble_members.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_datum.deep (α := α) n) self sql code
      iso19111_factory_AuthorityFactory_geodetic_datum := fun self code handling => Gen.iso19111.factory.AuthorityFactory.geodetic_datum.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_datum.deep (α := α) n) self code handling
      iso19111_factory_AuthorityFactory_vertical_datum := fun self code handling => Gen.iso19111.factory.AuthorityFactory.vertical_datum.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_datum.deep (α := α) n) self code handling
    }

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_datum {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Datum α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_datum.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_datum.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticReferenceFrame α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_datum.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_vertical_datum {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.VerticalReferenceFrame α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_vertical_datum.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_datum.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.ensemble_members {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (sql : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Datum α))) :=
  Gen.iso19111.factory.AuthorityFactory.ensemble_members.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_datum.deep (α := α) Rs.loopFuel) self sql code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.geodetic_datum {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (handling : Gen.iso19111.factory.EnsembleHandling) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.DatumOrEnsemble α)) :=
  Gen.iso19111.factory.AuthorityFactory.geodetic_datum.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_datum.deep (α := α) Rs.loopFuel) self code handling

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.vertical_datum {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (handling : Gen.iso19111.factory.EnsembleHandling) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.VerticalOrEnsemble α)) :=
  Gen.iso19111.factory.AuthorityFactory.vertical_datum.once (α := α) (Gen.iso19111.factory.AuthorityFactory.create_datum.deep (α := α) Rs.loopFuel) self code handling

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_vertical_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.VerticalCRS α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "vertical CRS" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, coordinate_system_auth_name, coordinate_system_code, datum_auth_name, datum_code, deprecated FROM vertical_crs WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_system (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))
  let cs := t'2
  let Gen.iso19111.model.CoordinateSystem.Vertical coordinate_system := cs
    | throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "vertical CRS" self.authority code "the coordinate system is not vertical")
  let mut t'3 : ((Option (Gen.iso19111.model.VerticalReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α))) := default
  let t'4 ← Gen.iso19111.factory.AuthorityFactory.vertical_datum (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int))) Gen.iso19111.factory.EnsembleHandling.Keep
  match t'4 with
  | Gen.iso19111.factory.VerticalOrEnsemble.Datum datum =>
    t'3 := (some datum, none)
  | Gen.iso19111.factory.VerticalOrEnsemble.Ensemble ensemble =>
    t'3 := (none, some ensemble)
  let (datum, ensemble) := t'3
  let t'5 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (5 : Int)) "" "vertical_crs"
  return ({ identified := t'5, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system, geoid_models := #[] } : (Gen.iso19111.model.VerticalCRS α))

structure Gen.iso19111.factory.SearchScope (α : Type) where
  db : (Gen.iso19111.factory.DatabaseContext α)
  outermost : Bool
deriving Inhabited

@[nospecialize] def Gen.iso19111.factory.SearchScope.lookups {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.iso19111.factory.SearchScope α) := Id.run do
  return ({ db := db, outermost := false } : (Gen.iso19111.factory.SearchScope α))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.grid_parameter {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (auth : String) (code : String) (name : String) (grid : String) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Parameter α)) := do
  let mut t'1 : String := default
  if grids = Gen.iso19111.factory.AlternativeGridNames.Proj then
    let t'2 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db "SELECT proj_grid_name FROM grid_alternatives WHERE original_grid_name = ?" #[grid]
    let rows := t'2
    t'1 := (rows.findSome? (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (let name'3 := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)); if name'3.isEmpty = true then none else (some name'3)))).getD grid
  else
    t'1 := grid
  let filename := t'1
  return ({ name := name, code_space := auth, code := code, value := Gen.iso19111.model.ParameterValue.Filename filename } : (Gen.iso19111.model.Parameter α))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.parameter_block {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (row : (Array (Gen.iso19111.factory.Cell α))) (start : Int) (count : Int) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Parameter α))) := do
  let mut parameters : (Array (Gen.iso19111.model.Parameter α)) := #[]
  for index in Rs.rangeI (0 : Int) count do
    let base := start + (index * (6 : Int))
    if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row base)) = true then
      break
    let t'1 ← (Gen.iso19111.factory.normalize_measure (α := α)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (base + (5 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (base + (3 : Int))))
    let (value, unit_code) := t'1
    let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (base + (4 : Int))))) unit_code
    let unit := t'2
    parameters := parameters.push ({ name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (base + (2 : Int))), code_space := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row base), code := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (base + (1 : Int))), value := Gen.iso19111.model.ParameterValue.Measure ({ value := value, unit := unit } : (Gen.iso19111.model.Measure α)) } : (Gen.iso19111.model.Parameter α))
  return parameters

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.name_rows {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (keys : (Array String)) (name : String) (mode : Gen.iso19111.factory.NameMatch) (limit : Int) (deprecated : Gen.iso19111.factory.DeprecatedFilter) : (Except Gen.iso19111.model.FactoryError (Array Gen.iso19111.factory.NameRow)) := do
  let mut sql := "SELECT table_name, auth_name, code, name, deprecated, is_alias FROM ("
  let mut params : (Array String) := #[]
  for (index, key) in keys.mapIdx fun k x => ((k : Int), x) do
    let (table, filter) := (Rs.splitOnce key (Rs.pChar ':')).getD (key, "")
    if index > (0 : Int) then
      sql := sql ++ "UNION "
    sql := sql ++ ("SELECT '" ++ key ++ "' AS table_name, auth_name, code, name, deprecated, 0 AS is_alias FROM \"" ++ table ++ "\" WHERE 1 = 1 " ++ ((Gen.iso19111.factory.name_filter_sql (α := α)) "" filter))
    if deprecated = Gen.iso19111.factory.DeprecatedFilter.Only then
      sql := sql ++ "AND deprecated = 1 "
    if mode = Gen.iso19111.factory.NameMatch.Exact then
      sql := sql ++ "AND name = ? COLLATE NOCASE "
      params := params.push name
    if ((Gen.iso19111.factory.authority_restricts (α := α)) self.authority) = true then
      sql := sql ++ "AND auth_name = ? "
      params := params.push self.authority
    sql := sql ++ ("UNION SELECT '" ++ key ++ "' AS table_name, ov.auth_name, ov.code, a.alt_name AS name, ov.deprecated, 1 AS is_alias FROM \"" ++ table ++ "\" ov JOIN alias_name a ON ov.auth_name = a.auth_name AND ov.code = a.code WHERE a.source != 'EPSG_OLD' AND a.table_name = '" ++ table ++ "' " ++ ((Gen.iso19111.factory.name_filter_sql (α := α)) "ov." filter))
    if deprecated = Gen.iso19111.factory.DeprecatedFilter.Only then
      sql := sql ++ "AND ov.deprecated = 1 "
    if mode = Gen.iso19111.factory.NameMatch.Exact then
      sql := sql ++ "AND a.alt_name = ? COLLATE NOCASE "
      params := params.push name
    if ((Gen.iso19111.factory.authority_restricts (α := α)) self.authority) = true then
      sql := sql ++ "AND ov.auth_name = ? "
      params := params.push self.authority
  sql := sql ++ ") ORDER BY deprecated, is_alias, length(name), name"
  if (limit > (0 : Int)) ∧ (mode = Gen.iso19111.factory.NameMatch.Exact) then
    sql := sql ++ (" LIMIT " ++ (toString limit))
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql params
  let rows := t'1
  return rows.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => ({ table := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), authority := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)), code := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)), matched_name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)), deprecated := decide ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int))) = "1") } : Gen.iso19111.factory.NameRow))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_datum_ensemble {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DatumEnsemble α)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db "SELECT 'geodetic_datum' FROM geodetic_datum WHERE auth_name = ? AND code = ? AND ensemble_accuracy IS NOT NULL UNION ALL SELECT 'vertical_datum' FROM vertical_datum WHERE auth_name = ? AND code = ? AND ensemble_accuracy IS NOT NULL" #[self.authority, code, self.authority, code]
  let rows := t'1
  let some row := Rs.getO rows 0
    | throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "datum ensemble" self.authority code)
  match Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)) with
  | "geodetic_datum" =>
    let t'3 ← Gen.iso19111.factory.AuthorityFactory.geodetic_datum (α := α) self code Gen.iso19111.factory.EnsembleHandling.Keep
    match t'3 with
    | Gen.iso19111.factory.DatumOrEnsemble.Ensemble ensemble =>
      return ensemble
    | Gen.iso19111.factory.DatumOrEnsemble.Datum _ =>
      throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "datum ensemble" self.authority code)
  | _ =>
    let t'5 ← Gen.iso19111.factory.AuthorityFactory.vertical_datum (α := α) self code Gen.iso19111.factory.EnsembleHandling.Keep
    match t'5 with
    | Gen.iso19111.factory.VerticalOrEnsemble.Ensemble ensemble =>
      return ensemble
    | Gen.iso19111.factory.VerticalOrEnsemble.Datum _ =>
      throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "datum ensemble" self.authority code)

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.official_from_alias {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (alias : String) (table : String) (source : String) : (Option (String × String × String)) := do
  let mut sql := (Gen.projdb.OBJECTS_OF_ALIAS (α := α) : String)
  let mut params := #[alias]
  if ¬ (table.isEmpty = true) then
    sql := sql ++ " AND table_name = ?"
    params := params.push table
  if source = "ESRI" then
    sql := sql ++ " AND source IN ('ESRI', 'ESRI_OLD')"
  else
    if ¬ (source.isEmpty = true) then
      sql := sql ++ " AND source = ?"
      params := params.push source
  let .ok rows := Gen.iso19111.factory.DatabaseContext.query (α := α) self sql params
    | return (← none)
  if rows.isEmpty = true then
    return (← none)
  let mut union : String := ""
  let mut union_params : (Array String) := #[]
  for (index, row) in rows.mapIdx fun k x => ((k : Int), x) do
    if index > (0 : Int) then
      union := union ++ " UNION ALL "
    let table_name := Rs.replace (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.pChar '"') "\"\""
    union := union ++ ("SELECT name, ? AS table_name, auth_name, code, deprecated FROM \"" ++ table_name ++ "\" WHERE auth_name = ? AND code = ?")
    union_params := union_params.push (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))
    union_params := union_params.push (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))
    union_params := union_params.push (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))
  let sql'1 := "SELECT name, table_name, auth_name, code FROM (" ++ union ++ ") x ORDER BY deprecated LIMIT 1"
  let .ok found := Gen.iso19111.factory.DatabaseContext.query (α := α) self sql'1 union_params
    | return (← none)
  let t'2 ← Rs.getO found 0
  let row := t'2
  some (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)))

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.versioned_authority {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) (version : String) : (Option String) := do
  let t'1 ← (Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT versioned_auth_name FROM versioned_auth_name_mapping WHERE auth_name = ? AND version = ?" #[authority, version]).toOption
  let rows := t'1
  Option.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.getO rows 0)

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.ensemble_by_name {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) (table : String) : (Option (String × String)) := Id.run do
  let sql := "SELECT auth_name, code FROM \"" ++ table ++ "\" WHERE name = ? AND ensemble_accuracy IS NOT NULL ORDER BY deprecated LIMIT 1"
  let .ok rows := Gen.iso19111.factory.DatabaseContext.query (α := α) self sql #[name]
    | return none
  return Option.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))) (Rs.getO rows 0)

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.ellipsoid_bodies_named {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) : (Array (String × α)) := Id.run do
  let like_space := name ++ " %"
  let like_paren := name ++ " (%"
  let .ok rows := Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT celestial_body.name, ellipsoid.semi_major_axis FROM ellipsoid JOIN celestial_body ON ellipsoid.celestial_body_auth_name = celestial_body.auth_name AND ellipsoid.celestial_body_code = celestial_body.code WHERE ellipsoid.name = ? OR ellipsoid.name LIKE ? OR ellipsoid.name LIKE ? ORDER BY CASE WHEN ellipsoid.name = ? THEN 0 ELSE 1 END, ellipsoid.deprecated" #[name, like_space, like_paren, name]
    | return #[]
  return rows.filterMap (fun (row : (Array (Gen.iso19111.factory.Cell α))) => Option.map (fun (axis : α) => (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), axis)) (Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (1 : Int))).toOption)

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.identify_body_from_semi_major_axis {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (semi_major_axis : α) (tolerance : α) : (Except Gen.iso19111.model.FactoryError String) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db "SELECT DISTINCT name, (ABS(semi_major_axis - ?) / semi_major_axis) AS rel_error FROM celestial_body WHERE rel_error <= ? ORDER BY rel_error, name" #[Num.disp semi_major_axis, Num.disp tolerance]
  let rows := t'1
  if rows.isEmpty = true then
    throw (Gen.iso19111.model.FactoryError.Invalid "no celestial body matches")
  if (Int.ofNat rows.size) > (1 : Int) then
    let first := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx (Rs.idx rows (0 : Int)) (1 : Int))
    let second := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx (Rs.idx rows (1 : Int)) (1 : Int))
    if (¬ ((first = "0") ∧ (second ≠ "0"))) ∧ ((rows.any (fun (row : (Array (Gen.iso19111.factory.Cell α))) => decide ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) ≠ (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx (Rs.idx rows (0 : Int)) (0 : Int)))))) = true) then
      throw (Gen.iso19111.model.FactoryError.Invalid "more than one celestial body matches")
  return Gen.iso19111.factory.Cell.text (α := α) (Rs.idx (Rs.idx rows (0 : Int)) (0 : Int))

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.geodetic_datum_by_folded_name {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) : (Option (String × String × String)) := do
  let t'1 ← (Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT g.name, g.auth_name, g.code, a.alt_name, IFNULL(a.source, ''), g.deprecated FROM alias_name a JOIN geodetic_datum g ON g.auth_name = a.auth_name AND g.code = a.code WHERE a.table_name = 'geodetic_datum'" #[]).toOption
  let rows := t'1
  let mut matches' := (rows.filter (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (let source := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)); let official := (Gen.iso19111.equiv.equivalent_name (α := α)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) name; let alias := (decide (source ≠ "EPSG_OLD")) && ((Gen.iso19111.equiv.equivalent_name (α := α)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int))) name); official || alias))).map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (decide ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int))) ≠ "0"), decide ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) ≠ "EPSG"), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))))
  matches' := Rs.sortBy (fun (left : (Bool × Bool × String × String × String)) (right : (Bool × Bool × String × String × String)) => Ordering.then (Rs.cmpB left.1 right.1) (Rs.cmpB left.2.1 right.2.1)) matches'
  Option.map (fun ((_, _, official, auth, code) : (Bool × Bool × String × String × String)) => (official, auth, code)) (Rs.getO matches' 0)

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.geodetic_datum_equivalent {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) : (Option (String × String × String)) := Id.run do
  let key := (Gen.iso19111.factory.canonical_datum_key (α := α)) name
  if key.isEmpty = true then
    return none
  let by_name := Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT name, auth_name, code FROM geodetic_datum WHERE REPLACE(REPLACE(LOWER(name), '_', ''), ' ', '') = ? ORDER BY deprecated, CASE WHEN auth_name = 'EPSG' THEN 0 ELSE 1 END LIMIT 1" #[key]
  match by_name with
  | .ok rows =>
    match Rs.getO rows 0 with
    | some row =>
      return some (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))
    | _ =>
      pure ()
  | _ =>
    pure ()
  let ensemble_key := key ++ "ensemble"
  let ensemble := Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT name, auth_name, code FROM geodetic_datum WHERE REPLACE(REPLACE(LOWER(name), '_', ''), ' ', '') = ? ORDER BY deprecated LIMIT 1" #[ensemble_key]
  match ensemble with
  | .ok rows =>
    match Rs.getO rows 0 with
    | some row =>
      let name'7 := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))
      match Rs.stripSuffix name'7 (Rs.pStr " ensemble") with
      | some stripped =>
        return some (stripped, Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))
      | _ =>
        pure ()
    | _ =>
      pure ()
  | _ =>
    pure ()
  let by_alias := Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT g.name, g.auth_name, g.code FROM alias_name a JOIN geodetic_datum g ON g.auth_name = a.auth_name AND g.code = a.code WHERE a.table_name = 'geodetic_datum' AND REPLACE(REPLACE(LOWER(a.alt_name), '_', ''), ' ', '') = ? ORDER BY g.deprecated LIMIT 1" #[key]
  match by_alias with
  | .ok rows =>
    match Rs.getO rows 0 with
    | some row =>
      return some (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))
    | _ =>
      pure ()
  | _ =>
    pure ()
  return Gen.iso19111.factory.DatabaseContext.geodetic_datum_by_folded_name (α := α) self name

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.known_geodetic_datum_name {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) : Bool := Id.run do
  let .ok rows := Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT 1 FROM geodetic_datum WHERE name = ? LIMIT 1" #[name]
    | return false
  return !rows.isEmpty

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.lock {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.outside.Connection α) :=
  Gen.outside.embedded (α := α)

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.towgs84_methods {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (params : (Array α)) : (Except Gen.iso19111.model.FactoryError (Array String)) := do
  let guard := Gen.iso19111.factory.DatabaseContext.lock (α := α) self
  let t'1 ← Except.mapError (fun (error : Gen.outside.SqlError) => Gen.iso19111.model.FactoryError.Sql (Gen.outside.SqlError.to_string (α := α) error)) (Gen.outside.Connection.prepare_cached (α := α) guard "SELECT DISTINCT CAST(method_code AS TEXT) FROM helmert_transformation_table WHERE abs(tx - ?) <= 1e-8 * abs(tx) AND abs(ty - ?) <= 1e-8 * abs(ty) AND abs(tz - ?) <= 1e-8 * abs(tz) AND abs(rx - ?) <= 1e-8 * abs(rx) AND abs(ry - ?) <= 1e-8 * abs(ry) AND abs(rz - ?) <= 1e-8 * abs(rz) AND abs(scale_difference - ?) <= 1e-8 * abs(scale_difference) AND method_auth_name = 'EPSG' AND method_code IN (9606, 9607) AND translation_uom_auth_name = 'EPSG' AND translation_uom_code = 9001 AND rotation_uom_auth_name = 'EPSG' AND rotation_uom_code = 9104 AND scale_difference_uom_auth_name = 'EPSG' AND scale_difference_uom_code = 9202 AND deprecated = 0")
  let mut statement := t'1
  let t'2 ← Except.mapError (fun (error : Gen.outside.SqlError) => Gen.iso19111.model.FactoryError.Sql (Gen.outside.SqlError.to_string (α := α) error)) (Gen.outside.Statement.query_map (α := α) statement (params.map fun x => (Gen.outside.ValueRef.Real x)) (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text (α := α) row (0 : Int)) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError String))))
  let rows := t'2
  Except.mapError (fun (error : Gen.outside.SqlError) => Gen.iso19111.model.FactoryError.Sql (Gen.outside.SqlError.to_string (α := α) error)) (Rs.sequence rows)

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.to_wgs84_autocorrect_wrong_values {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (params : (Array α)) : (Except Gen.iso19111.model.FactoryError (Bool × (Array α))) := do
  let mut params := params
  if ((Rs.slice params (3 : Int) (6 : Int)).all (fun (rotation : α) => decide (Num.eq rotation (0.0 : α)))) = true then
    return (false, params)
  let t'1 ← Gen.iso19111.factory.DatabaseContext.towgs84_methods (α := α) self params
  let methods := t'1
  if (¬ ((methods.any (fun (code : String) => decide (code = "9607"))) = true)) ∨ ((methods.any (fun (code : String) => decide (code = "9606"))) = true) then
    return (false, params)
  let mut reversed := params
  for t'3 in Rs.rangeI 0 (Int.ofNat (Rs.slice reversed (3 : Int) (6 : Int)).size) do
    let t'6 := t'3
    reversed := Rs.blit reversed (3 : Int) (Rs.setIdx (Rs.slice reversed (3 : Int) (6 : Int)) t'6 (-(Rs.idx (Rs.slice reversed (3 : Int) (6 : Int)) t'6)))
  let t'7 ← Gen.iso19111.factory.DatabaseContext.towgs84_methods (α := α) self reversed
  if ¬ (t'7.isEmpty = true) then
    return (false, params)
  params := Rs.blit params (3 : Int) (Rs.slice reversed (3 : Int) (6 : Int))
  return (true, params)

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.get_aliases {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) (code : String) (official_name : String) (table : String) (source : String) : (Array String) := Id.run do
  let genuine := (Gen.iso19111.factory.genuine_table (α := α)) table
  let mut t'1 : (String × String) := default
  if (authority.isEmpty = true) ∨ (code.isEmpty = true) then
    let mut sql := "SELECT auth_name, code FROM \"" ++ genuine ++ "\" WHERE name = ?"
    if (table = "geodetic_crs") ∨ (table = "geographic_2D_crs") then
      sql := sql ++ " AND type = 'geographic 2D'"
    else
      if table = "geographic_3D_crs" then
        sql := sql ++ " AND type = 'geographic 3D'"
    sql := sql ++ " ORDER BY deprecated"
    let .ok rows := Gen.iso19111.factory.DatabaseContext.query (α := α) self sql #[official_name]
      | return #[]
    let mut rows := rows
    if rows.isEmpty = true then
      let .ok alias_rows := Gen.iso19111.factory.DatabaseContext.query (α := α) self (Gen.projdb.OFFICIAL_ALIAS (α := α) : String) #[official_name, genuine]
        | return #[]
      if (Int.ofNat alias_rows.size) ≠ (1 : Int) then
        return #[]
      rows := alias_rows
    let some row := Rs.getO rows 0
      | return #[]
    t'1 := (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))
  else
    t'1 := (authority, code)
  let (authority'2, code'3) := t'1
  let mut sql := "SELECT alt_name FROM alias_name WHERE table_name = ? AND auth_name = ? AND code = ?"
  let mut params := #[genuine, authority'2, code'3]
  if source = "not EPSG_OLD" then
    sql := sql ++ " AND source != 'EPSG_OLD'"
  else
    if ¬ (source.isEmpty = true) then
      sql := sql ++ " AND source = ?"
      params := params.push source
  return (Except.map (fun (rows : (Array (Array (Gen.iso19111.factory.Cell α)))) => rows.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))) (Gen.iso19111.factory.DatabaseContext.query (α := α) self sql params)).toOption.getD default

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.object_name {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (table : String) (authority : String) (code : String) : String := Id.run do
  let table'1 := (Gen.iso19111.factory.genuine_table (α := α)) table
  let .ok rows := Gen.iso19111.factory.DatabaseContext.query (α := α) self ("SELECT name FROM \"" ++ table'1 ++ "\" WHERE auth_name = ? AND code = ?") #[authority, code]
    | return ""
  return (Option.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.getO rows 0)).getD default

structure Gen.iso19111.factory.CoordinateOperationContext (α : Type) where
  db : (Gen.iso19111.factory.DatabaseContext α)
  authority : String
  intermediates : (Array (String × String))
  intermediate_use : Gen.iso19111.factory.IntermediateCrsUse
  area_of_interest : (Option (Gen.iso19111.model.ObjectDomain α))
  spatial_criterion : Gen.iso19111.factory.SpatialCriterion
  crs_extent_use : Gen.iso19111.factory.CrsExtentUse
  desired_accuracy : α
  ballpark : Gen.iso19111.factory.BallparkUse
  grid_availability : Gen.iso19111.factory.GridAvailabilityUse
  superseded : Gen.iso19111.factory.SupersededOperations
  registry : Gen.iso19111.factory.RegistryUse
  inherited_extents : (Option ((Option (Gen.iso19111.model.ObjectDomain α)) × (Option (Gen.iso19111.model.ObjectDomain α))))
  guards : Int
  grid_names : Gen.iso19111.factory.AlternativeGridNames
deriving Inhabited

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.create {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) : (Gen.iso19111.factory.CoordinateOperationContext α) :=
  ({ db := db, authority := (Gen.iso19111.factory.canonical_authority (α := α)) authority, intermediates := #[], intermediate_use := Gen.iso19111.factory.IntermediateCrsUse.Allow, area_of_interest := none, spatial_criterion := (default : Gen.iso19111.factory.SpatialCriterion), crs_extent_use := (default : Gen.iso19111.factory.CrsExtentUse), desired_accuracy := (0.0 : α), ballpark := Gen.iso19111.factory.BallparkUse.Allow, grid_availability := (default : Gen.iso19111.factory.GridAvailabilityUse), superseded := Gen.iso19111.factory.SupersededOperations.Discard, registry := (default : Gen.iso19111.factory.RegistryUse), inherited_extents := none, guards := (0 : Int), grid_names := Gen.iso19111.factory.AlternativeGridNames.Proj } : (Gen.iso19111.factory.CoordinateOperationContext α))

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.set_area_of_interest {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) (area : (Option (Gen.iso19111.model.ObjectDomain α))) : ((Gen.iso19111.factory.CoordinateOperationContext α) × (Gen.iso19111.factory.CoordinateOperationContext α)) := Id.run do
  let mut self := self
  self := ({ self with area_of_interest := area } : (Gen.iso19111.factory.CoordinateOperationContext α))
  return (self, self)

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.database {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Gen.iso19111.factory.DatabaseContext α) :=
  self.db

@[nospecialize] def Gen.iso19111.factory.operation_extent.once {α : Type} [Num α] (rec' : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)), (Option (Gen.iso19111.model.ObjectDomain α))) (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.ObjectDomain α)) := do
  let geographic_geocentric := match operation with | Gen.iso19111.model.CoordinateOperation.Transformation transformation => (if ((Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Transformation.method' (α := α) transformation)) = "9602") then true else (match operation with | _ => false)) | _ => (match operation with | _ => false)
  if ((match operation with | Gen.iso19111.model.CoordinateOperation.Conversion _ => true | _ => false) = true) ∨ (geographic_geocentric = true) then
    return (← some (Gen.iso19111.factory.world_extent (α := α)))
  match Rs.getO (Gen.iso19111.model.CoordinateOperation.domains (α := α) operation) 0 with
  | some domain =>
    return (← some ((Gen.iso19111.factory.extent_of (α := α)) domain))
  | _ =>
    pure ()
  let Gen.iso19111.model.CoordinateOperation.Concatenated concatenated := operation
    | return (← none)
  let mut extent : (Option (Gen.iso19111.model.ObjectDomain α)) := none
  for step in concatenated.steps do
    let some part := (rec') step.operation
      | continue
    let mut t'4 : (Gen.iso19111.model.ObjectDomain α) := default
    match extent with
    | none =>
      t'4 := part
    | some sofar =>
      let t'7 ← (Gen.iso19111.factory.intersect_extents (α := α)) sofar part
      t'4 := t'7
    extent := some t'4
  extent

@[nospecialize] def Gen.iso19111.factory.operation_extent.deep {α : Type} [Num α] (n : Nat) : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)), (Option (Gen.iso19111.model.ObjectDomain α)) :=
  match n with
  | 0 => fun operation => default
  | n + 1 => fun operation => Gen.iso19111.factory.operation_extent.once (α := α) (Gen.iso19111.factory.operation_extent.deep (α := α) n) operation

@[nospecialize] def Gen.iso19111.factory.operation_extent {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.ObjectDomain α)) :=
  Gen.iso19111.factory.operation_extent.once (α := α) (Gen.iso19111.factory.operation_extent.deep (α := α) Rs.loopFuel) operation

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.disallows_empty_intersection {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) : Bool :=
  !(match self.crs_extent_use with | Gen.iso19111.factory.CrsExtentUse.Ignore => true | _ => false)

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.has_guard {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) (guard : Int) : Bool :=
  decide ((Rs.bitAnd self.guards guard) ≠ (0 : Int))

@[nospecialize] def Gen.iso19111.factory.crs_extents_of {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : ((Option (Gen.iso19111.model.ObjectDomain α)) × (Option (Gen.iso19111.model.ObjectDomain α))) :=
  match (context.inherited_extents, context.crs_extent_use) with | (_, Gen.iso19111.factory.CrsExtentUse.Ignore) => (none, none) | (some (source_extent, target_extent), _) => (source_extent, target_extent) | _ => ((Gen.iso19111.factory.crs_extent (α := α)) source, (Gen.iso19111.factory.crs_extent (α := α)) target)

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.alternative_grid_names {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) : Gen.iso19111.factory.AlternativeGridNames :=
  self.grid_names

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.discards_missing_grids {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) : Bool :=
  match self.grid_availability with | Gen.iso19111.factory.GridAvailabilityUse.KnownAvailable | Gen.iso19111.factory.GridAvailabilityUse.DiscardIfMissing => true | _ => false

@[nospecialize] def Gen.iso19111.factory.candidate_authorities {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) (source : String) (target : String) : (Except Gen.iso19111.model.FactoryError (Array String)) := do
  let unrestricted := fun (name : String) => if name = "any" then "" else name
  if ¬ (authority.isEmpty = true) then
    return #[unrestricted authority]
  let lookups := #[("SELECT allowed_authorities FROM authority_to_authority_preference WHERE source_auth_name = ? AND target_auth_name = ?", #[source, target]), ("SELECT allowed_authorities FROM authority_to_authority_preference WHERE source_auth_name = ? AND target_auth_name = 'any'", #[source]), ("SELECT allowed_authorities FROM authority_to_authority_preference WHERE source_auth_name = 'any' AND target_auth_name = ?", #[target]), ("SELECT allowed_authorities FROM authority_to_authority_preference WHERE source_auth_name = 'any' AND target_auth_name = 'any'", #[])]
  for (sql, params) in lookups do
    let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) db sql params
    match Rs.getO t'1 0 with
    | some row =>
      return (Rs.split (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.pChar ',')).map unrestricted
    | _ =>
      pure ()
  return #[""]

@[nospecialize] def Gen.iso19111.factory.pivot_endpoints {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  let mut steps := steps
  let t'2 := (0 : Int)
  if 0 ≤ t'2 ∧ t'2 < Int.ofNat steps.size then
    let t'5 := t'2
    match (Gen.iso19111.bound_ops.operation_target (α := α)) (Rs.idx steps t'5) with
    | some first_target =>
      let t'7 := Gen.iso19111.bound_ops.set_endpoints_update_inverse (α := α) (Rs.idx steps t'5) source first_target
      steps := Rs.setIdx steps t'5 t'7
    | _ =>
      pure ()
  let t'9 := Int.ofNat steps.size - 1
  if 0 ≤ t'9 ∧ t'9 < Int.ofNat steps.size then
    let t'12 := t'9
    match (Gen.iso19111.bound_ops.operation_source (α := α)) (Rs.idx steps t'12) with
    | some last_source =>
      let t'14 := Gen.iso19111.bound_ops.set_endpoints_update_inverse (α := α) (Rs.idx steps t'12) last_source target
      steps := Rs.setIdx steps t'12 t'14
    | _ =>
      pure ()
  return steps

@[nospecialize] def Gen.iso19111.factory.SortExtents.new {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (source : (Option (Gen.iso19111.model.ObjectDomain α))) (target : (Option (Gen.iso19111.model.ObjectDomain α))) : (Gen.iso19111.factory.SortExtents α) :=
  (let area := match (context.area_of_interest, context.crs_extent_use) with | (some area, _) => some area | (none, Gen.iso19111.factory.CrsExtentUse.Intersection) => (match (source, target) with | (some left, some right) => (match (Gen.iso19111.model.ObjectDomain.bounding_box (α := α) left, Gen.iso19111.model.ObjectDomain.bounding_box (α := α) right) with | (some a, some b) => Option.map (Gen.iso19111.model.ObjectDomain.from_bounding_box (α := α)) (Gen.iso19111.model.BoundingBox.extent_intersection (α := α) a b) | _ => none) | _ => none) | (none, Gen.iso19111.factory.CrsExtentUse.Smallest) => (match (source, target) with | (some left, some right) => (if ((Gen.iso19111.factory.extent_pseudo_area (α := α)) left) < ((Gen.iso19111.factory.extent_pseudo_area (α := α)) right) then (some left) else (some right)) | (some extent, none) | (none, some extent) => some extent | (none, none) => none) | _ => none; ({ area := area, source := source, target := target } : (Gen.iso19111.factory.SortExtents α)))

@[nospecialize] def Gen.iso19111.factory.sort_extents {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.factory.SortExtents α) :=
  (let (source_extent, target_extent) := (Gen.iso19111.factory.crs_extents_of (α := α)) context source target; (Gen.iso19111.factory.SortExtents.new (α := α)) context source_extent target_extent)

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.uses_proj_grid_names {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) : Bool :=
  decide (self.grid_names = Gen.iso19111.factory.AlternativeGridNames.Proj)

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.proj_grid_alternative_format {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (original : String) : (Except Gen.iso19111.model.FactoryError (Option (String × String × Bool))) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT proj_grid_name, proj_grid_format, inverse_direction FROM grid_alternatives WHERE original_grid_name = ? AND proj_grid_name <> ''" #[original]
  let rows := t'1
  return Option.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)), decide ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))) = "1"))) (Rs.getO rows 0)

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.with_inherited_extents {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Gen.iso19111.factory.CoordinateOperationContext α) := Id.run do
  let mut context := self
  if context.inherited_extents.isNone = true then
    context := ({ context with inherited_extents := some ((Gen.iso19111.factory.crs_extent (α := α)) source, (Gen.iso19111.factory.crs_extent (α := α)) target) } : (Gen.iso19111.factory.CoordinateOperationContext α))
  return context

@[nospecialize] def Gen.iso19111.factory.pivot_authorities {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (source_authority : String) (target_authority : String) : (Except Gen.iso19111.model.FactoryError (Array String)) := do
  if ¬ (context.authority.isEmpty = true) then
    return #[]
  let t'1 ← (Gen.iso19111.factory.candidate_authorities (α := α)) context.db "" source_authority target_authority
  let list := t'1
  return if (Int.ofNat list.size) > (1 : Int) then list else #[]

@[nospecialize] def Gen.iso19111.factory.superseded_by_listed {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (listed : (Array (Gen.iso19111.factory.DatumTrfm α))) : (Except Gen.iso19111.model.FactoryError (Array (String × String × String))) := do
  let keys := (listed.map (Gen.iso19111.factory.DatumTrfm.key (α := α))).foldl (fun m x => Rs.setPut (some (fun (a b : (String × String × String)) => Ordering.then (Rs.cmpS a.1 b.1) (Ordering.then (Rs.cmpS a.2.1 b.2.1) (Rs.cmpS a.2.2 b.2.2)))) m x) #[]
  if keys.isEmpty = true then
    return #[]
  let codes := (keys.map (fun ((_, auth, code) : (String × String × String)) => (auth, code))).foldl (fun m x => Rs.setPut (some (fun (a b : (String × String)) => Ordering.then (Rs.cmpS a.1 b.1) (Rs.cmpS a.2 b.2))) m x) #[]
  let condition := Rs.join (Array.replicate (Int.toNat (Int.ofNat keys.size)) "(superseded_table_name = ? AND replacement_table_name = superseded_table_name AND superseded_auth_name = ? AND superseded_code = ?)") " OR "
  let sql := "SELECT superseded_table_name, superseded_auth_name, superseded_code, replacement_auth_name, replacement_code FROM supersession WHERE same_source_target_crs = 1 AND (" ++ condition ++ ")"
  let params := keys.flatMap (fun ((table, auth, code) : (String × String × String)) => #[table, auth, code])
  let mut superseded : (Array (String × String × String)) := #[]
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) db sql params
  for row in t'1 do
    if (codes.contains (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))) = true then
      let t'2 := !(superseded.contains (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))))
      superseded := Rs.setPut (some (fun (a b : (String × String × String)) => Ordering.then (Rs.cmpS a.1 b.1) (Ordering.then (Rs.cmpS a.2.1 b.2.1) (Rs.cmpS a.2.2 b.2.2)))) superseded (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))
  return superseded

@[nospecialize] def Gen.iso19111.factory.has_too_small_areas {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : Bool := Id.run do
  if (operations.isEmpty = true) ∨ ((Int.ofNat operations.size) ≥ (10 : Int)) then
    return false
  let pseudo_area := fun (extent : (Option (Gen.iso19111.model.ObjectDomain α))) => (Option.map (fun (e : (Gen.iso19111.model.ObjectDomain α)) => (Gen.iso19111.factory.extent_pseudo_area (α := α)) e) extent).getD (0.0 : α)
  let intersection := fun (left : (Gen.iso19111.model.ObjectDomain α)) (right : (Gen.iso19111.model.ObjectDomain α)) => (Gen.iso19111.factory.intersect_extents (α := α)) left right
  let area_of_interest := context.area_of_interest
  let (extent1, extent2) := (Gen.iso19111.factory.crs_extents_of (α := α)) context source target
  let target_area := match area_of_interest with | some area => (Gen.iso19111.factory.extent_pseudo_area (α := α)) area | _ => (match extent1 with | some first => (match extent2 with | some second => pseudo_area (intersection first second) | none => (Gen.iso19111.factory.extent_pseudo_area (α := α)) first) | _ => (Option.map (Gen.iso19111.factory.extent_pseudo_area (α := α)) extent2).getD (0.0 : α))
  if target_area ≤ (0.0 : α) then
    return false
  for operation in operations do
    let some extent_op := (Gen.iso19111.factory.operation_extent (α := α)) operation
      | continue
    let area := match area_of_interest with | some area => pseudo_area (intersection extent_op area) | _ => (match (extent1, extent2) with | (some first, some second) => (let x := intersection extent_op first; let y := intersection extent_op second; let both := match (x, y) with | (some x'1, some y'2) => pseudo_area (intersection x'1 y'2) | _ => (0.0 : α); ((pseudo_area x) + (pseudo_area y)) - both) | _ => (match extent1 with | some first => pseudo_area (intersection extent_op first) | _ => (match extent2 with | some second => pseudo_area (intersection extent_op second) | _ => (Gen.iso19111.factory.extent_pseudo_area (α := α)) extent_op)))
    if area > ((0.5 : α) * target_area) then
      return false
  return true

@[nospecialize] def Gen.iso19111.factory.projection_uses_source {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (projected : (Gen.iso19111.model.ProjectedCRS α)) (registry : Gen.iso19111.factory.RegistryUse) : Bool := Id.run do
  if ((Gen.iso19111.factory.same_authority (α := α)) source (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected)) = true then
    return true
  if registry ≠ Gen.iso19111.factory.RegistryUse.None then
    return false
  let (some geographic, Gen.iso19111.model.GeodeticCRS.Geographic base) := ((Gen.iso19111.factory.geographic_of (α := α)) source, Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected)
    | return false
  return (decide ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) base)).size))) && ((Gen.iso19111.equiv.same_geographic_base (α := α)) geographic base)

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.proj_grid_alternative {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (original : String) : (Except Gen.iso19111.model.FactoryError (Option (String × Bool))) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT proj_grid_name, inverse_direction FROM grid_alternatives WHERE original_grid_name = ? AND proj_grid_name <> ''" #[original]
  let rows := t'1
  return Option.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), decide ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) = "1"))) (Rs.getO rows 0)

@[nospecialize] def Gen.iso19111.factory.SearchScope.begin {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.iso19111.factory.SearchScope α) := Id.run do
  return ({ db := db, outermost := !(Gen.iso19111.shared.is_registered (α := α)) } : (Gen.iso19111.factory.SearchScope α))

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.proj_grid_name {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (original : String) : (Except Gen.iso19111.model.FactoryError (Option String)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.proj_grid_alternative (α := α) self original
  return Option.map (fun ((name, _) : (String × Bool)) => name) t'1

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_engineering_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.EngineeringCRS α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "engineering CRS" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, coordinate_system_auth_name, coordinate_system_code, datum_auth_name, datum_code, deprecated FROM engineering_crs WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_system (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))
  let coordinate_system := t'2
  let t'3 ← Gen.iso19111.factory.AuthorityFactory.create_engineering_datum (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))
  let datum := t'3
  let t'4 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (5 : Int)) "" "engineering_crs"
  return ({ identified := t'4, datum := datum, coordinate_system := coordinate_system } : (Gen.iso19111.model.EngineeringCRS α))

@[nospecialize] def Gen.iso19111.factory.ogc_temporal_crs {α : Type} [Num α] (code : String) : (Option (Gen.iso19111.niche.TemporalCRS α)) := Id.run do
  let day := fun (_ : Unit) => (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "day" (86400.0 : α) Gen.iso19111.model.UnitKind.Time
  let mut t'1 : (String × String × String × (Gen.iso19111.model.UnitOfMeasure α)) := default
  match code with
  | "AnsiDate" =>
    t'1 := ("Ansi Date", "Epoch time for the ANSI date (1-Jan-1601, 00h00 UTC) as day 1.", "1600-12-31T00:00:00Z", day ())
  | "JulianDate" =>
    t'1 := ("Julian Date", "The beginning of the Julian period.", "-4714-11-24T12:00:00Z", day ())
  | "UnixTime" =>
    t'1 := ("Unix Time", "Unix epoch", "1970-01-01T00:00:00Z", (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "second" (1.0 : α) Gen.iso19111.model.UnitKind.Time)
  | _ =>
    return none
  let (name, datum_name, origin, unit) := t'1
  let datum := (Gen.iso19111.niche.TemporalDatum.create (α := α)) datum_name origin (Gen.iso19111.niche.PROLEPTIC_GREGORIAN (α := α) : String)
  let axis := (Gen.iso19111.model.Axis.new (α := α)) "Time" "T" "future" unit
  let coordinate_system := (Gen.iso19111.niche.TemporalCS.create (α := α)) Gen.iso19111.niche.TemporalCsKind.Count axis
  let mut crs := (Gen.iso19111.niche.TemporalCRS.create (α := α)) name datum coordinate_system
  crs := ({ crs with identified := Gen.iso19111.model.Identified.with_id (α := α) ((Gen.iso19111.model.Identified.named (α := α)) name) "OGC" code } : (Gen.iso19111.niche.TemporalCRS α))
  return some crs

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.authorities {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Array String)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT auth_name FROM authority_list ORDER BY auth_name" #[]
  let rows := t'1
  return rows.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.versioned_authorities_from_name {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) : (Array String) :=
  (Except.map (fun (rows : (Array (Array (Gen.iso19111.factory.Cell α)))) => rows.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))) (Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT versioned_auth_name FROM versioned_auth_name_mapping WHERE auth_name = ?" #[authority])).toOption.getD default

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.authority_and_version {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (versioned : String) : (Option (String × String)) := do
  let t'1 ← (Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT auth_name, version FROM versioned_auth_name_mapping WHERE versioned_auth_name = ?" #[versioned]).toOption
  let rows := t'1
  let t'2 ← Rs.getO rows 0
  let row := t'2
  some (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.aliases {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) (code : String) (table : String) (source : String) : (Except Gen.iso19111.model.FactoryError (Array String)) := do
  let table'1 := (Gen.iso19111.factory.genuine_table (α := α)) table
  let t'2 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT alt_name FROM alias_name WHERE table_name = ? AND auth_name = ? AND code = ? AND source = ?" #[table'1, authority, code, source]
  let rows := t'2
  return rows.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.alias_from_official_name {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (official_name : String) (table : String) (source : String) : (Except Gen.iso19111.model.FactoryError String) := do
  let genuine := (Gen.iso19111.factory.genuine_table (α := α)) table
  let mut sql := "SELECT auth_name, code FROM \"" ++ genuine ++ "\" WHERE name = ?"
  if (table = "geodetic_crs") ∨ (table = "geographic_2D_crs") then
    sql := sql ++ " AND type = 'geographic 2D'"
  else
    if table = "geographic_3D_crs" then
      sql := sql ++ " AND type = 'geographic 3D'"
  sql := sql ++ " ORDER BY deprecated"
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self sql #[official_name]
  let mut rows := t'1
  if (rows.isEmpty = true) ∧ (¬ ((official_name = "NAD83") ∧ (table = "geographic_3D_crs"))) then
    let t'2 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self (Gen.projdb.OFFICIAL_ALIAS (α := α) : String) #[official_name, genuine]
    rows := t'2
    if (Int.ofNat rows.size) ≠ (1 : Int) then
      return ""
  for row in rows do
    let t'3 ← Gen.iso19111.factory.DatabaseContext.aliases (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) genuine source
    let aliases := t'3
    if (Int.ofNat aliases.size) = (1 : Int) then
      return (Rs.getO aliases 0).getD default
    if ¬ (aliases.isEmpty = true) then
      return Rs.idx aliases (0 : Int)
  return ""

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.has_single_esri_name {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (table : String) (name : String) : Bool := Id.run do
  let mut t'1 : String := default
  match table with
  | "geographic_2D_crs" | "geographic_3D_crs" | "geodetic_crs" =>
    t'1 := "geodetic_crs"
  | "geodetic_datum" | "ellipsoid" | "prime_meridian" | "projected_crs" | "vertical_datum" | "vertical_crs" =>
    t'1 := table
  | _ =>
    return false
  let table'5 := t'1
  let sql := "SELECT COUNT(*) FROM \"" ++ table'5 ++ "\" WHERE name = ? AND auth_name = 'ESRI'"
  let .ok rows := Gen.iso19111.factory.DatabaseContext.query (α := α) self sql #[name]
    | return false
  return (Option.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => decide ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) = "1")) (Rs.getO rows 0)).getD false

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.single_epsg_geodetic_datum {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) : Bool := Id.run do
  let .ok rows := Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT auth_name FROM geodetic_datum WHERE name = ? COLLATE NOCASE" #[name]
    | return false
  if ¬ (rows.isEmpty = true) then
    return (decide ((Int.ofNat rows.size) = (1 : Int))) && (decide ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx (Rs.idx rows (0 : Int)) (0 : Int))) = "EPSG"))
  let .ok rows'1 := Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT DISTINCT d.auth_name, d.name FROM alias_name a JOIN geodetic_datum d ON a.auth_name = d.auth_name AND a.code = d.code WHERE a.table_name = 'geodetic_datum' AND a.source != 'EPSG_OLD' AND a.alt_name = ? COLLATE NOCASE" #[name]
    | return false
  let t'2 := rows'1
  let part__3 := t'2
  if ((part__3.size = 1)) ∧ (let row := Rs.idx part__3 0; ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) = "EPSG")) then
    let row := Rs.idx part__3 0
    let found := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))
    let datum_name := ((Gen.iso19111.model.ensemble_name_as_datum (α := α)) found).getD found
    return (Gen.iso19111.equiv.equivalent_name_bigger_differences (α := α)) name datum_name
  else
    match t'2 with
    | _ =>
      return false

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.esri_vertical_code_for_geodetic {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (code_space : String) (code : String) : (Option String) := do
  let datum_code := "from_geogdatum_" ++ code_space ++ "_" ++ code
  let t'1 ← (Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT code FROM vertical_crs WHERE auth_name = 'ESRI' AND datum_auth_name = 'ESRI' AND datum_code = ?" #[datum_code]).toOption
  let rows := t'1
  if (Int.ofNat rows.size) = (1 : Int) then
    some (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx (Rs.idx rows (0 : Int)) (0 : Int)))
  else
    none

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.authority' {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) : String :=
  self.authority

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.database_context {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) : (Gen.iso19111.factory.DatabaseContext α) :=
  self.db

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_ellipsoid_from_existing {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (ellipsoid : (Gen.iso19111.model.Ellipsoid α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Ellipsoid α))) := do
  let major := Gen.iso19111.model.Measure.si_value (α := α) (Gen.iso19111.model.Ellipsoid.semi_major_axis (α := α) ellipsoid)
  let minor := (Gen.iso19111.factory.semi_minor_si (α := α)) ellipsoid
  let flattening := Gen.iso19111.model.Ellipsoid.inverse_flattening' (α := α) ellipsoid
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db "SELECT auth_name, code FROM ellipsoid WHERE abs(semi_major_axis - ?) < 1e-10 * abs(semi_major_axis) AND ((semi_minor_axis IS NOT NULL AND abs(semi_minor_axis - ?) < 1e-10 * abs(semi_minor_axis)) OR (inv_flattening IS NOT NULL AND abs(inv_flattening - ?) < 1e-10 * abs(inv_flattening)))" #[Num.disp major, Num.disp minor, Num.disp flattening]
  let rows := t'1
  let mut found : (Array (Gen.iso19111.model.Ellipsoid α)) := #[]
  for row in rows do
    match Gen.iso19111.factory.AuthorityFactory.create_ellipsoid (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) with
    | .ok ellipsoid'2 =>
      found := found.push ellipsoid'2
    | _ =>
      pure ()
  return found

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.single_esri_projected_code {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (name : String) : (Option String) := do
  let t'1 ← (Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT code FROM projected_crs WHERE auth_name = 'ESRI' AND name = ? COLLATE NOCASE UNION SELECT ov.code FROM projected_crs ov JOIN alias_name a ON ov.auth_name = a.auth_name AND ov.code = a.code WHERE ov.auth_name = 'ESRI' AND a.source != 'EPSG_OLD' AND a.table_name = 'projected_crs' AND a.alt_name = ? COLLATE NOCASE" #[name, name]).toOption
  let rows := t'1
  let t'2 := rows
  let part__3 := t'2
  if ((part__3.size = 1)) then
    let row := Rs.idx part__3 0
    some (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))
  else
    match t'2 with
    | _ =>
      none

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.text_definition {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (table : String) (authority : String) (code : String) : (Option String) := do
  let mut t'1 : String := default
  match table with
  | "projected_crs" | "geodetic_crs" | "conversion" =>
    t'1 := table
  | _ =>
    return (← none)
  let table'4 := t'1
  let sql := "SELECT text_definition FROM \"" ++ table'4 ++ "\" WHERE auth_name = ? AND code = ?"
  let .ok rows := Gen.iso19111.factory.DatabaseContext.query (α := α) self sql #[authority, code]
    | return (← none)
  let t'5 ← Rs.getO rows 0
  let t'6 ← Rs.getO t'5 0
  let text := Gen.iso19111.factory.Cell.text (α := α) t'6
  if text.isEmpty = true then
    none
  else
    some text

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.set_spatial_criterion {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) (criterion : Gen.iso19111.factory.SpatialCriterion) : ((Gen.iso19111.factory.CoordinateOperationContext α) × (Gen.iso19111.factory.CoordinateOperationContext α)) := Id.run do
  let mut self := self
  self := ({ self with spatial_criterion := criterion } : (Gen.iso19111.factory.CoordinateOperationContext α))
  return (self, self)

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.text_rows {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (sql : String) (params : (Array String)) : (Except Gen.iso19111.model.FactoryError (Array (Array String))) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self sql params
  return t'1.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => row.map (Gen.iso19111.factory.Cell.text (α := α)))

@[nospecialize] def Gen.iso19111.factory.esri_method {α : Type} [Num α] (conversion : (Gen.iso19111.model.Conversion α)) (name : String) (method_code : Int) : (Option Gen.iso19111.esri_parammap.EsriChoice) :=
  (Gen.iso19111.esri_parammap.esri_method (α := α)) conversion name method_code none

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.set_ballpark_use {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) (policy : Gen.iso19111.factory.BallparkUse) : ((Gen.iso19111.factory.CoordinateOperationContext α) × (Gen.iso19111.factory.CoordinateOperationContext α)) := Id.run do
  let mut self := self
  self := ({ self with ballpark := policy } : (Gen.iso19111.factory.CoordinateOperationContext α))
  return (self, self)

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.set_grid_availability_use {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) (policy : Gen.iso19111.factory.GridAvailabilityUse) : ((Gen.iso19111.factory.CoordinateOperationContext α) × (Gen.iso19111.factory.CoordinateOperationContext α)) := Id.run do
  let mut self := self
  self := ({ self with grid_availability := policy } : (Gen.iso19111.factory.CoordinateOperationContext α))
  return (self, self)

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_extent {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ObjectDomain α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "extent" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT description, south_lat, north_lat, west_lon, east_lon FROM extent WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  (Gen.iso19111.factory.domain_from_extent (α := α)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (1 : Int)) (Rs.idx row (2 : Int)) (Rs.idx row (3 : Int)) (Rs.idx row (4 : Int)) none

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.list_area_of_use_from_name {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) (mode : Gen.iso19111.factory.NameMatch) : (Except Gen.iso19111.model.FactoryError (Array (String × String))) := do
  let mut sql := "SELECT auth_name, code FROM extent WHERE deprecated = 0 AND "
  let mut params : (Array String) := #[]
  if ((Gen.iso19111.factory.authority_restricts (α := α)) self.authority) = true then
    sql := sql ++ "auth_name = ? AND "
    params := params.push self.authority
  sql := sql ++ "name LIKE ?"
  params := params.push (match mode with | Gen.iso19111.factory.NameMatch.Exact => name | Gen.iso19111.factory.NameMatch.Approximate => "%" ++ name ++ "%")
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql params
  let rows := t'1
  return rows.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))))

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.is_stripped_embedded_image {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError Bool) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self ("SELECT count(*) FROM " ++ (Gen.iso19111.factory.Attachment.main_schema (α := α) self.attachment) ++ "sqlite_master WHERE type = 'view' AND name = 'conversion'") #[]
  let rows := t'1
  return (Option.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => decide ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) ≠ "0")) (Rs.getO rows 0)).getD false

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.layout_version {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (key : String) : (Except Gen.iso19111.model.FactoryError Int) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.metadata (α := α) self key
  return (t'1.bind (fun (value : String) => (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) value).toOption)).getD (0 : Int)

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.database_structure {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Array String)) := do
  let mut statements : (Array String) := #[]
  for kind in #["'table' AND name NOT LIKE 'sqlite_stat%'", "'view'", "'trigger'"] do
    let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self ("SELECT sql||';' FROM " ++ (Gen.iso19111.factory.Attachment.main_schema (α := α) self.attachment) ++ "sqlite_master WHERE type = " ++ kind ++ " ORDER BY rowid") #[]
    let rows := t'1
    let found := Int.ofNat rows.size
    statements := statements ++ (rows.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))))
    let mut t'2 : Bool := (decide (kind = "'trigger'")) && (decide (found = (0 : Int)))
    if t'2 then
      let t'3 ← Gen.iso19111.factory.DatabaseContext.is_stripped_embedded_image (α := α) self
      t'2 := t'3
    if t'2 = true then
      let t'4 ← Except.mapError (fun (error : Gen.outside.SqlError) => Gen.iso19111.model.FactoryError.Sql (Gen.outside.SqlError.to_string (α := α) error)) (Gen.projdb.trigger_statements (α := α))
      let triggers := t'4
      statements := statements ++ triggers
  let t'5 ← Gen.iso19111.factory.DatabaseContext.layout_version (α := α) self "DATABASE.LAYOUT.VERSION.MAJOR"
  let major := t'5
  if major > (0 : Int) then
    let t'6 ← Gen.iso19111.factory.DatabaseContext.layout_version (α := α) self "DATABASE.LAYOUT.VERSION.MINOR"
    let minor := t'6
    statements := statements.push ("INSERT INTO metadata VALUES('DATABASE.LAYOUT.VERSION.MAJOR'," ++ (toString major) ++ ");")
    statements := statements.push ("INSERT INTO metadata VALUES('DATABASE.LAYOUT.VERSION.MINOR'," ++ (toString minor) ++ ");")
  return statements

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.set_alternative_grid_names {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) (names : Gen.iso19111.factory.AlternativeGridNames) : ((Gen.iso19111.factory.CoordinateOperationContext α) × (Gen.iso19111.factory.CoordinateOperationContext α)) := Id.run do
  let mut self := self
  self := ({ self with grid_names := names } : (Gen.iso19111.factory.CoordinateOperationContext α))
  return (self, self)

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.set_crs_extent_use {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) (use_ : Gen.iso19111.factory.CrsExtentUse) : ((Gen.iso19111.factory.CoordinateOperationContext α) × (Gen.iso19111.factory.CoordinateOperationContext α)) := Id.run do
  let mut self := self
  self := ({ self with crs_extent_use := use_ } : (Gen.iso19111.factory.CoordinateOperationContext α))
  return (self, self)

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.set_desired_accuracy {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) (accuracy : α) : ((Gen.iso19111.factory.CoordinateOperationContext α) × (Gen.iso19111.factory.CoordinateOperationContext α)) := Id.run do
  let mut self := self
  self := ({ self with desired_accuracy := accuracy } : (Gen.iso19111.factory.CoordinateOperationContext α))
  return (self, self)

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.non_deprecated_codes {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (table : String) (authority : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Array (String × String))) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self "SELECT replacement_auth_name, replacement_code, source FROM deprecation WHERE table_name = ? AND deprecated_auth_name = ? AND deprecated_code = ?" #[table, authority, code]
  let rows := t'1
  let from_proj := (rows.filter (fun (row : (Array (Gen.iso19111.factory.Cell α))) => decide ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))) = "PROJ"))).map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))))
  if ¬ (from_proj.isEmpty = true) then
    return from_proj
  return rows.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))))

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.lock_for_write {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.Access α)) := do
  let mut own : (Option (Gen.outside.Connection α)) := (.ok self.conn.own : Except Unit _).toOption.getD default
  if own.isNone = true then
    let t'1 ← Except.mapError (fun (error : Gen.projdb.DbFail) => Gen.iso19111.model.FactoryError.Sql ((Gen.projdb.DbFail.fmt (α := α) error "").toOption.getD "")) (Gen.projdb.open_connection (α := α))
    let copy := t'1
    own := some copy
  return Gen.iso19111.factory.Access.Own own

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.write_batch {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (sql : String) : (Except Gen.iso19111.model.FactoryError (Except Gen.outside.SqlError Unit)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.lock_for_write (α := α) self
  let access := t'1
  let result := Gen.outside.Connection.execute_batch (α := α) (Gen.iso19111.factory.Access.deref (α := α) access) sql
  return result

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.execute_batch {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (sql : String) : (Except Gen.iso19111.model.FactoryError Unit) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.write_batch (α := α) self sql
  Except.mapError (fun (error : Gen.outside.SqlError) => Gen.iso19111.model.FactoryError.Sql ("Cannot execute " ++ sql ++ ": " ++ (Gen.outside.SqlError.to_string (α := α) error))) t'1

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.insert_session_flag {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) : Bool :=
  self.insert_session

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_datum_ensemble_in {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (table : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DatumEnsemble α)) := do
  match table with
  | "geodetic_datum" =>
    let t'2 ← Gen.iso19111.factory.AuthorityFactory.geodetic_datum (α := α) self code Gen.iso19111.factory.EnsembleHandling.Keep
    match t'2 with
    | Gen.iso19111.factory.DatumOrEnsemble.Ensemble ensemble =>
      return ensemble
    | Gen.iso19111.factory.DatumOrEnsemble.Datum _ =>
      throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "datum ensemble" self.authority code)
  | "vertical_datum" =>
    let t'4 ← Gen.iso19111.factory.AuthorityFactory.vertical_datum (α := α) self code Gen.iso19111.factory.EnsembleHandling.Keep
    match t'4 with
    | Gen.iso19111.factory.VerticalOrEnsemble.Ensemble ensemble =>
      return ensemble
    | Gen.iso19111.factory.VerticalOrEnsemble.Datum _ =>
      throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "datum ensemble" self.authority code)
  | _ =>
    throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "datum ensemble" self.authority code)

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.get_authority_codes {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (kind : Gen.iso19111.factory.ObjectType) (deprecated : Gen.iso19111.factory.DeprecatedCodes) : (Except Gen.iso19111.model.FactoryError (Array String)) := do
  let mut sql := Gen.iso19111.factory.ObjectType.sql (α := α) kind
  sql := sql ++ "auth_name = ?"
  if deprecated = Gen.iso19111.factory.DeprecatedCodes.Excluded then
    sql := sql ++ " AND deprecated = 0"
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql #[self.authority]
  let rows := t'1
  return (rows.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))).foldl (fun m x => Rs.setPut (some Rs.cmpS) m x) #[]

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.get_celestial_body_list {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) : (Except Gen.iso19111.model.FactoryError (Array Gen.iso19111.factory.CelestialBodyInfo)) := do
  let mut sql := "SELECT auth_name, name FROM celestial_body"
  let mut params : (Array String) := #[]
  if ((Gen.iso19111.factory.authority_restricts (α := α)) self.authority) = true then
    sql := sql ++ " WHERE auth_name = ?"
    params := params.push self.authority
  sql := sql ++ " ORDER BY auth_name, name"
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql params
  let rows := t'1
  return rows.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => ({ authority := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)) } : Gen.iso19111.factory.CelestialBodyInfo))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.get_description_text {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError String) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db "SELECT name, table_name FROM object_view WHERE auth_name = ? AND code = ? ORDER BY table_name" #[self.authority, code]
  let rows := t'1
  if rows.isEmpty = true then
    throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "object" self.authority code)
  let mut fallback : String := ""
  for row in rows do
    let table := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))
    if (match table with | "geodetic_crs" | "projected_crs" | "vertical_crs" | "compound_crs" | "engineering_crs" | "derived_projected_crs" => true | _ => false) = true then
      return Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))
    if fallback.isEmpty = true then
      fallback := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))
  return fallback

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.get_geoid_models {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Array String)) := do
  let mut sql := "SELECT DISTINCT GM0.name FROM geoid_model GM0 INNER JOIN grid_transformation GT0 ON GT0.code = GM0.operation_code AND GT0.auth_name = GM0.operation_auth_name AND GT0.deprecated = 0 INNER JOIN vertical_crs VC0 ON VC0.code = GT0.target_crs_code AND VC0.auth_name = GT0.target_crs_auth_name INNER JOIN vertical_crs VC1 ON VC1.datum_code = VC0.datum_code AND VC1.datum_auth_name = VC0.datum_auth_name AND VC1.code = ?"
  let mut params := #[code]
  if ((Gen.iso19111.factory.authority_restricts (α := α)) self.authority) = true then
    sql := sql ++ " AND GT0.target_crs_auth_name = ?"
    params := params.push self.authority
  sql := sql ++ " ORDER BY 1"
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql params
  let rows := t'1
  return rows.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.get_unit_list {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.factory.UnitInfo α))) := do
  let mut sql := "SELECT auth_name, code, name, type, conv_factor, proj_short_name, deprecated FROM unit_of_measure"
  let mut params : (Array String) := #[]
  if ((Gen.iso19111.factory.authority_restricts (α := α)) self.authority) = true then
    sql := sql ++ " WHERE auth_name = ?"
    params := params.push self.authority
  sql := sql ++ " ORDER BY auth_name, code"
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql params
  let rows := t'1
  let mut list : (Array (Gen.iso19111.factory.UnitInfo α)) := #[]
  for row in rows do
    let name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))
    let per_time := Rs.contains name (Rs.pStr " per ")
    let category := (let t'2 := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)); match t'2 with | "length" => (if (per_time = true) then "linear_per_time" else (match t'2 with | "length" => "linear" | "angle" => (if (per_time = true) then "angular_per_time" else (match t'2 with | "angle" => "angular" | "scale" => (if (((Rs.contains name (Rs.pStr " per year")) = true) ∨ ((Rs.contains name (Rs.pStr " per second")) = true)) then "scale_per_time" else (match t'2 with | "scale" => "scale" | other => other)) | _ => (match t'2 with | "scale" => "scale" | other => other))) | _ => (match t'2 with | "angle" => "angular" | "scale" => (if (((Rs.contains name (Rs.pStr " per year")) = true) ∨ ((Rs.contains name (Rs.pStr " per second")) = true)) then "scale_per_time" else (match t'2 with | "scale" => "scale" | other => other)) | _ => (match t'2 with | "scale" => "scale" | other => other)))) | _ => (match t'2 with | "length" => "linear" | "angle" => (if (per_time = true) then "angular_per_time" else (match t'2 with | "angle" => "angular" | "scale" => (if (((Rs.contains name (Rs.pStr " per year")) = true) ∨ ((Rs.contains name (Rs.pStr " per second")) = true)) then "scale_per_time" else (match t'2 with | "scale" => "scale" | other => other)) | _ => (match t'2 with | "scale" => "scale" | other => other))) | _ => (match t'2 with | "angle" => "angular" | "scale" => (if (((Rs.contains name (Rs.pStr " per year")) = true) ∨ ((Rs.contains name (Rs.pStr " per second")) = true)) then "scale_per_time" else (match t'2 with | "scale" => "scale" | other => other)) | _ => (match t'2 with | "scale" => "scale" | other => other))))
    let mut t'3 : α := default
    if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (4 : Int))) = true then
      t'3 := (0.0 : α)
    else
      let t'4 ← Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (4 : Int))
      t'3 := t'4
    list := list.push ({ authority := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), code := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)), name := name, category := category, conv_factor := t'3, proj_short_name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int)), deprecated := Gen.iso19111.factory.Cell.flag (α := α) (Rs.idx row (6 : Int)) } : (Gen.iso19111.factory.UnitInfo α))
  return list

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.official_rows {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (table : String) (auth_name : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.factory.OfficialName × Bool))) := do
  let sql := "SELECT name, deprecated FROM \"" ++ (Rs.replace table (Rs.pChar '"') "\"\"") ++ "\" WHERE auth_name = ? AND code = ?"
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql #[auth_name, code]
  let rows := t'1
  return rows.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (({ name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), table_name := table, auth_name := auth_name, code := code } : Gen.iso19111.factory.OfficialName), Gen.iso19111.factory.Cell.flag (α := α) (Rs.idx row (1 : Int))))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.official_for_alias_row {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (table : String) (auth_name : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Option Gen.iso19111.factory.OfficialName)) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.official_rows (α := α) self table auth_name code
  return Option.map (fun ((name, _) : (Gen.iso19111.factory.OfficialName × Bool)) => name) (Rs.getO t'1 0)

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.official_name_from_alias {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (alias : String) (table : (Option String)) (source : (Option String)) (spelling : Gen.iso19111.factory.NameSpelling) : (Except Gen.iso19111.model.FactoryError (Option Gen.iso19111.factory.OfficialName)) := do
  let table'2 := table.filter (fun (table'1 : String) => !table'1.isEmpty)
  let source'4 := source.filter (fun (source'3 : String) => !source'3.isEmpty)
  match spelling with
  | Gen.iso19111.factory.NameSpelling.Equivalent =>
    let mut sql := "SELECT table_name, auth_name, code, alt_name FROM alias_name"
    let mut params : (Array String) := #[]
    match (table'2, source'4) with
    | (some table'6, some source'7) =>
      sql := sql ++ " WHERE table_name = ? AND source = ?"
      params := params ++ #[table'6, source'7]
    | (some table'8, none) =>
      sql := sql ++ " WHERE table_name = ?"
      params := params.push table'8
    | (none, some source'9) =>
      sql := sql ++ " WHERE source = ?"
      params := params.push source'9
    | (none, none) =>
      pure ()
    let t'10 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql params
    let rows := t'10
    for row in rows do
      if ((Gen.iso19111.equiv.equivalent_name (α := α)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int))) alias) = true then
        return (← Gen.iso19111.factory.AuthorityFactory.official_for_alias_row (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))))
    return none
  | Gen.iso19111.factory.NameSpelling.Exact =>
    let mut sql := (Gen.projdb.OBJECTS_OF_ALIAS (α := α) : String)
    let mut params := #[alias]
    match table'2 with
    | some table'12 =>
      sql := sql ++ " AND table_name = ?"
      params := params.push table'12
    | _ =>
      pure ()
    match source'4 with
    | some "ESRI" =>
      sql := sql ++ " AND source IN ('ESRI', 'ESRI_OLD')"
    | some source'16 =>
      sql := sql ++ " AND source = ?"
      params := params.push source'16
    | none =>
      pure ()
    let t'19 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql params
    let rows := t'19
    let mut best : (Option (Bool × Gen.iso19111.factory.OfficialName)) := none
    for row in rows do
      let t'20 ← Gen.iso19111.factory.AuthorityFactory.official_rows (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))
      let found := t'20
      for (name, deprecated) in found do
        let t'21 := best
        match t'21 with
        | some (rank, _) =>
          if (rank ≤ deprecated) then
            pure ()
          else
            match t'21 with
            | _ =>
              best := some (deprecated, name)
        | _ =>
          match t'21 with
          | _ =>
            best := some (deprecated, name)
    return Option.map (fun ((_, name) : (Bool × Gen.iso19111.factory.OfficialName)) => name) best

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.set_intermediate_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) (intermediates : (Array (String × String))) : ((Gen.iso19111.factory.CoordinateOperationContext α) × (Gen.iso19111.factory.CoordinateOperationContext α)) := Id.run do
  let mut self := self
  self := ({ self with intermediates := intermediates } : (Gen.iso19111.factory.CoordinateOperationContext α))
  return (self, self)

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.set_intermediate_crs_use {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) (policy : Gen.iso19111.factory.IntermediateCrsUse) : ((Gen.iso19111.factory.CoordinateOperationContext α) × (Gen.iso19111.factory.CoordinateOperationContext α)) := Id.run do
  let mut self := self
  self := ({ self with intermediate_use := policy } : (Gen.iso19111.factory.CoordinateOperationContext α))
  return (self, self)

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationContext.set_superseded_operations {α : Type} [Num α] (self : (Gen.iso19111.factory.CoordinateOperationContext α)) (policy : Gen.iso19111.factory.SupersededOperations) : ((Gen.iso19111.factory.CoordinateOperationContext α) × (Gen.iso19111.factory.CoordinateOperationContext α)) := Id.run do
  let mut self := self
  self := ({ self with superseded := policy } : (Gen.iso19111.factory.CoordinateOperationContext α))
  return (self, self)

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.execute_sql {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (sql : String) : (Except Gen.iso19111.model.FactoryError Unit) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.write_batch (α := α) self sql
  Except.mapError (fun (error : Gen.outside.SqlError) => Gen.iso19111.model.FactoryError.Sql (Gen.outside.SqlError.to_string (α := α) error)) t'1

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.flush_statements {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) : Unit :=
  ()

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.flush_statements_written {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) : (Option (Gen.outside.Connection α)) :=
  (let own := (.ok self.conn.own : Except Unit _).toOption.getD default; match (own, self.conn.shared) with | (some connection, _) => some connection | (none, some shared) => some shared | (none, none) => none)

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.fmt {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (formatter : String) : (Except Unit String) := do
  let mut formatter := formatter
  match self.attachment with
  | Gen.iso19111.factory.Attachment.Direct =>
    let t'2 := formatter
    formatter := formatter ++ "DatabaseContext { proj.db }"
    .ok ()
    return formatter
  | Gen.iso19111.factory.Attachment.Auxiliary =>
    let t'4 := formatter
    formatter := formatter ++ "DatabaseContext { proj.db with auxiliary databases }"
    .ok ()
    return formatter

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.lock_written {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.iso19111.factory.Access α) := Id.run do
  let own : (Option (Gen.outside.Connection α)) := (.ok self.conn.own : Except Unit _).toOption.getD default
  let t'1 := self.conn.shared
  match t'1 with
  | some shared =>
    if (own.isNone = true) then
      return Gen.iso19111.factory.Access.Shared ((.ok shared : Except Unit _).toOption.getD default)
    else
      match t'1 with
      | _ =>
        return Gen.iso19111.factory.Access.Own own
  | _ =>
    match t'1 with
    | _ =>
      return Gen.iso19111.factory.Access.Own own

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.query_written {α : Type} [Num α] (self : (Gen.iso19111.factory.DatabaseContext α)) (sql : String) (params : (Array String)) : (Except Gen.iso19111.model.FactoryError (Array (Array (Gen.iso19111.factory.Cell α)))) := do
  match Gen.iso19111.search_cache.SearchCache.rows (α := α) self.conn.search sql params with
  | some rows =>
    return rows
  | _ =>
    pure ()
  let ticket := Gen.iso19111.search_cache.SearchCache.ticket (α := α) self.conn.search
  let guard := Gen.iso19111.factory.DatabaseContext.lock (α := α) self
  let t'1 ← Except.mapError (fun (error : Gen.outside.SqlError) => Gen.iso19111.model.FactoryError.Sql (Gen.outside.SqlError.to_string (α := α) error)) (Gen.outside.Connection.prepare_cached (α := α) guard sql)
  let mut statement := t'1
  let t'2 ← Except.mapError (fun (error : Gen.outside.SqlError) => Gen.iso19111.model.FactoryError.Sql (Gen.outside.SqlError.to_string (α := α) error)) (Gen.outside.Statement.query (α := α) statement (params.map fun x => (Gen.outside.ValueRef.Text (Rs.bytes x))))
  let mut rows := t'2
  let mut out : (Array (Array (Gen.iso19111.factory.Cell α))) := #[]
  for _ in [0:Rs.loopFuel] do
    let t'5 := Gen.outside.Rows.next (α := α) rows
    match t'5 with
    | .ok (t'3, t'4) =>
      rows := t'4
    | .error _ => pure ()
    let t'6 ← Except.mapError (fun (error : Gen.outside.SqlError) => Gen.iso19111.model.FactoryError.Sql (Gen.outside.SqlError.to_string (α := α) error)) (Except.map (fun x => x.1) t'5)
    let some row := t'6
      | break
    let width := Gen.outside.Row.column_count (α := α) (Gen.outside.Row.as_ref (α := α) row)
    let mut cells : (Array (Gen.iso19111.factory.Cell α)) := #[]
    for index in Rs.rangeI (0 : Int) width do
      let t'7 ← (Gen.iso19111.factory.Cell.read (α := α)) row index
      cells := cells.push t'7
    out := out.push cells
  return out

@[nospecialize] def Gen.iso19111.factory.DatabaseContext.with_empty_structure {α : Type} [Num α] : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.DatabaseContext α)) := do
  let sql_error := fun (error : Gen.outside.SqlError) => Gen.iso19111.model.FactoryError.Sql (Gen.outside.SqlError.to_string (α := α) error)
  let t'1 ← Except.mapError (fun (error : Gen.projdb.DbFail) => Gen.iso19111.model.FactoryError.Sql ((Gen.projdb.DbFail.fmt (α := α) error "").toOption.getD "")) (Gen.projdb.open_connection (α := α))
  let source := t'1
  let mut t'2 : (Array String) := default
  if True then
    let t'3 ← Except.mapError sql_error (Gen.outside.Connection.prepare (α := α) source "SELECT sql FROM sqlite_master WHERE sql IS NOT NULL AND name NOT LIKE 'sqlite_%' ORDER BY rowid")
    let mut statement := t'3
    let t'4 ← Except.mapError sql_error (Gen.outside.Statement.query_map (α := α) statement #[] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text (α := α) row (0 : Int)) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError String))))
    let rows := t'4
    let t'5 ← Except.mapError sql_error (Rs.sequence rows)
    t'2 := t'5
  let schema := t'2
  let mut t'6 : (Array (String × String)) := default
  if True then
    let t'7 ← Except.mapError sql_error (Gen.outside.Connection.prepare (α := α) source "SELECT key, value FROM metadata WHERE key IN ('DATABASE.LAYOUT.VERSION.MAJOR', 'DATABASE.LAYOUT.VERSION.MINOR')")
    let mut statement := t'7
    let t'12 ← (Except.mapError sql_error (Gen.outside.Statement.query_map (α := α) statement #[] (fun (row : (Gen.outside.Row α)) => (do
            let t'10 ← Gen.outside.Row.get_text (α := α) row (0 : Int)
            let t'11 ← Gen.outside.Row.get_text (α := α) row (1 : Int)
            return (t'10, t'11))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError (String × String))))))
    let rows := t'12
    let t'13 ← Except.mapError sql_error (Rs.sequence rows)
    t'6 := t'13
  let layout := t'6
  let t'14 ← Except.mapError sql_error (Gen.outside.Connection.open_in_memory (α := α))
  let conn := t'14
  for sql in schema do
    let t'15 ← Except.mapError sql_error (Gen.outside.Connection.execute_batch (α := α) conn sql)
  for (key, value) in layout do
    let t'16 ← Except.mapError sql_error (Gen.outside.Connection.execute (α := α) conn "INSERT INTO metadata (key, value) VALUES (?1, ?2)" #[(Gen.outside.ValueRef.Text (Rs.bytes key)), (Gen.outside.ValueRef.Text (Rs.bytes value))])
  let t'17 ← (Gen.iso19111.factory.check_main_layout (α := α)) conn "" "proj.db"
  return (Gen.iso19111.factory.DatabaseContext.from_connection (α := α)) conn Gen.iso19111.factory.Attachment.Direct

@[nospecialize] def Gen.iso19111.factory.SearchScope.drop {α : Type} [Num α] (self : (Gen.iso19111.factory.SearchScope α)) : (Gen.iso19111.factory.SearchScope α) := Id.run do
  let mut self := self
  self := ({ self with db := ({ self.db with conn := ({ self.db.conn with search := Gen.iso19111.search_cache.SearchCache.end' (α := α) self.db.conn.search } : (Gen.iso19111.factory.Connections α)) } : (Gen.iso19111.factory.DatabaseContext α)) } : (Gen.iso19111.factory.SearchScope α))
  return self

end ProjModel

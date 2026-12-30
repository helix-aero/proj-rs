-- Written by formal/extract from src/bin/cs2cs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.alternatives.s01
import ProjModel.Gen.iso19111.alternatives.s03
import ProjModel.Gen.iso19111.alternatives.s16
import ProjModel.Gen.iso19111.bound_export.s05
import ProjModel.Gen.iso19111.coordinate_metadata.s02
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s03
import ProjModel.Gen.iso19111.json.s16
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s21
import ProjModel.Gen.iso19111.select.s00
import ProjModel.Gen.iso19111.select.s01
import ProjModel.Gen.iso19111.select.s04
import ProjModel.Gen.iso19111.select.s05
import ProjModel.Gen.iso19111.select.s16
import ProjModel.Gen.iso19111.select.s17
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt.s04
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj.s18
import ProjModel.Gen.proj.s19
import ProjModel.Gen.root

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.bin.cs2cs.BuildPath where
  | Iso
  | SidePair
  | Facade
deriving Inhabited, Repr, DecidableEq
def Gen.bin.cs2cs.BuildPath.toIdx : Gen.bin.cs2cs.BuildPath → Int
  | .Iso => 0
  | .SidePair => 1
  | .Facade => 2

structure Gen.bin.cs2cs.FacadeAxes (α : Type) where
  proj : (Gen.proj.Proj α)
  swap_in : Bool
  swap_out : Bool
deriving Inhabited

structure Gen.bin.cs2cs.LoggedFailing where
  message : String
  log : Gen.iso19111.select.PipelineLog
  used : Bool
deriving Inhabited, Repr, DecidableEq

structure Gen.bin.cs2cs.LoggedPipe (α : Type) where
  pipe : (Gen.engine.CrsPipeline α)
  log : Gen.iso19111.select.PipelineLog
  used : Bool
deriving Inhabited

structure Gen.bin.cs2cs.SidePair (α : Type) where
  source : (Gen.engine.Operation α)
  target : (Gen.engine.Operation α)
  src_scale : (Option α)
  dst_scale : (Option α)
  src_geoc : (Option (Gen.engine.Operation α))
  dst_geoc : (Option (Gen.engine.Operation α))
  src_has_height : Bool
  dst_has_height : Bool
deriving Inhabited

inductive Gen.bin.cs2cs.Engine (α : Type) where
  | Pair (f0 : (Gen.bin.cs2cs.SidePair α))
  | Pipe (f0 : (Gen.engine.CrsPipeline α))
  | Logged (f0 : (Gen.bin.cs2cs.LoggedPipe α))
  | Facade (f0 : (Gen.bin.cs2cs.FacadeAxes α))
  | Failing (f0 : String)
  | LoggedFailing (f0 : Gen.bin.cs2cs.LoggedFailing)
  | Alternatives (f0 : (Gen.iso19111.alternatives.Alternatives α))
  | Unavailable
deriving Inhabited

inductive Gen.bin.cs2cs.IsoStatus where
  | NotTried
  | Failed (f0 : String)
deriving Inhabited, Repr, DecidableEq

structure Gen.bin.cs2cs.BuiltEngine (α : Type) where
  engine : (Gen.bin.cs2cs.Engine α)
  path : Gen.bin.cs2cs.BuildPath
  iso : Gen.bin.cs2cs.IsoStatus
deriving Inhabited

structure Gen.bin.cs2cs.AppError where
  code : Int
  message : String
  plain : Bool
deriving Inhabited, Repr, DecidableEq

structure Gen.bin.cs2cs.Catalog (α : Type) where
  db : (Option (Gen.outside.Connection α))
deriving Inhabited

@[nospecialize] def Gen.bin.cs2cs.extent_code {α : Type} [Num α] (db : (Gen.outside.Connection α)) (auth : String) (code : Int) : (Option (Gen.proj.Area α)) :=
  (Gen.outside.Connection.query_row (α := α) db "SELECT west_lon, south_lat, east_lon, north_lat\n         FROM extent WHERE auth_name = ?1 AND code = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Integer code)] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← Gen.outside.Row.get_real (α := α) row (0 : Int)
          let t'2 ← Gen.outside.Row.get_real (α := α) row (1 : Int)
          let t'3 ← Gen.outside.Row.get_real (α := α) row (2 : Int)
          let t'4 ← Gen.outside.Row.get_real (α := α) row (3 : Int)
          return (Gen.proj.Area.new (α := α)) t'1 t'2 t'3 t'4)) : (Except Gen.outside.SqlError (Gen.proj.Area α))).toOption

@[nospecialize] def Gen.bin.cs2cs.float_to_i64 {α : Type} [Num α] (value : α) : (Except Gen.outside.SqlError Int) := do
  if (¬ ((Num.isFinite value) = true)) ∨ (¬ Num.eq (value - Num.trunc value) (0.0 : α)) then
    throw (Gen.outside.SqlError.InvalidColumnType (0 : Int) "" Gen.outside.Type'.Integer)
  return Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) value

@[nospecialize] def Gen.bin.cs2cs.cell_i64 {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError Int) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) row index
  match t'1 with
  | Gen.outside.ValueRef.Integer value =>
    return value
  | Gen.outside.ValueRef.Real value =>
    (Gen.bin.cs2cs.float_to_i64 (α := α)) value
  | Gen.outside.ValueRef.Text bytes =>
    let text := Rs.fromUtf8Lossy bytes
    Except.mapError (fun (error : Unit) => Gen.outside.SqlError.ToSqlConversionFailure "") (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) text)
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Integer)

@[nospecialize] def Gen.bin.cs2cs.extent_name {α : Type} [Num α] (db : (Gen.outside.Connection α)) (name : String) : (Array (String × (Gen.proj.Area α))) := Id.run do
  let .ok statement := Gen.outside.Connection.prepare (α := α) db "SELECT auth_name, code, description, west_lon, south_lat, east_lon, north_lat\n         FROM extent WHERE name = ?1 AND deprecated = 0 ORDER BY code"
    | return #[]
  let mut statement := statement
  let .ok rows := (Gen.outside.Statement.query_map (α := α) statement #[(Gen.outside.ValueRef.Text (Rs.bytes name))] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← Gen.outside.Row.get_text (α := α) row (0 : Int)
          let auth := t'1
          let t'2 ← (Gen.bin.cs2cs.cell_i64 (α := α)) row (1 : Int)
          let code := t'2
          let t'3 ← Gen.outside.Row.get_text (α := α) row (2 : Int)
          let description := t'3
          let t'4 ← Gen.outside.Row.get_real (α := α) row (3 : Int)
          let t'5 ← Gen.outside.Row.get_real (α := α) row (4 : Int)
          let t'6 ← Gen.outside.Row.get_real (α := α) row (5 : Int)
          let t'7 ← Gen.outside.Row.get_real (α := α) row (6 : Int)
          let area := (Gen.proj.Area.new (α := α)) t'4 t'5 t'6 t'7
          return (auth ++ ":" ++ (toString code) ++ " : " ++ description, area))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError (String × (Gen.proj.Area α))))))
    | return #[]
  return rows.filterMap (fun (x__ : (Except Gen.outside.SqlError (String × (Gen.proj.Area α)))) => x__.toOption)

@[nospecialize] def Gen.bin.cs2cs.fail_plain {α : Type} [Num α] (code : Int) (message : String) : Gen.bin.cs2cs.AppError :=
  ({ code := code, message := message, plain := true } : Gen.bin.cs2cs.AppError)

@[nospecialize] def Gen.bin.cs2cs.Catalog.area_bbox {α : Type} [Num α] (self : (Gen.bin.cs2cs.Catalog α)) (area : String) : (Except Gen.bin.cs2cs.AppError (Gen.proj.Area α)) := do
  let t'1 ← Rs.okOr self.db ((Gen.bin.cs2cs.fail_plain (α := α)) (1 : Int) "ERROR: Cannot create database connection: proj.db")
  let db := t'1
  if ¬ ((Rs.contains area (Rs.pChar ' ')) = true) then
    match Rs.splitOnce area (Rs.pChar ':') with
    | some (auth, code) =>
      match Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) code with
      | .ok code'2 =>
        match (Gen.bin.cs2cs.extent_code (α := α)) db auth code'2 with
        | some area'4 =>
          return area'4
        | _ =>
          pure ()
      | _ =>
        pure ()
    | _ =>
      pure ()
  let rows := (Gen.bin.cs2cs.extent_name (α := α)) db area
  match Int.ofNat rows.size with
  | 0 =>
    throw ((Gen.bin.cs2cs.fail_plain (α := α)) (1 : Int) "No area of use matching provided name")
  | 1 =>
    return (Rs.idx rows (0 : Int)).2
  | _ =>
    let mut message := "Several candidates area of use matching provided name :"
    for (label, _) in rows do
      message := message.push '\n'
      message := message ++ "  "
      message := message ++ label
    throw ((Gen.bin.cs2cs.fail_plain (α := α)) (1 : Int) message)

@[nospecialize] def Gen.bin.cs2cs.Catalog.open' {α : Type} [Num α] : (Gen.bin.cs2cs.Catalog α) :=
  ({ db := (Gen.root.embedded_proj_db (α := α)).toOption } : (Gen.bin.cs2cs.Catalog α))

@[nospecialize] def Gen.bin.cs2cs.Engine.lat_first {α : Type} [Num α] (self : (Gen.bin.cs2cs.Engine α)) : Bool :=
  match self with | Gen.bin.cs2cs.Engine.Pipe pipe => pipe.lat_or_northing_first | Gen.bin.cs2cs.Engine.Logged logged => logged.pipe.lat_or_northing_first | Gen.bin.cs2cs.Engine.Alternatives alternatives => Gen.iso19111.alternatives.Alternatives.lat_or_northing_first (α := α) alternatives | Gen.bin.cs2cs.Engine.Facade facade => facade.swap_out | Gen.bin.cs2cs.Engine.Pair _ | Gen.bin.cs2cs.Engine.Failing _ | Gen.bin.cs2cs.Engine.LoggedFailing _ | Gen.bin.cs2cs.Engine.Unavailable => false

inductive Gen.bin.cs2cs.HeightAxis where
  | Up
  | Down
deriving Inhabited, Repr, DecidableEq
def Gen.bin.cs2cs.HeightAxis.toIdx : Gen.bin.cs2cs.HeightAxis → Int
  | .Up => 0
  | .Down => 1

@[nospecialize] def Gen.bin.cs2cs.HeightAxis.split {α : Type} [Num α] (definition : String) : (Gen.bin.cs2cs.HeightAxis × String) := Id.run do
  let bare := fun (word : String) => Rs.trimStartMatches word (Rs.pChar '+')
  let words := Rs.split definition (Rs.pChar ' ')
  let is_a_step := fun (word : String) => match bare word with | "step" | "proj=axisswap" => true | _ => false
  let is_down := fun (word : String) => (Option.map (fun (axis : String) => (decide ((Rs.slen axis) = (3 : Int))) && (Rs.endsWith axis (Rs.pChar 'd'))) (Rs.stripPrefix (bare word) (Rs.pStr "axis="))).getD false
  if ((¬ ((words.any (fun (word : String) => Rs.startsWith (bare word) (Rs.pStr "proj="))) = true)) ∨ ((words.any (fun (word : String) => is_a_step word)) = true)) ∨ (¬ ((words.any (fun (word : String) => is_down word)) = true)) then
    return (Gen.bin.cs2cs.HeightAxis.Up, definition)
  let up := Rs.join (words.map (fun (word : String) => if (is_down word) = true then ((Rs.sliceStr word 0 ((Rs.slen word) - (1 : Int))) ++ "u") else word)) " "
  return (Gen.bin.cs2cs.HeightAxis.Down, up)

inductive Gen.bin.cs2cs.InitError where
  | Cause (f0 : String)
  | Grid (f0 : String)
deriving Inhabited, Repr, DecidableEq

structure Gen.bin.cs2cs.NumFmt where
  plus : Bool
  zero_pad : Bool
  width : (Option Int)
  precision : (Option Int)
  spec : Int
deriving Inhabited, Repr, DecidableEq

inductive Gen.bin.cs2cs.SecondForm where
  | Compact
  | Fixed
deriving Inhabited, Repr, DecidableEq
def Gen.bin.cs2cs.SecondForm.toIdx : Gen.bin.cs2cs.SecondForm → Int
  | .Compact => 0
  | .Fixed => 1

inductive Gen.bin.cs2cs.XyStyle where
  | Dms (fract : Int) (form : Gen.bin.cs2cs.SecondForm)
  | Number (f0 : Gen.bin.cs2cs.NumFmt)
deriving Inhabited, Repr, DecidableEq

structure Gen.bin.cs2cs.Style where
  xy : Gen.bin.cs2cs.XyStyle
  z : Gen.bin.cs2cs.NumFmt
deriving Inhabited, Repr, DecidableEq

structure Gen.bin.cs2cs.Job (α : Type) where
  engine : (Gen.bin.cs2cs.Engine α)
  style : Gen.bin.cs2cs.Style
  echo : Bool
  reverse_out : Bool
  error_text : String
  tag : Char
  src_dynamic : Bool
  dst_dynamic : Bool
  degree_in : Bool
  reverse_in : Bool
  lat_first : Bool
  dst_to_degrees : α
  epoch : (Option α)
  heights : (Gen.bin.cs2cs.HeightAxis × Gen.bin.cs2cs.HeightAxis)
deriving Inhabited

inductive Gen.bin.cs2cs.Layout (α : Type) where
  | DegreeLongLat
  | AngularLongLat (to_degrees : α)
  | Projected
  | Other
deriving Inhabited

@[nospecialize] def Gen.bin.cs2cs.Layout.beq {α : Type} [Num α] (a b : (Gen.bin.cs2cs.Layout α)) : Bool :=
  match a, b with
  | .DegreeLongLat , .DegreeLongLat  => true
  | .AngularLongLat x0, .AngularLongLat y0 => (decide (Num.eq x0 y0))
  | .Projected , .Projected  => true
  | .Other , .Other  => true
  | _, _ => false

@[nospecialize] def Gen.bin.cs2cs.Layout.is_geographic {α : Type} [Num α] (self : (Gen.bin.cs2cs.Layout α)) : Bool :=
  match self with | Gen.bin.cs2cs.Layout.DegreeLongLat | Gen.bin.cs2cs.Layout.AngularLongLat _ => true | _ => false

structure Gen.bin.cs2cs.Options (α : Type) where
  inverse : Bool
  echo : Bool
  reverse_in : Bool
  reverse_out : Bool
  monitor : Bool
  allow_ballpark : Bool
  promote_3d : Bool
  dms_wide : Bool
  list : Bool
  dms_fract : Int
  tag : Char
  error_text : String
  number_fmt : (Option Gen.bin.cs2cs.NumFmt)
  debug_level : (Option Int)
  area_name : (Option String)
  bbox : (Option (Gen.proj.Area α))
  authority : (Option String)
  accuracy : (Option α)
  only_best : (Option Bool)
  source_epoch : (Option α)
  target_epoch : (Option α)
  source : String
  target : String
  files : (Array String)
deriving Inhabited

@[nospecialize] def Gen.bin.cs2cs.Options.sides {α : Type} [Num α] (self : (Gen.bin.cs2cs.Options α)) : (String × String) :=
  if self.inverse = true then (self.target, self.source) else (self.source, self.target)

inductive Gen.bin.cs2cs.Promotion where
  | Off
  | To3d
deriving Inhabited, Repr, DecidableEq
def Gen.bin.cs2cs.Promotion.toIdx : Gen.bin.cs2cs.Promotion → Int
  | .Off => 0
  | .To3d => 1

structure Gen.bin.cs2cs.Pair (α : Type) where
  source : String
  target : String
  promotion : Gen.bin.cs2cs.Promotion
  epochs : ((Option α) × (Option α))
deriving Inhabited

structure Gen.bin.cs2cs.Side (α : Type) where
  layout : (Gen.bin.cs2cs.Layout α)
  dynamic : Bool
  lat_first : Bool
deriving Inhabited

@[nospecialize] def Gen.bin.cs2cs.Side.other {α : Type} [Num α] : (Gen.bin.cs2cs.Side α) :=
  ({ layout := Gen.bin.cs2cs.Layout.Other, dynamic := false, lat_first := false } : (Gen.bin.cs2cs.Side α))

@[nospecialize] def Gen.bin.cs2cs.axis_to_radians {α : Type} [Num α] (db : (Gen.outside.Connection α)) (auth : String) (code : String) : (Option α) :=
  (Gen.outside.Connection.query_row (α := α) db "SELECT u.conv_factor\n             FROM geodetic_crs g\n             JOIN axis a\n               ON a.coordinate_system_auth_name = g.coordinate_system_auth_name\n              AND a.coordinate_system_code = g.coordinate_system_code\n              AND a.coordinate_system_order = 1\n             JOIN unit_of_measure u\n               ON u.auth_name = a.uom_auth_name\n              AND u.code = a.uom_code\n             WHERE g.auth_name = ?1 AND g.code = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_real (α := α) row (0 : Int)) : (Except Gen.outside.SqlError α)).toOption

@[nospecialize] def Gen.bin.cs2cs.cell_code {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError String) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) row index
  match t'1 with
  | Gen.outside.ValueRef.Integer value =>
    return toString value
  | Gen.outside.ValueRef.Real value =>
    let t'2 ← (Gen.bin.cs2cs.float_to_i64 (α := α)) value
    return toString t'2
  | Gen.outside.ValueRef.Text bytes =>
    return Rs.fromUtf8Lossy bytes
  | _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "" Gen.outside.Type'.Text)

@[nospecialize] def Gen.bin.cs2cs.compound_horizontal {α : Type} [Num α] (db : (Gen.outside.Connection α)) (auth : String) (code : String) : (Option (String × String)) :=
  (Gen.outside.Connection.query_row (α := α) db "SELECT horiz_crs_auth_name, horiz_crs_code\n         FROM compound_crs WHERE auth_name = ?1 AND code = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← Gen.outside.Row.get_text (α := α) row (0 : Int)
          let t'2 ← (Gen.bin.cs2cs.cell_code (α := α)) row (1 : Int)
          return (t'1, t'2))) : (Except Gen.outside.SqlError (String × String))).toOption

@[nospecialize] def Gen.bin.cs2cs.datum_is_dynamic {α : Type} [Num α] (db : (Gen.outside.Connection α)) (auth : String) (code : String) : Bool :=
  (Gen.outside.Connection.query_row (α := α) db "SELECT d.frame_reference_epoch\n         FROM geodetic_crs g\n         JOIN geodetic_datum d\n           ON d.auth_name = g.datum_auth_name AND d.code = g.datum_code\n         WHERE g.auth_name = ?1 AND g.code = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_real_opt (α := α) row (0 : Int)) : (Except Gen.outside.SqlError (Option α))).toOption.join.isSome

@[nospecialize] def Gen.bin.cs2cs.first_axis_north_or_south {α : Type} [Num α] (db : (Gen.outside.Connection α)) (auth : String) (code : String) : Bool :=
  (Option.map (fun (orientation : String) => (let orientation'1 := Rs.lower orientation; (Rs.startsWith orientation'1 (Rs.pStr "north")) || (Rs.startsWith orientation'1 (Rs.pStr "south")))) (Gen.outside.Connection.query_row (α := α) db "SELECT a.orientation\n         FROM axis a\n         JOIN (SELECT coordinate_system_auth_name AS auth, coordinate_system_code AS code\n                 FROM geodetic_crs WHERE auth_name = ?1 AND code = ?2\n               UNION ALL\n               SELECT coordinate_system_auth_name, coordinate_system_code\n                 FROM projected_crs WHERE auth_name = ?1 AND code = ?2) cs\n           ON a.coordinate_system_auth_name = cs.auth\n          AND a.coordinate_system_code = cs.code\n         WHERE a.coordinate_system_order = 1" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text (α := α) row (0 : Int)) : (Except Gen.outside.SqlError String)).toOption).getD false

@[nospecialize] def Gen.bin.cs2cs.projected_datum_dynamic {α : Type} [Num α] (db : (Gen.outside.Connection α)) (auth : String) (code : String) : Bool := Id.run do
  let .ok (base_auth, base_code) := (Gen.outside.Connection.query_row (α := α) db "SELECT geodetic_crs_auth_name, geodetic_crs_code\n         FROM projected_crs WHERE auth_name = ?1 AND code = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← Gen.outside.Row.get_text (α := α) row (0 : Int)
          let t'2 ← (Gen.bin.cs2cs.cell_code (α := α)) row (1 : Int)
          return (t'1, t'2))) : (Except Gen.outside.SqlError (String × String)))
    | return false
  return (Gen.bin.cs2cs.datum_is_dynamic (α := α)) db base_auth base_code

@[nospecialize] def Gen.bin.cs2cs.query_type {α : Type} [Num α] (db : (Gen.outside.Connection α)) (auth : String) (code : String) : (Except Gen.outside.SqlError String) :=
  (Gen.outside.Connection.query_row (α := α) db "SELECT type FROM crs_view WHERE auth_name = ?1 AND code = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => Gen.outside.Row.get_text (α := α) row (0 : Int)) : (Except Gen.outside.SqlError String))

@[nospecialize] def Gen.bin.cs2cs.Catalog.layout_of_type.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.bin.cs2cs.Catalog α)) (db : (Gen.outside.Connection α)) (auth : String) (code : String) (kind : String) (depth : Int), (Gen.bin.cs2cs.Side α)) (self : (Gen.bin.cs2cs.Catalog α)) (db : (Gen.outside.Connection α)) (auth : String) (code : String) (kind : String) (depth : Int) : (Gen.bin.cs2cs.Side α) := Id.run do
  if depth > (4 : Int) then
    return Gen.bin.cs2cs.Side.other (α := α)
  let dynamic := (Gen.bin.cs2cs.datum_is_dynamic (α := α)) db auth code
  let lat_first := (Gen.bin.cs2cs.first_axis_north_or_south (α := α)) db auth code
  if (Rs.startsWith kind (Rs.pStr "geographic")) = true then
    let layout := (let t'1 := (Gen.bin.cs2cs.axis_to_radians (α := α)) db auth code; match t'1 with | some factor => (if ((Num.abs (factor - ((Num.pi : α) / (180.0 : α)))) ≥ (1.0e-10 : α)) then (Gen.bin.cs2cs.Layout.AngularLongLat (factor * ((180.0 : α) / (Num.pi : α)))) else (match t'1 with | _ => Gen.bin.cs2cs.Layout.DegreeLongLat)) | _ => (match t'1 with | _ => Gen.bin.cs2cs.Layout.DegreeLongLat))
    return ({ layout := layout, dynamic := dynamic, lat_first := lat_first } : (Gen.bin.cs2cs.Side α))
  if kind = "projected" then
    let dynamic'2 := dynamic || ((Gen.bin.cs2cs.projected_datum_dynamic (α := α)) db auth code)
    return ({ layout := Gen.bin.cs2cs.Layout.Projected, dynamic := dynamic'2, lat_first := lat_first } : (Gen.bin.cs2cs.Side α))
  if kind = "compound" then
    match (Gen.bin.cs2cs.compound_horizontal (α := α)) db auth code with
    | some (horiz_auth, horiz_code) =>
      match (Gen.bin.cs2cs.query_type (α := α)) db horiz_auth horiz_code with
      | .ok horiz_kind =>
        let horizontal := rec' self db horiz_auth horiz_code horiz_kind (depth + (1 : Int))
        return ({ layout := Gen.bin.cs2cs.Layout.Other, dynamic := horizontal.dynamic, lat_first := horizontal.lat_first } : (Gen.bin.cs2cs.Side α))
      | _ =>
        pure ()
    | _ =>
      pure ()
  return ({ layout := Gen.bin.cs2cs.Layout.Other, dynamic := dynamic, lat_first := lat_first } : (Gen.bin.cs2cs.Side α))

@[nospecialize] def Gen.bin.cs2cs.Catalog.layout_of_type.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.bin.cs2cs.Catalog α)) (db : (Gen.outside.Connection α)) (auth : String) (code : String) (kind : String) (depth : Int), (Gen.bin.cs2cs.Side α) :=
  match n with
  | 0 => fun self db auth code kind depth => default
  | n + 1 => fun self db auth code kind depth => Gen.bin.cs2cs.Catalog.layout_of_type.once (α := α) (Gen.bin.cs2cs.Catalog.layout_of_type.deep (α := α) n) self db auth code kind depth

@[nospecialize] def Gen.bin.cs2cs.Catalog.layout_of_type {α : Type} [Num α] (self : (Gen.bin.cs2cs.Catalog α)) (db : (Gen.outside.Connection α)) (auth : String) (code : String) (kind : String) (depth : Int) : (Gen.bin.cs2cs.Side α) :=
  Gen.bin.cs2cs.Catalog.layout_of_type.once (α := α) (Gen.bin.cs2cs.Catalog.layout_of_type.deep (α := α) Rs.loopFuel) self db auth code kind depth

@[nospecialize] def Gen.bin.cs2cs.Catalog.authority {α : Type} [Num α] (self : (Gen.bin.cs2cs.Catalog α)) (auth : String) (code : String) : (Gen.bin.cs2cs.Side α) := Id.run do
  let some db := self.db
    | return Gen.bin.cs2cs.Side.other (α := α)
  let .ok kind := (Gen.bin.cs2cs.query_type (α := α)) db auth code
    | return Gen.bin.cs2cs.Side.other (α := α)
  return Gen.bin.cs2cs.Catalog.layout_of_type (α := α) self db auth code kind (0 : Int)

@[nospecialize] def Gen.bin.cs2cs.rank {α : Type} [Num α] (kind : String) : Int :=
  match kind with | "geographic 2D" => (0 : Int) | "geographic 3D" => (1 : Int) | "geocentric" => (2 : Int) | "projected" => (3 : Int) | "compound" => (4 : Int) | _ => (5 : Int)

@[nospecialize] def Gen.bin.cs2cs.fold_named {α : Type} [Num α] (rows : (Array (Except Gen.outside.SqlError (String × Int × String)))) : (Option (String × Int × String)) := Id.run do
  let mut best : (Option (String × Int × String)) := none
  for row in rows do
    let .ok row'1 := row
      | continue
    best := some (let t'3 := best; match t'3 with | some current => (if (((Gen.bin.cs2cs.rank (α := α)) current.2.2) ≤ ((Gen.bin.cs2cs.rank (α := α)) row'1.2.2)) then current else (match t'3 with | _ => row'1)) | _ => (match t'3 with | _ => row'1))
  return best

@[nospecialize] def Gen.bin.cs2cs.named_any {α : Type} [Num α] (db : (Gen.outside.Connection α)) (name : String) : (Option (String × Int × String)) := do
  let t'1 ← (Gen.outside.Connection.prepare (α := α) db "SELECT auth_name, code, type FROM crs_view\n             WHERE name = ?1 AND deprecated = 0 ORDER BY code").toOption
  let mut statement := t'1
  let t'8 ← (Gen.outside.Statement.query_map (α := α) statement #[(Gen.outside.ValueRef.Text (Rs.bytes name))] (fun (row : (Gen.outside.Row α)) => (do
          let t'5 ← Gen.outside.Row.get_text (α := α) row (0 : Int)
          let t'6 ← (Gen.bin.cs2cs.cell_i64 (α := α)) row (1 : Int)
          let t'7 ← Gen.outside.Row.get_text (α := α) row (2 : Int)
          return (t'5, t'6, t'7))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError (String × Int × String))))).toOption
  let direct := t'8
  match (Gen.bin.cs2cs.fold_named (α := α)) direct with
  | some found =>
    return (← some found)
  | _ =>
    pure ()
  let t'9 ← (Gen.outside.Connection.prepare (α := α) db "SELECT c.auth_name, c.code, c.type\n             FROM alias_name a\n             JOIN crs_view c ON c.auth_name = a.auth_name AND c.code = a.code\n             WHERE a.alt_name = ?1 AND c.deprecated = 0\n             ORDER BY c.code").toOption
  let mut alias := t'9
  let t'16 ← (Gen.outside.Statement.query_map (α := α) alias #[(Gen.outside.ValueRef.Text (Rs.bytes name))] (fun (row : (Gen.outside.Row α)) => (do
          let t'13 ← Gen.outside.Row.get_text (α := α) row (0 : Int)
          let t'14 ← (Gen.bin.cs2cs.cell_i64 (α := α)) row (1 : Int)
          let t'15 ← Gen.outside.Row.get_text (α := α) row (2 : Int)
          return (t'13, t'14, t'15))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError (String × Int × String))))).toOption
  let rows := t'16
  (Gen.bin.cs2cs.fold_named (α := α)) rows

@[nospecialize] def Gen.bin.cs2cs.named_row {α : Type} [Num α] (db : (Gen.outside.Connection α)) (sql : String) (name : String) : (Option (Int × String)) := do
  let t'1 ← (Gen.outside.Connection.prepare (α := α) db sql).toOption
  let mut statement := t'1
  let t'6 ← (Gen.outside.Statement.query_map (α := α) statement #[(Gen.outside.ValueRef.Text (Rs.bytes name))] (fun (row : (Gen.outside.Row α)) => (do
          let t'4 ← (Gen.bin.cs2cs.cell_i64 (α := α)) row (0 : Int)
          let t'5 ← Gen.outside.Row.get_text (α := α) row (1 : Int)
          return (t'4, t'5))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError (Int × String))))).toOption
  let rows := t'6
  let mut best : (Option (Int × String)) := none
  for row in rows do
    let .ok row'7 := row
      | continue
    best := some (let t'9 := best; match t'9 with | some current => (if (((Gen.bin.cs2cs.rank (α := α)) current.2) ≤ ((Gen.bin.cs2cs.rank (α := α)) row'7.2)) then current else (match t'9 with | _ => row'7)) | _ => (match t'9 with | _ => row'7))
  best

@[nospecialize] def Gen.bin.cs2cs.Catalog.by_name {α : Type} [Num α] (self : (Gen.bin.cs2cs.Catalog α)) (name : String) : (Gen.bin.cs2cs.Side α) := Id.run do
  if name.isEmpty = true then
    return Gen.bin.cs2cs.Side.other (α := α)
  let some db := self.db
    | return Gen.bin.cs2cs.Side.other (α := α)
  match (Gen.bin.cs2cs.named_row (α := α)) db "SELECT code, type FROM crs_view WHERE auth_name = 'EPSG' AND name = ?1 AND deprecated = 0 ORDER BY code" name with
  | some (code, kind) =>
    return Gen.bin.cs2cs.Catalog.layout_of_type (α := α) self db "EPSG" (toString code) kind (0 : Int)
  | _ =>
    pure ()
  match (Gen.bin.cs2cs.named_any (α := α)) db name with
  | some (auth, code, kind) =>
    return Gen.bin.cs2cs.Catalog.layout_of_type (α := α) self db auth (toString code) kind (0 : Int)
  | _ =>
    pure ()
  return Gen.bin.cs2cs.Side.other (α := α)

@[nospecialize] def Gen.bin.cs2cs.first_auth {α : Type} [Num α] (text : String) : (Option (String × String)) := do
  let text'1 := Rs.trim text
  if ((text'1.isEmpty = true) ∨ ((Rs.contains text'1 (Rs.pStr "proj=")) = true)) ∨ ((Int.ofNat (Rs.words text'1).size) ≠ (1 : Int)) then
    return (← none)
  let t'2 ← Rs.getO (Rs.split text'1 (Rs.pChar '+')) 0
  let piece := Rs.trim t'2
  let t'3 ← Rs.splitOnce piece (Rs.pChar ':')
  let (auth, code) := t'3
  if (((auth.isEmpty = true) ∨ (¬ (((Rs.chars auth).all (fun (ch : Char) => (Rs.isAlnum (Rs.cp ch)) || (decide (ch = '_')))) = true))) ∨ (code.isEmpty = true)) ∨ (¬ (((Rs.chars code).all (fun (ch : Char) => (Rs.isAlnum (Rs.cp ch)) || (decide (ch = '_')))) = true)) then
    return (← none)
  some (auth, code)

@[nospecialize] def Gen.bin.cs2cs.compound_notation {α : Type} [Num α] (def' : String) : (Option String) := do
  let text := Rs.trim def'
  if ((Rs.contains text (Rs.pStr "proj=")) = true) ∨ ((Int.ofNat (Rs.words text).size) ≠ (1 : Int)) then
    return (← none)
  let t'1 ← Rs.splitOnce text (Rs.pChar '+')
  let (horizontal, vertical) := t'1
  if (vertical.isEmpty = true) ∨ ((Rs.contains vertical (Rs.pChar '+')) = true) then
    return (← none)
  let t'2 ← (Gen.bin.cs2cs.first_auth (α := α)) horizontal
  some horizontal

@[nospecialize] def Gen.bin.cs2cs.explicit_proj {α : Type} [Num α] (def' : String) : (Option String) := Id.run do
  for token in Rs.words def' do
    let token'1 := Rs.trimStartMatches token (Rs.pChar '+')
    match Rs.stripPrefix token'1 (Rs.pStr "proj=") with
    | some value =>
      if ¬ (value.isEmpty = true) then
        return some (Rs.lower value)
    | _ =>
      pure ()
  return none

@[nospecialize] def Gen.bin.cs2cs.projish {α : Type} [Num α] (definition : String) : Bool :=
  (((Gen.bin.cs2cs.explicit_proj (α := α)) definition).isSome || (Rs.contains definition (Rs.pStr "init="))) || (Rs.contains definition (Rs.pStr "proj="))

@[nospecialize] def Gen.bin.cs2cs.dated_text {α : Type} [Num α] (definition : String) : (Option (String × α)) := do
  let t'1 ← Rs.splitOnce definition (Rs.pChar '@')
  let (text, _) := t'1
  if ((Gen.bin.cs2cs.projish (α := α)) definition) = true then
    return (← none)
  let t'2 ← (Gen.iso19111.factory.DatabaseContext.create (α := α)).toOption
  let db := t'2
  match (Gen.iso19111.json.create_object_from_user_input_with_init_rules (α := α)) definition db Gen.iso19111.json.InitRules.Proj4 with
  | .ok (Gen.iso19111.json.UserObject.CoordinateMetadata metadata) =>
    let t'3 ← Gen.iso19111.coordinate_metadata.CoordinateMetadata.coordinate_epoch (α := α) metadata
    some (Rs.trim text, t'3)
  | _ =>
    none

@[nospecialize] def Gen.bin.cs2cs.init_authority {α : Type} [Num α] (def' : String) : (Option (String × String)) := do
  for token in Rs.words def' do
    let token'1 := Rs.trimStartMatches token (Rs.pChar '+')
    let some rest := Rs.stripPrefix token'1 (Rs.pStr "init=")
      | continue
    match (Rs.stripPrefix rest (Rs.pStr "epsg:")).or (Rs.stripPrefix rest (Rs.pStr "EPSG:")) with
    | some code =>
      let t'2 ← Rs.getO (Rs.split code (Rs.pAny #['+', ':'])) 0
      let t'3 ← (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) t'2).toOption
      let code'4 := t'3
      return (← some ("EPSG", toString code'4))
    | _ =>
      pure ()
    let t'5 ← Rs.stripPrefix rest (Rs.pStr "IGNF:")
    let code := t'5
    let t'6 ← Rs.getO (Rs.split code (Rs.pAny #['+', ':'])) 0
    return (← some ("IGNF", t'6))
  none

@[nospecialize] def Gen.bin.cs2cs.degree_units {α : Type} [Num α] (def' : String) : Bool := Id.run do
  for token in Rs.words def' do
    let token'1 := Rs.trimStartMatches token (Rs.pChar '+')
    let some unit := Rs.stripPrefix token'1 (Rs.pStr "units=")
      | continue
    return match Rs.lower unit with | "deg" | "degree" | "degrees" | "d" => true | _ => false
  return true

@[nospecialize] def Gen.bin.cs2cs.layout_from_proj {α : Type} [Num α] (name : String) (def' : String) : (Gen.bin.cs2cs.Side α) :=
  (let layout := (let t'1 := name; match t'1 with | "latlong" | "longlat" | "latlon" | "lonlat" => (if (((Gen.bin.cs2cs.degree_units (α := α)) def') = true) then Gen.bin.cs2cs.Layout.DegreeLongLat else (match t'1 with | "geocent" | "cart" => Gen.bin.cs2cs.Layout.Other | "latlong" | "longlat" | "latlon" | "lonlat" => Gen.bin.cs2cs.Layout.Other | _ => Gen.bin.cs2cs.Layout.Projected)) | _ => (match t'1 with | "geocent" | "cart" => Gen.bin.cs2cs.Layout.Other | "latlong" | "longlat" | "latlon" | "lonlat" => Gen.bin.cs2cs.Layout.Other | _ => Gen.bin.cs2cs.Layout.Projected)); ({ layout := layout, dynamic := false, lat_first := false } : (Gen.bin.cs2cs.Side α)))

@[nospecialize] def Gen.bin.cs2cs.object_text {α : Type} [Num α] (def' : String) : (Option (Gen.iso19111.model.Crs α)) := do
  let text := Rs.trim def'
  if (¬ ((Rs.endsWith text (Rs.pAny #[']', '}', ')'])) = true)) ∨ (((Gen.bin.cs2cs.explicit_proj (α := α)) def').isSome = true) then
    return (← none)
  let t'1 ← (Gen.iso19111.factory.DatabaseContext.create (α := α)).toOption
  let db := t'1
  ((Gen.iso19111.json.create_from_user_input (α := α)) text db).toOption

@[nospecialize] def Gen.bin.cs2cs.side_of.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), (Gen.bin.cs2cs.Side α)) (crs : (Gen.iso19111.model.Crs α)) : (Gen.bin.cs2cs.Side α) := Id.run do
  let mut t'1 : (Array (Gen.iso19111.model.Axis α)) := default
  match crs with
  | Gen.iso19111.model.Crs.Bound bound =>
    return (rec') (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound)
  | Gen.iso19111.model.Crs.Projected _ =>
    return ({ (Gen.bin.cs2cs.Side.other (α := α)) with layout := Gen.bin.cs2cs.Layout.Projected } : (Gen.bin.cs2cs.Side α))
  | Gen.iso19111.model.Crs.Geographic geographic =>
    t'1 := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)
  | Gen.iso19111.model.Crs.Geodetic geodetic =>
    t'1 := Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.GeodeticCRS.coordinate_system (α := α) geodetic)
  | _ =>
    return Gen.bin.cs2cs.Side.other (α := α)
  let axes := t'1
  let some axis := Rs.getO axes 0
    | return Gen.bin.cs2cs.Side.other (α := α)
  let name := Rs.lower (Gen.iso19111.model.Axis.name' (α := α) axis)
  let lat_first := Rs.contains name (Rs.pStr "latitude")
  if (¬ (lat_first = true)) ∧ (¬ ((Rs.contains name (Rs.pStr "longitude")) = true)) then
    return Gen.bin.cs2cs.Side.other (α := α)
  let to_degrees := Rs.toDegrees (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis))
  return ({ layout := if (Num.abs (to_degrees - (1.0 : α))) < (1.0e-9 : α) then Gen.bin.cs2cs.Layout.DegreeLongLat else (Gen.bin.cs2cs.Layout.AngularLongLat to_degrees), dynamic := false, lat_first := lat_first } : (Gen.bin.cs2cs.Side α))

@[nospecialize] def Gen.bin.cs2cs.side_of.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), (Gen.bin.cs2cs.Side α) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.bin.cs2cs.side_of.once (α := α) (Gen.bin.cs2cs.side_of.deep (α := α) n) crs

@[nospecialize] def Gen.bin.cs2cs.side_of {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : (Gen.bin.cs2cs.Side α) :=
  Gen.bin.cs2cs.side_of.once (α := α) (Gen.bin.cs2cs.side_of.deep (α := α) Rs.loopFuel) crs

@[nospecialize] def Gen.bin.cs2cs.Catalog.layout.once {α : Type} [Num α] (rec' : ∀ (self : (Gen.bin.cs2cs.Catalog α)) (def' : String), (Gen.bin.cs2cs.Side α)) (self : (Gen.bin.cs2cs.Catalog α)) (def' : String) : (Gen.bin.cs2cs.Side α) := Id.run do
  match (Gen.bin.cs2cs.dated_text (α := α)) def' with
  | some (text, _) =>
    return ({ (rec' self text) with layout := Gen.bin.cs2cs.Layout.Other, dynamic := false } : (Gen.bin.cs2cs.Side α))
  | _ =>
    pure ()
  match (Gen.bin.cs2cs.object_text (α := α)) def' with
  | some crs =>
    return (Gen.bin.cs2cs.side_of (α := α)) crs
  | _ =>
    pure ()
  match (Gen.bin.cs2cs.explicit_proj (α := α)) def' with
  | some name =>
    return (Gen.bin.cs2cs.layout_from_proj (α := α)) name def'
  | _ =>
    pure ()
  match (Gen.bin.cs2cs.init_authority (α := α)) def' with
  | some (auth, code) =>
    let mut side := Gen.bin.cs2cs.Catalog.authority (α := α) self auth code
    if ((Rs.words def').any (fun (token : String) => Rs.startsWith (Rs.trimStartMatches token (Rs.pChar '+')) (Rs.pStr "geoidgrids="))) = true then
      side := ({ side with layout := Gen.bin.cs2cs.Layout.Other } : (Gen.bin.cs2cs.Side α))
    if (match side.layout with | Gen.bin.cs2cs.Layout.AngularLongLat _ => true | _ => false) = true then
      side := ({ side with layout := Gen.bin.cs2cs.Layout.Other } : (Gen.bin.cs2cs.Side α))
    return side
  | _ =>
    pure ()
  match (Gen.bin.cs2cs.compound_notation (α := α)) def' with
  | some horizontal =>
    return ({ (rec' self horizontal) with layout := Gen.bin.cs2cs.Layout.Other } : (Gen.bin.cs2cs.Side α))
  | _ =>
    pure ()
  match (Gen.bin.cs2cs.first_auth (α := α)) def' with
  | some (auth, code) =>
    return Gen.bin.cs2cs.Catalog.authority (α := α) self auth code
  | _ =>
    pure ()
  return Gen.bin.cs2cs.Catalog.by_name (α := α) self (Rs.trim def')

@[nospecialize] def Gen.bin.cs2cs.Catalog.layout.deep {α : Type} [Num α] (n : Nat) : ∀ (self : (Gen.bin.cs2cs.Catalog α)) (def' : String), (Gen.bin.cs2cs.Side α) :=
  match n with
  | 0 => fun self def' => default
  | n + 1 => fun self def' => Gen.bin.cs2cs.Catalog.layout.once (α := α) (Gen.bin.cs2cs.Catalog.layout.deep (α := α) n) self def'

@[nospecialize] def Gen.bin.cs2cs.Catalog.layout {α : Type} [Num α] (self : (Gen.bin.cs2cs.Catalog α)) (def' : String) : (Gen.bin.cs2cs.Side α) :=
  Gen.bin.cs2cs.Catalog.layout.once (α := α) (Gen.bin.cs2cs.Catalog.layout.deep (α := α) Rs.loopFuel) self def'

@[nospecialize] def Gen.bin.cs2cs.has_height {α : Type} [Num α] (definition : String) : Bool :=
  (Rs.words definition).any (fun (token : String) => (let bare := Rs.trimStartMatches token (Rs.pChar '+'); #["geoidgrids", "geoid", "vunits", "vto_meter", "vgridshift"].any (fun (key : String) => (decide (bare = key)) || (Rs.startsWith bare (Rs.pStr (key ++ "="))))))

@[nospecialize] def Gen.bin.cs2cs.names_datum {α : Type} [Num α] (definition : String) : Bool :=
  (Rs.words definition).any (fun (token : String) => (let bare := Rs.trimStartMatches token (Rs.pChar '+'); ((((Rs.startsWith bare (Rs.pStr "datum=")) || (Rs.startsWith bare (Rs.pStr "towgs84="))) || (decide (bare = "towgs84"))) || (Rs.startsWith bare (Rs.pStr "nadgrids="))) || (decide (bare = "nadgrids"))))

@[nospecialize] def Gen.bin.cs2cs.geoc_definition {α : Type} [Num α] (definition : String) : String := Id.run do
  let mut parts := #["+proj=geoc"]
  for token in Rs.words definition do
    let bare := Rs.trimStartMatches token (Rs.pChar '+')
    let keep := ((((((((Rs.startsWith bare (Rs.pStr "ellps=")) || (Rs.startsWith bare (Rs.pStr "datum="))) || (Rs.startsWith bare (Rs.pStr "a="))) || (Rs.startsWith bare (Rs.pStr "b="))) || (Rs.startsWith bare (Rs.pStr "rf="))) || (Rs.startsWith bare (Rs.pStr "f="))) || (Rs.startsWith bare (Rs.pStr "es="))) || (Rs.startsWith bare (Rs.pStr "e="))) || (Rs.startsWith bare (Rs.pStr "R="))
    if keep = true then
      if (Rs.startsWith token (Rs.pChar '+')) = true then
        parts := parts.push token
      else
        parts := parts.push ("+" ++ token)
  return Rs.join parts " "

@[nospecialize] def Gen.bin.cs2cs.grad_units {α : Type} [Num α] (definition : String) : Bool :=
  (Rs.words definition).any (fun (token : String) => (let bare := Rs.trimStartMatches token (Rs.pChar '+'); match bare with | "units=grad" | "units=grads" | "units=gon" | "units=g" => true | _ => false))

@[nospecialize] def Gen.bin.cs2cs.has_flag {α : Type} [Num α] (definition : String) (flag : String) : Bool :=
  (Rs.words definition).any (fun (token : String) => (let bare := Rs.trimStartMatches token (Rs.pChar '+'); decide (bare = flag)))

@[nospecialize] def Gen.bin.cs2cs.strip_flag {α : Type} [Num α] (definition : String) (flag : String) : String :=
  Rs.join ((Rs.words definition).filter (fun (token : String) => decide ((Rs.trimStartMatches token (Rs.pChar '+')) ≠ flag))) " "

@[nospecialize] def Gen.bin.cs2cs.open_side {α : Type} [Num α] (definition : String) : (Except String ((Gen.engine.Operation α) × (Option α) × (Option (Gen.engine.Operation α)))) := do
  let name := (Gen.bin.cs2cs.explicit_proj (α := α)) definition
  let geographic := match name with | some "latlong" | some "longlat" | some "latlon" | some "lonlat" => true | _ => false
  let geoc := geographic && ((Gen.bin.cs2cs.has_flag (α := α)) definition "geoc")
  let cleaned := if geoc = true then ((Gen.bin.cs2cs.strip_flag (α := α)) definition "geoc") else definition
  let t'1 ← Except.mapError (fun (error : Gen.engine.CreateError) => (Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "") ((Gen.engine.Operation.create (α := α)) cleaned)
  let operation := t'1
  let angular := geographic || ((Gen.engine.Operation.angular_input (α := α) operation false) && (Gen.engine.Operation.angular_output (α := α) operation false))
  let scale := if angular = true then (some (if ((Gen.bin.cs2cs.grad_units (α := α)) cleaned) = true then ((Num.pi : α) / (200.0 : α)) else ((Num.pi : α) / (180.0 : α)))) else none
  let mut t'2 : (Option (Gen.engine.Operation α)) := default
  if geoc = true then
    let t'3 ← Except.mapError (fun (error : Gen.engine.CreateError) => (Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "") ((Gen.engine.Operation.create (α := α)) ((Gen.bin.cs2cs.geoc_definition (α := α)) cleaned))
    t'2 := some t'3
  else
    t'2 := none
  let geoc_op := t'2
  return (operation, scale, geoc_op)

@[nospecialize] def Gen.bin.cs2cs.datum_ellipsoid {α : Type} [Num α] (name : String) : (Option String) := Id.run do
  let mut t'1 : String := default
  match name with
  | "WGS84" =>
    t'1 := "WGS84"
  | "NAD83" | "GRS80" =>
    t'1 := "GRS80"
  | "GGRS87" =>
    t'1 := "GRS80"
  | "NAD27" =>
    t'1 := "clrk66"
  | "potsdam" =>
    t'1 := "bessel"
  | "carthage" =>
    t'1 := "clrk80ign"
  | "hermannskogel" =>
    t'1 := "bessel"
  | "ire65" =>
    t'1 := "mod_airy"
  | "nzgd49" =>
    t'1 := "intl"
  | "OSGB36" =>
    t'1 := "airy"
  | _ =>
    return none
  return some t'1

@[nospecialize] def Gen.bin.cs2cs.raw_words {α : Type} [Num α] (definition : String) : (Array String) := Id.run do
  let mut words : (Array String) := #[]
  let mut start := none
  let mut in_quote := false
  for (index, ch) in Rs.charIndices definition do
    if ch = '"' then
      in_quote := !in_quote
      start := start.orElse fun _ => some index
    else
      if ((Rs.isWs ch) = true) ∧ (¬ (in_quote = true)) then
        let t'1 := start
        start := none
        match t'1 with
        | some begin =>
          words := words.push (Rs.sliceStr definition begin index)
        | _ =>
          pure ()
      else
        start := start.orElse fun _ => some index
  match start with
  | some begin =>
    words := words.push (Rs.sliceStr definition begin (Rs.slen definition))
  | _ =>
    pure ()
  return words

@[nospecialize] def Gen.bin.cs2cs.strip_datum {α : Type} [Num α] (definition : String) : String := Id.run do
  let mut parts : (Array String) := #[]
  for token in (Gen.bin.cs2cs.raw_words (α := α)) definition do
    let bare := Rs.trimStartMatches token (Rs.pChar '+')
    if ((((Rs.startsWith bare (Rs.pStr "towgs84=")) = true) ∨ (bare = "towgs84")) ∨ ((Rs.startsWith bare (Rs.pStr "nadgrids=")) = true)) ∨ (bare = "nadgrids") then
      continue
    match Rs.stripPrefix bare (Rs.pStr "datum=") with
    | some name =>
      match (Gen.bin.cs2cs.datum_ellipsoid (α := α)) name with
      | some ellps =>
        parts := parts.push ("+ellps=" ++ ellps)
      | _ =>
        pure ()
      continue
    | _ =>
      pure ()
    parts := parts.push token
  return Rs.join parts " "

@[nospecialize] def Gen.bin.cs2cs.SidePair.open' {α : Type} [Num α] (source : String) (target : String) : (Except String (Gen.bin.cs2cs.SidePair α)) := do
  let source_def := if (((Gen.bin.cs2cs.names_datum (α := α)) source) = true) ∧ (¬ (((Gen.bin.cs2cs.names_datum (α := α)) target) = true)) then ((Gen.bin.cs2cs.strip_datum (α := α)) source) else source
  let target_def := if (((Gen.bin.cs2cs.names_datum (α := α)) target) = true) ∧ (¬ (((Gen.bin.cs2cs.names_datum (α := α)) source) = true)) then ((Gen.bin.cs2cs.strip_datum (α := α)) target) else target
  let t'1 ← (Gen.bin.cs2cs.open_side (α := α)) source_def
  let (source_op, src_scale, src_geoc) := t'1
  let t'2 ← (Gen.bin.cs2cs.open_side (α := α)) target_def
  let (target_op, dst_scale, dst_geoc) := t'2
  return ({ src_has_height := ((Gen.bin.cs2cs.has_height (α := α)) source_def) || (Gen.engine.Operation.computes_height (α := α) source_op), dst_has_height := ((Gen.bin.cs2cs.has_height (α := α)) target_def) || (Gen.engine.Operation.computes_height (α := α) target_op), source := source_op, target := target_op, src_scale := src_scale, dst_scale := dst_scale, src_geoc := src_geoc, dst_geoc := dst_geoc } : (Gen.bin.cs2cs.SidePair α))

@[nospecialize] def Gen.bin.cs2cs.epsg_token {α : Type} [Num α] (text : String) : Bool := Id.run do
  let text'1 := Rs.trim text
  let some (auth, code) := Rs.splitOnce text'1 (Rs.pChar ':')
    | return false
  return ((Rs.eqIgnoreCase auth "EPSG") && (!code.isEmpty)) && ((Rs.split code (Rs.pChar '+')).all (fun (part : String) => (!part.isEmpty) && ((Rs.chars part).all (fun (ch : Char) => Rs.isDigit (Rs.cp ch)))))

@[nospecialize] def Gen.bin.cs2cs.canonical_side {α : Type} [Num α] (text : String) : String := Id.run do
  if (((Gen.bin.cs2cs.epsg_token (α := α)) text) = true) ∨ (((Gen.bin.cs2cs.projish (α := α)) text) = true) then
    return text
  let .ok db := Gen.iso19111.factory.DatabaseContext.create (α := α)
    | return text
  match (Gen.iso19111.json.epsg_identity (α := α)) text db with
  | .ok (some identity) =>
    return identity
  | .ok none =>
    return (((Gen.iso19111.json.create_from_user_input (α := α)) text db).bind (fun (crs : (Gen.iso19111.model.Crs α)) => Gen.iso19111.model.Crs.export_to_proj_string (α := α) crs)).toOption.getD text
  | .error _ =>
    return text

@[nospecialize] def Gen.bin.cs2cs.init_side_as_code {α : Type} [Num α] (text : String) : String := Id.run do
  let trimmed := Rs.trim text
  let some rest := (Rs.stripPrefix trimmed (Rs.pStr "+init=")).or (Rs.stripPrefix trimmed (Rs.pStr "init="))
    | return text
  let some (auth, code) := Rs.splitOnce rest (Rs.pChar ':')
    | return text
  let auth_upper := Rs.upper auth
  if ((auth_upper = "IGNF") ∧ (¬ (code.isEmpty = true))) ∧ (((Rs.chars code).all (fun (ch : Char) => (Rs.isAlnum (Rs.cp ch)) || (decide (ch = '_')))) = true) then
    return auth_upper ++ ":" ++ code
  else
    return text

@[nospecialize] def Gen.bin.cs2cs.iso_selection {α : Type} [Num α] (iso_source : String) (iso_target : String) (promotion : Gen.bin.cs2cs.Promotion) (request : (Gen.iso19111.select.SelectionRequest α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.select.Selection α)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.create (α := α)
  let db := t'1
  let read := (fun (text : String) => (do
          let t'2 ← (Gen.iso19111.json.create_from_user_input_with_init_rules (α := α)) text db Gen.iso19111.json.InitRules.Proj4
          let crs := t'2
          return match promotion with | Gen.bin.cs2cs.Promotion.Off => crs | Gen.bin.cs2cs.Promotion.To3d => Gen.iso19111.model.Crs.promote_to_3d (α := α) crs (some db)))
  let t'3 ← read iso_source
  let t'4 ← read iso_target
  let (source, target) := (t'3, t'4)
  (Gen.iso19111.select.select_alternatives_for_crs (α := α)) db source target (iso_source, iso_target) request

@[nospecialize] def Gen.bin.cs2cs.iso_serves_pair {α : Type} [Num α] (source : String) (target : String) : Bool :=
  (let FLAGS : (Array String) := #["approx", "over", "lon_wrap"]; #[source, target].all (fun (side : String) => (!((Gen.bin.cs2cs.projish (α := α)) side)) || ((!(Rs.contains side (Rs.pChar '"'))) && (!(FLAGS.any (fun (flag : String) => (Rs.words side).any (fun (token : String) => (let bare := Rs.trimStartMatches token (Rs.pChar '+'); (decide (bare = flag)) || (Rs.startsWith bare (Rs.pStr (flag ++ "=")))))))))))

@[nospecialize] def Gen.bin.cs2cs.policy_of {α : Type} [Num α] (only_best : (Option Bool)) : Gen.iso19111.alternatives.BestPolicy :=
  match only_best with | none => Gen.iso19111.alternatives.BestPolicy.Warn | some true => Gen.iso19111.alternatives.BestPolicy.Error | some false => Gen.iso19111.alternatives.BestPolicy.Discard

@[nospecialize] def Gen.bin.cs2cs.atoi {α : Type} [Num α] (text : String) : Int := Id.run do
  let bytes := Rs.bytes text
  let mut i := (0 : Int)
  let mut sign := (1 : Int)
  if (Rs.getO bytes 0) = (some (43 : Int)) then
    i := (1 : Int)
  else
    if (Rs.getO bytes 0) = (some (45 : Int)) then
      sign := (-1 : Int)
      i := (1 : Int)
  let mut value := (0 : Int)
  let mut any := false
  for _ in [0:Rs.loopFuel] do
    if ¬ ((i < (Int.ofNat bytes.size)) ∧ ((Rs.isDigit (Rs.idx bytes i)) = true)) then break
    any := true
    value := Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) ((Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) (value * (10 : Int)))) + ((Rs.idx bytes i) - (48 : Int))))
    i := i + (1 : Int)
  if any = true then
    return value * sign
  else
    return (0 : Int)

@[nospecialize] def Gen.bin.cs2cs.debug_level_of {α : Type} [Num α] (value : String) : (Option Int) :=
  if (Rs.eqIgnoreCase value "ON") = true then (some (2 : Int)) else (if (Rs.eqIgnoreCase value "OFF") = true then (some (1 : Int)) else (if ((Rs.startsWith value (Rs.pChar '-')) = true) ∨ ((Rs.startsWith value (Rs.pFn (fun (c : Char) => Rs.isDigit (Rs.cp c)))) = true) then (let level := (Gen.bin.cs2cs.atoi (α := α)) value; some (if level ≥ (-3 : Int) then level else (3 : Int))) else none))

@[nospecialize] def Gen.bin.cs2cs.known_debug_level {α : Type} [Num α] : Int :=
  match (Gen.outside.var (α := α)) "PROJ_DEBUG" with | .error _ => (1 : Int) | .ok value => ((Gen.bin.cs2cs.debug_level_of (α := α)) value).getD (1 : Int)

@[nospecialize] def Gen.bin.cs2cs.print_line {α : Type} [Num α] (line : Gen.iso19111.alternatives.LogLine) (err_stream : Gen.outside.Sink) : Gen.outside.Sink := Id.run do
  let mut err_stream := err_stream
  let needed := match line.level with | Gen.iso19111.alternatives.LogLevel.Error => (1 : Int) | Gen.iso19111.alternatives.LogLevel.Debug => (2 : Int)
  if (Gen.bin.cs2cs.known_debug_level (α := α)) ≥ needed then
    let t'2 := Gen.outside.Sink.print (α := α) err_stream (line.text ++ "\n")
    err_stream := t'2
  return err_stream

@[nospecialize] def Gen.bin.cs2cs.logged_failing {α : Type} [Num α] (message : String) (log : Gen.iso19111.select.PipelineLog) (err_stream : Gen.outside.Sink) : ((Gen.bin.cs2cs.Engine α) × Gen.outside.Sink) := Id.run do
  let mut err_stream := err_stream
  for line in log.creation do
    let t'2 := Gen.bin.cs2cs.print_line (α := α) line err_stream
    err_stream := t'2
  if log.first_use.isNone = true then
    return (Gen.bin.cs2cs.Engine.Failing message, err_stream)
  else
    return (Gen.bin.cs2cs.Engine.LoggedFailing ({ message := message, log := log, used := false } : Gen.bin.cs2cs.LoggedFailing), err_stream)

@[nospecialize] def Gen.bin.cs2cs.logged_pipe {α : Type} [Num α] (pipe : (Gen.engine.CrsPipeline α)) (log : Gen.iso19111.select.PipelineLog) (err_stream : Gen.outside.Sink) : ((Gen.bin.cs2cs.Engine α) × Gen.outside.Sink) := Id.run do
  let mut err_stream := err_stream
  for line in log.creation do
    let t'2 := Gen.bin.cs2cs.print_line (α := α) line err_stream
    err_stream := t'2
  if log.first_use.isNone = true then
    return (Gen.bin.cs2cs.Engine.Pipe pipe, err_stream)
  else
    return (Gen.bin.cs2cs.Engine.Logged ({ pipe := pipe, log := log, used := false } : (Gen.bin.cs2cs.LoggedPipe α)), err_stream)

@[nospecialize] def Gen.bin.cs2cs.only_best_mode {α : Type} [Num α] (only_best : (Option Bool)) : Gen.iso19111.select.OnlyBest :=
  match only_best with | none => Gen.iso19111.select.OnlyBest.Unset | some true => Gen.iso19111.select.OnlyBest.On | some false => Gen.iso19111.select.OnlyBest.Discard

@[nospecialize] def Gen.bin.cs2cs.refused {α : Type} [Num α] (message : String) : Gen.bin.cs2cs.InitError :=
  Gen.bin.cs2cs.InitError.Grid (message ++ "\n\ncannot initialize transformation\ncause: File not found or invalid")

@[nospecialize] def Gen.bin.cs2cs.select_pipeline {α : Type} [Num α] (source : String) (target : String) (only_best : (Option Bool)) (authority : String) (err_stream : Gen.outside.Sink) : (Except (Gen.bin.cs2cs.InitError × Gen.outside.Sink) ((Gen.bin.cs2cs.Engine α) × Gen.outside.Sink)) := do
  let mut err_stream := err_stream
  let mode := (Gen.bin.cs2cs.only_best_mode (α := α)) only_best
  let t'1 ← Except.mapError (fun e => (e, err_stream)) (Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.bin.cs2cs.InitError.Cause ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) ((Gen.iso19111.select.best_pipeline_logged_with_authority (α := α)) source target mode (Gen.iso19111.select.CandidateFilter.NONE (α := α) : (Gen.iso19111.select.CandidateFilter α)) authority))
  let (best, log) := t'1
  match best with
  | Gen.iso19111.select.BestOperation.Pipeline definition lat_or_northing_first _ _ _ =>
    let t'3 ← Except.mapError (fun e => (e, err_stream)) (Except.mapError (fun (error : Gen.engine.CreateError) => Gen.bin.cs2cs.InitError.Cause ((Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")) ((Gen.engine.Operation.create (α := α)) definition))
    let operation := t'3
    let (t'4, t'5) := Gen.bin.cs2cs.logged_pipe (α := α) ({ operation := operation, lat_or_northing_first := lat_or_northing_first } : (Gen.engine.CrsPipeline α)) log err_stream
    err_stream := t'5
    return (t'4, err_stream)
  | Gen.iso19111.select.BestOperation.MissingGrid message =>
    let (t'7, t'8) := Gen.bin.cs2cs.logged_failing (α := α) message log err_stream
    err_stream := t'8
    return (t'7, err_stream)
  | Gen.iso19111.select.BestOperation.Refused message =>
    throw ((Gen.bin.cs2cs.refused (α := α)) message, err_stream)

@[nospecialize] def Gen.bin.cs2cs.select_pipeline_filtered {α : Type} [Num α] (source : String) (target : String) (only_best : (Option Bool)) (filter : (Gen.iso19111.select.CandidateFilter α)) (authority : String) (err_stream : Gen.outside.Sink) : (Except (Gen.bin.cs2cs.InitError × Gen.outside.Sink) ((Gen.bin.cs2cs.Engine α) × Gen.outside.Sink)) := do
  let mut err_stream := err_stream
  let mode := (Gen.bin.cs2cs.only_best_mode (α := α)) only_best
  let t'1 ← Except.mapError (fun e => (e, err_stream)) (Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.bin.cs2cs.InitError.Cause "(null)") ((Gen.iso19111.select.best_pipeline_logged_with_authority (α := α)) source target mode filter authority))
  let (best, log) := t'1
  let t'2 := best
  match t'2 with
  | Gen.iso19111.select.BestOperation.Pipeline definition lat_or_northing_first _ _ _ =>
    let t'4 ← Except.mapError (fun e => (e, err_stream)) (Except.mapError (fun (error : Gen.engine.CreateError) => Gen.bin.cs2cs.InitError.Cause ((Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")) ((Gen.engine.Operation.create (α := α)) definition))
    let operation := t'4
    let (t'5, t'6) := Gen.bin.cs2cs.logged_pipe (α := α) ({ operation := operation, lat_or_northing_first := lat_or_northing_first } : (Gen.engine.CrsPipeline α)) log err_stream
    err_stream := t'6
    return (t'5, err_stream)
  | Gen.iso19111.select.BestOperation.MissingGrid message =>
    if ((filter.ballpark = Gen.iso19111.select.Ballpark.Forbidden) ∧ (only_best = (some true))) then
      throw (Gen.bin.cs2cs.InitError.Grid (message ++ "\n\ncannot initialize transformation\ncause: File not found or invalid"), err_stream)
    else
      match t'2 with
      | Gen.iso19111.select.BestOperation.MissingGrid message =>
        let (t'9, t'10) := Gen.bin.cs2cs.logged_failing (α := α) message log err_stream
        err_stream := t'10
        return (t'9, err_stream)
      | Gen.iso19111.select.BestOperation.Refused message =>
        throw ((Gen.bin.cs2cs.refused (α := α)) message, err_stream)
      | _ =>
        throw (default, err_stream)
  | _ =>
    match t'2 with
    | Gen.iso19111.select.BestOperation.MissingGrid message =>
      let (t'13, t'14) := Gen.bin.cs2cs.logged_failing (α := α) message log err_stream
      err_stream := t'14
      return (t'13, err_stream)
    | Gen.iso19111.select.BestOperation.Refused message =>
      throw ((Gen.bin.cs2cs.refused (α := α)) message, err_stream)
    | _ =>
      throw (default, err_stream)

@[nospecialize] def Gen.bin.cs2cs.single_engine {α : Type} [Num α] (best : (Gen.iso19111.select.BestOperation α)) (only_best : (Option Bool)) : (Except Gen.bin.cs2cs.InitError (Gen.bin.cs2cs.Engine α)) := do
  match best with
  | Gen.iso19111.select.BestOperation.Pipeline definition lat_or_northing_first _ _ _ =>
    let t'2 ← Except.mapError (fun (error : Gen.engine.CreateError) => Gen.bin.cs2cs.InitError.Cause ((Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")) ((Gen.engine.Operation.create (α := α)) definition)
    let operation := t'2
    return Gen.bin.cs2cs.Engine.Pipe ({ operation := operation, lat_or_northing_first := lat_or_northing_first } : (Gen.engine.CrsPipeline α))
  | Gen.iso19111.select.BestOperation.MissingGrid message =>
    if only_best = (some true) then
      throw ((Gen.bin.cs2cs.refused (α := α)) message)
    return match only_best with | none => Gen.bin.cs2cs.Engine.Unavailable | some _ => Gen.bin.cs2cs.Engine.Failing message
  | Gen.iso19111.select.BestOperation.Refused message =>
    throw ((Gen.bin.cs2cs.refused (α := α)) message)

@[nospecialize] def Gen.bin.cs2cs.build_engine {α : Type} [Num α] (pair : (Gen.bin.cs2cs.Pair α)) (area : (Option (Gen.proj.Area α))) (area_name : (Option String)) (only_best : (Option Bool)) (filter : (Gen.iso19111.select.CandidateFilter α)) (authority : (Option String)) (err_stream : Gen.outside.Sink) : (Except (Gen.bin.cs2cs.InitError × Gen.outside.Sink) ((Gen.bin.cs2cs.BuiltEngine α) × Gen.outside.Sink)) := do
  let mut err_stream := err_stream
  let { source := source, target := target, promotion := promotion, epochs := epochs } := pair
  let authority'1 := authority.getD ""
  let mut iso := Gen.bin.cs2cs.IsoStatus.NotTried
  let iso_source := (Gen.bin.cs2cs.init_side_as_code (α := α)) source
  let iso_target := (Gen.bin.cs2cs.init_side_as_code (α := α)) target
  let mut t'2 : (Option (Gen.iso19111.model.ObjectDomain α)) := default
  match (area, area_name) with
  | (some area'3, name) =>
    let named := name.bind (Gen.iso19111.select.area_of_interest_from_name (α := α))
    match named with
    | some domain =>
      t'2 := some domain
    | none =>
      match (Gen.iso19111.model.BoundingBox.create (α := α)) area'3.west area'3.south area'3.east area'3.north with
      | .ok bbox =>
        t'2 := some ((Gen.iso19111.model.ObjectDomain.from_bounding_box (α := α)) bbox)
      | .error error =>
        throw (Gen.bin.cs2cs.InitError.Cause ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD ""), err_stream)
  | (none, _) =>
    t'2 := none
  let area_domain := t'2
  if ((Gen.bin.cs2cs.iso_serves_pair (α := α)) source target) = true then
    match (Gen.bin.cs2cs.iso_selection (α := α)) iso_source iso_target promotion ({ policy := (Gen.bin.cs2cs.policy_of (α := α)) only_best, filter := filter, authority := authority'1, area := area_domain, epochs := epochs } : (Gen.iso19111.select.SelectionRequest α)) with
    | .ok (Gen.iso19111.select.Selection.Several alternatives) =>
      for line in Gen.iso19111.alternatives.Alternatives.creation_log (α := α) alternatives do
        let t'7 := Gen.bin.cs2cs.print_line (α := α) line err_stream
        err_stream := t'7
      return (({ engine := Gen.bin.cs2cs.Engine.Alternatives alternatives, path := Gen.bin.cs2cs.BuildPath.Iso, iso := iso } : (Gen.bin.cs2cs.BuiltEngine α)), err_stream)
    | .ok (Gen.iso19111.select.Selection.Single best) =>
      let t'8 ← Except.mapError (fun e => (e, err_stream)) (Except.map (fun (engine : (Gen.bin.cs2cs.Engine α)) => ({ engine := engine, path := Gen.bin.cs2cs.BuildPath.Iso, iso := iso } : (Gen.bin.cs2cs.BuiltEngine α))) ((Gen.bin.cs2cs.single_engine (α := α)) best only_best))
      return (t'8, err_stream)
    | .error error =>
      iso := Gen.bin.cs2cs.IsoStatus.Failed ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")
    if (Gen.iso19111.select.CandidateFilter.beq (α := α) filter (Gen.iso19111.select.CandidateFilter.NONE (α := α) : (Gen.iso19111.select.CandidateFilter α))) = false then
      let t'11 := Gen.bin.cs2cs.select_pipeline_filtered (α := α) iso_source iso_target only_best filter authority'1 err_stream
      match t'11 with
      | .ok (t'9, t'10) =>
        err_stream := t'10
      | .error (_, t'10) =>
        err_stream := t'10
      let t'12 ← Except.mapError (fun e => (e, err_stream)) (Except.map (fun (engine : (Gen.bin.cs2cs.Engine α)) => ({ engine := engine, path := Gen.bin.cs2cs.BuildPath.Iso, iso := iso } : (Gen.bin.cs2cs.BuiltEngine α))) (Except.map (fun x => x.1) (Except.mapError (fun e => e.1) t'11)))
      return (t'12, err_stream)
    let t'15 := Gen.bin.cs2cs.select_pipeline (α := α) iso_source iso_target only_best authority'1 err_stream
    match t'15 with
    | .ok (t'13, t'14) =>
      err_stream := t'14
    | .error (_, t'14) =>
      err_stream := t'14
    let t'16 := Except.map (fun x => x.1) (Except.mapError (fun e => e.1) t'15)
    match t'16 with
    | .ok engine =>
      return (({ engine := engine, path := Gen.bin.cs2cs.BuildPath.Iso, iso := iso } : (Gen.bin.cs2cs.BuiltEngine α)), err_stream)
    | .error part__17 =>
      if ((match part__17 with | Gen.bin.cs2cs.InitError.Grid _ => true | _ => false) = true) then
        let refusal := part__17
        throw (refusal, err_stream)
      else
        match t'16 with
        | .error (Gen.bin.cs2cs.InitError.Cause error) =>
          iso := Gen.bin.cs2cs.IsoStatus.Failed error
        | _ =>
          throw (default, err_stream)
    | _ =>
      match t'16 with
      | .error (Gen.bin.cs2cs.InitError.Cause error) =>
        iso := Gen.bin.cs2cs.IsoStatus.Failed error
      | _ =>
        throw (default, err_stream)
  let source'18 := (Gen.bin.cs2cs.canonical_side (α := α)) source
  let target'19 := (Gen.bin.cs2cs.canonical_side (α := α)) target
  if (((Gen.bin.cs2cs.projish (α := α)) source'18) = true) ∧ (((Gen.bin.cs2cs.projish (α := α)) target'19) = true) then
    let t'21 ← Except.mapError (fun e => (e, err_stream)) (Except.mapError Gen.bin.cs2cs.InitError.Cause (Except.map (fun (pair'20 : (Gen.bin.cs2cs.SidePair α)) => ({ engine := Gen.bin.cs2cs.Engine.Pair pair'20, path := Gen.bin.cs2cs.BuildPath.SidePair, iso := iso } : (Gen.bin.cs2cs.BuiltEngine α))) ((Gen.bin.cs2cs.SidePair.open' (α := α)) source'18 target'19)))
    return (t'21, err_stream)
  let catalog := Gen.bin.cs2cs.Catalog.open' (α := α)
  let swap_in := (Gen.bin.cs2cs.Catalog.layout (α := α) catalog source'18).lat_first
  let swap_out := (Gen.bin.cs2cs.Catalog.layout (α := α) catalog target'19).lat_first
  let t'22 ← Except.mapError (fun e => (e, err_stream)) (Except.mapError (fun (error : Gen.proj.ProjCreateError) => Gen.bin.cs2cs.InitError.Cause ((Gen.proj.ProjCreateError.fmt (α := α) error "").toOption.getD "")) (Except.map (fun (proj : (Gen.proj.Proj α)) => ({ engine := Gen.bin.cs2cs.Engine.Facade ({ proj := proj, swap_in := swap_in, swap_out := swap_out } : (Gen.bin.cs2cs.FacadeAxes α)), path := Gen.bin.cs2cs.BuildPath.Facade, iso := iso } : (Gen.bin.cs2cs.BuiltEngine α))) ((Gen.proj.Proj.new_known_crs (α := α)) source'18 target'19 area)))
  return (t'22, err_stream)

@[nospecialize] def Gen.bin.cs2cs.epoch_on_side {α : Type} [Num α] (definition : String) (epoch : α) : (Except String Unit) := do
  let t'1 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Gen.iso19111.factory.DatabaseContext.create (α := α))
  let db := t'1
  let t'2 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") ((Gen.iso19111.json.create_from_user_input (α := α)) ((Gen.iso19111.factory.add_type_crs_if_needed (α := α)) definition) db)
  let crs := t'2
  Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Except.map (fun (_ : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) => ()) ((Gen.iso19111.coordinate_metadata.CoordinateMetadata.create (α := α)) crs epoch db))

@[nospecialize] def Gen.bin.cs2cs.fail {α : Type} [Num α] (code : Int) (message : String) : Gen.bin.cs2cs.AppError :=
  ({ code := code, message := message, plain := false } : Gen.bin.cs2cs.AppError)

@[nospecialize] def Gen.bin.cs2cs.refused_side {α : Type} [Num α] (side : String) (cause : String) (err_stream : Gen.outside.Sink) : (Gen.bin.cs2cs.AppError × Gen.outside.Sink) := Id.run do
  let mut err_stream := err_stream
  let t'2 := Gen.outside.Sink.print (α := α) err_stream ("proj_coordinate_metadata_create: " ++ cause ++ "\n")
  err_stream := t'2
  return ((Gen.bin.cs2cs.fail (α := α)) (3 : Int) ("cannot instantiate " ++ side ++ " coordinate system"), err_stream)

@[nospecialize] def Gen.bin.cs2cs.dated_side {α : Type} [Num α] (side : String) (definition : String) (option : (Option α)) (err_stream : Gen.outside.Sink) : (Except (Gen.bin.cs2cs.AppError × Gen.outside.Sink) ((String × (Option α)) × Gen.outside.Sink)) := do
  let mut err_stream := err_stream
  match ((Gen.bin.cs2cs.dated_text (α := α)) definition, option) with
  | (some _, some _) =>
    let (t'1, t'2) := Gen.bin.cs2cs.refused_side (α := α) side "Object is not a CRS" err_stream
    err_stream := t'2
    let error := t'1
    throw (error, err_stream)
  | (some (text, epoch), none) =>
    return ((text, some epoch), err_stream)
  | (none, some epoch) =>
    match (Gen.bin.cs2cs.epoch_on_side (α := α)) definition epoch with
    | .error cause =>
      let (t'3, t'4) := Gen.bin.cs2cs.refused_side (α := α) side cause err_stream
      err_stream := t'4
      let error := t'3
      throw (error, err_stream)
    | _ =>
      pure ()
    return ((definition, some epoch), err_stream)
  | (none, none) =>
    return ((definition, none), err_stream)

@[nospecialize] def Gen.bin.cs2cs.default_only_best {α : Type} [Num α] : (Option Bool) :=
  match Gen.iso19111.select.only_best_default (α := α) with | Gen.iso19111.select.OnlyBest.On => some true | Gen.iso19111.select.OnlyBest.Discard => some false | Gen.iso19111.select.OnlyBest.Off | Gen.iso19111.select.OnlyBest.Unset => none

@[nospecialize] def Gen.bin.cs2cs.exit_code {α : Type} [Num α] (code : Int) : Int :=
  (if 0 ≤ code ∧ code ≤ (2 ^ 8 - 1) then Except.ok code else Except.error ()).toOption.getD (1 : Int)

@[nospecialize] def Gen.bin.cs2cs.is_3d_crs {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  match crs with | Gen.iso19111.model.Crs.Compound _ => true | Gen.iso19111.model.Crs.Geographic geographic => decide ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (3 : Int)) | Gen.iso19111.model.Crs.Geodetic geodetic => decide ((Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.GeodeticCRS.coordinate_system (α := α) geodetic)).size) = (3 : Int)) | Gen.iso19111.model.Crs.Projected projected => decide ((Int.ofNat (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected)).size) = (3 : Int)) | Gen.iso19111.model.Crs.DerivedProjected derived => decide ((Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.DerivedProjectedCRS.coordinate_system' (α := α) derived)).size) = (3 : Int)) | _ => false

@[nospecialize] def Gen.bin.cs2cs.geoid_without_height {α : Type} [Num α] (source : String) (target : String) : String := Id.run do
  let has_geoid := fun (text : String) => (Rs.words text).any (fun (token : String) => Rs.startsWith (Rs.trimStartMatches token (Rs.pChar '+')) (Rs.pStr "geoidgrids="))
  if (¬ ((has_geoid target) = true)) ∨ (((Gen.bin.cs2cs.has_height (α := α)) source) = true) then
    return target
  let authority_text := Option.map (fun ((auth, code) : (String × String)) => auth ++ ":" ++ code) ((Gen.bin.cs2cs.init_authority (α := α)) source)
  let source_is_3d := ((authority_text.bind (fun (text : String) => (do
          let t'1 ← (Gen.iso19111.factory.DatabaseContext.create (α := α)).toOption
          let db := t'1
          Option.map (fun (crs : (Gen.iso19111.model.Crs α)) => (Gen.bin.cs2cs.is_3d_crs (α := α)) crs) ((Gen.iso19111.json.create_from_user_input (α := α)) text db).toOption))).getD false)
  if source_is_3d = true then
    return target
  return Rs.join ((Rs.words target).filter (fun (token : String) => !(Rs.startsWith (Rs.trimStartMatches token (Rs.pChar '+')) (Rs.pStr "geoidgrids=")))) " "

inductive Gen.bin.cs2cs.Cluster where
  | Stay
  | List
deriving Inhabited, Repr, DecidableEq
def Gen.bin.cs2cs.Cluster.toIdx : Gen.bin.cs2cs.Cluster → Int
  | .Stay => 0
  | .List => 1

@[nospecialize] def Gen.bin.cs2cs.cluster {α : Type} [Num α] (arg : String) (i : Int) (args : (Array String)) (opts : (Gen.bin.cs2cs.Options α)) (raw_fmt : (Option String)) : (Except (Gen.bin.cs2cs.AppError × Int × (Gen.bin.cs2cs.Options α) × (Option String)) (Gen.bin.cs2cs.Cluster × Int × (Gen.bin.cs2cs.Options α) × (Option String))) := do
  let mut i := i
  let mut opts := opts
  let mut raw_fmt := raw_fmt
  let chars := Rs.chars arg
  let mut j := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    j := j + (1 : Int)
    if j ≥ (Int.ofNat chars.size) then
      if arg = "-" then
        opts := ({ opts with files := opts.files.push "-" } : (Gen.bin.cs2cs.Options α))
      break
    match Rs.idx chars j with
    | 'v' =>
      let t'3 := j
      opts := ({ opts with monitor := true } : (Gen.bin.cs2cs.Options α))
    | 'I' =>
      let t'6 := j
      opts := ({ opts with inverse := true } : (Gen.bin.cs2cs.Options α))
    | 'E' =>
      let t'9 := j
      opts := ({ opts with echo := true } : (Gen.bin.cs2cs.Options α))
    | 'r' =>
      let t'12 := j
      opts := ({ opts with reverse_in := true } : (Gen.bin.cs2cs.Options α))
    | 's' =>
      let t'15 := j
      opts := ({ opts with reverse_out := true } : (Gen.bin.cs2cs.Options α))
    | 't' =>
      let t'18 := j
      let some tag := Rs.getO chars (j + (1 : Int))
        | throw ((Gen.bin.cs2cs.fail (α := α)) (1 : Int) "missing -t col. 1 tag", i, opts, raw_fmt)
      opts := ({ opts with tag := tag } : (Gen.bin.cs2cs.Options α))
      j := j + (1 : Int)
    | 'l' =>
      let t'21 := j
      let next := (Rs.getO chars (j + (1 : Int))).getD '\x00'
      if (next = '\x00') ∨ ((decide ((next = 'p') ∨ (next = 'P') ∨ (next = '=') ∨ (next = 'e') ∨ (next = 'u') ∨ (next = 'm'))) = true) then
        opts := ({ opts with list := true } : (Gen.bin.cs2cs.Options α))
        return (Gen.bin.cs2cs.Cluster.List, i, opts, raw_fmt)
      throw ((Gen.bin.cs2cs.fail (α := α)) (1 : Int) ("invalid list option: l" ++ (String.singleton next)), i, opts, raw_fmt)
    | 'e' =>
      let t'24 := j
      i := i + (1 : Int)
      let t'25 ← Except.mapError (fun e => (e, i, opts, raw_fmt)) (Rs.okOr (Rs.getO args i) ((Gen.bin.cs2cs.fail (α := α)) (1 : Int) "missing argument for -e"))
      let value := t'25
      opts := ({ opts with error_text := value } : (Gen.bin.cs2cs.Options α))
      break
    | 'W' | 'w' =>
      let t'28 := j
      let digit := (Rs.getO chars (j + (1 : Int))).getD '\x00'
      let after := (Rs.getO chars (j + (2 : Int))).getD '\x00'
      if (((Rs.isDigit (Rs.cp digit)) = true) ∧ (digit ≤ '8')) ∧ ((after = '\x00') ∨ (¬ ((Rs.isDigit (Rs.cp after)) = true))) then
        opts := ({ opts with dms_fract := (if (-(2 ^ 31)) ≤ ((Rs.toDigit digit (10 : Int)).getD (0 : Int)) ∧ ((Rs.toDigit digit (10 : Int)).getD (0 : Int)) ≤ (2 ^ 31 - 1) then Except.ok ((Rs.toDigit digit (10 : Int)).getD (0 : Int)) else Except.error ()).toOption.getD (0 : Int) } : (Gen.bin.cs2cs.Options α))
        opts := ({ opts with dms_wide := decide ((Rs.idx chars j) = 'W') } : (Gen.bin.cs2cs.Options α))
        j := j + (1 : Int)
      else
        throw ((Gen.bin.cs2cs.fail (α := α)) (1 : Int) "-W argument missing or not in range [0,8]", i, opts, raw_fmt)
    | 'f' =>
      let t'31 := j
      i := i + (1 : Int)
      let t'32 ← Except.mapError (fun e => (e, i, opts, raw_fmt)) (Rs.okOr (Rs.getO args i) ((Gen.bin.cs2cs.fail (α := α)) (1 : Int) "missing argument for -f"))
      let value := t'32
      raw_fmt := some value
      break
    | 'D' =>
      let t'35 := j
      i := i + (1 : Int)
      let t'36 ← Except.mapError (fun e => (e, i, opts, raw_fmt)) (Rs.okOr (Rs.getO args i) ((Gen.bin.cs2cs.fail (α := α)) (1 : Int) "missing argument for -D"))
      let value := t'36
      opts := ({ opts with debug_level := some ((Gen.bin.cs2cs.atoi (α := α)) value) } : (Gen.bin.cs2cs.Options α))
      break
    | 'd' =>
      let t'39 := j
      i := i + (1 : Int)
      let t'40 ← Except.mapError (fun e => (e, i, opts, raw_fmt)) (Rs.okOr (Rs.getO args i) ((Gen.bin.cs2cs.fail (α := α)) (1 : Int) "missing argument for -d"))
      let value := t'40
      let digits := (Gen.bin.cs2cs.atoi (α := α)) value
      raw_fmt := some ("%." ++ (toString digits) ++ "f")
      break
    | other =>
      let t'43 := j
      throw ((Gen.bin.cs2cs.fail (α := α)) (1 : Int) ("invalid option: -" ++ (String.singleton other)), i, opts, raw_fmt)
  return (Gen.bin.cs2cs.Cluster.Stay, i, opts, raw_fmt)

@[nospecialize] def Gen.bin.cs2cs.parse_inf_nan {α : Type} [Num α] (text : String) : (Option (α × Int)) := Id.run do
  let lower := Rs.lower text
  let (sign, rest, sign_len) := match Rs.stripPrefix lower (Rs.pChar '-') with | some rest => ((-1.0 : α), rest, (1 : Int)) | _ => (match Rs.stripPrefix lower (Rs.pChar '+') with | some rest => ((1.0 : α), rest, (1 : Int)) | _ => ((1.0 : α), lower, (0 : Int)))
  match Rs.stripPrefix rest (Rs.pStr "infinity") with
  | some rest'1 =>
    return some (sign * (Num.infinity : α), sign_len + (Rs.slen "infinity"))
  | _ =>
    pure ()
  if (Rs.startsWith rest (Rs.pStr "inf")) = true then
    return some (sign * (Num.infinity : α), sign_len + (3 : Int))
  if (Rs.startsWith rest (Rs.pStr "nan")) = true then
    return some ((Num.nan : α), sign_len + (3 : Int))
  return none

@[nospecialize] def Gen.bin.cs2cs.strtod_strict {α : Type} [Num α] (text : String) : (α × Int) := Id.run do
  let bytes := Rs.bytes text
  let mut i := (0 : Int)
  if ((Rs.getO bytes 0) = (some (43 : Int))) ∨ ((Rs.getO bytes 0) = (some (45 : Int))) then
    i := (1 : Int)
  let mut saw_digit := false
  let mut saw_dot := false
  for _ in [0:Rs.loopFuel] do
    if ¬ (i < (Int.ofNat bytes.size)) then break
    let t'1 := Rs.idx bytes i
    let part__2 := t'1
    if ((48 : Int) ≤ part__2 ∧ part__2 ≤ (57 : Int)) then
      saw_digit := true
      i := i + (1 : Int)
    else
      match t'1 with
      | 46 =>
        let t'5 := i
        if (¬ (saw_dot = true)) then
          saw_dot := true
          i := i + (1 : Int)
        else
          match t'1 with
          | 101 | 69 =>
            let t'8 := i
            if (saw_digit = true) then
              let mark := i
              i := i + (1 : Int)
              if (i < (Int.ofNat bytes.size)) ∧ (((Rs.idx bytes i) = (43 : Int)) ∨ ((Rs.idx bytes i) = (45 : Int))) then
                i := i + (1 : Int)
              let exp := i
              for _ in [0:Rs.loopFuel] do
                if ¬ ((i < (Int.ofNat bytes.size)) ∧ ((Rs.isDigit (Rs.idx bytes i)) = true)) then break
                i := i + (1 : Int)
              if i = exp then
                i := mark
              break
            else
              match t'1 with
              | _ =>
                let t'11 := i
                break
          | _ =>
            match t'1 with
            | _ =>
              let t'14 := i
              break
      | _ =>
        match t'1 with
        | 101 | 69 =>
          let t'17 := i
          if (saw_digit = true) then
            let mark := i
            i := i + (1 : Int)
            if (i < (Int.ofNat bytes.size)) ∧ (((Rs.idx bytes i) = (43 : Int)) ∨ ((Rs.idx bytes i) = (45 : Int))) then
              i := i + (1 : Int)
            let exp := i
            for _ in [0:Rs.loopFuel] do
              if ¬ ((i < (Int.ofNat bytes.size)) ∧ ((Rs.isDigit (Rs.idx bytes i)) = true)) then break
              i := i + (1 : Int)
            if i = exp then
              i := mark
            break
          else
            match t'1 with
            | _ =>
              let t'20 := i
              break
        | _ =>
          match t'1 with
          | _ =>
            let t'23 := i
            break
  if ¬ (saw_digit = true) then
    return ((0.0 : α), (0 : Int))
  let value := (Rs.parseF (Rs.sliceStr text 0 i) : Except Unit α).toOption.getD (Num.infinity : α)
  return (value, i)

@[nospecialize] def Gen.bin.cs2cs.strtod_full {α : Type} [Num α] (text : String) (start : Int) : (α × Int × Bool) := Id.run do
  let bytes := Rs.bytes text
  let mut i := start
  for _ in [0:Rs.loopFuel] do
    if ¬ ((i < (Int.ofNat bytes.size)) ∧ ((Rs.isAsciiWs (Rs.idx bytes i)) = true)) then break
    i := i + (1 : Int)
  if i ≥ (Int.ofNat bytes.size) then
    return ((0.0 : α), start, false)
  let (value, width) := (Gen.bin.cs2cs.strtod_strict (α := α)) (Rs.sliceStr text i (Rs.slen text))
  if width = (0 : Int) then
    match (Gen.bin.cs2cs.parse_inf_nan (α := α)) (Rs.sliceStr text i (Rs.slen text)) with
    | some (value'1, width'2) =>
      return (value'1, i + width'2, true)
    | _ =>
      pure ()
    return ((0.0 : α), start, false)
  return (value, i + width, true)

@[nospecialize] def Gen.bin.cs2cs.parse_locale_f64 {α : Type} [Num α] (text : String) : (Except String α) := do
  let (value, next, consumed) := (Gen.bin.cs2cs.strtod_full (α := α)) (Rs.trim text) (0 : Int)
  if ((¬ (consumed = true)) ∨ (next ≠ (Rs.slen (Rs.trim text)))) ∨ (¬ ((Num.isFinite value) = true)) then
    throw text
  return value

@[nospecialize] def Gen.bin.cs2cs.parse_bbox {α : Type} [Num α] (text : String) (err_stream : Gen.outside.Sink) : (Except (Gen.bin.cs2cs.AppError × Gen.outside.Sink) ((Gen.proj.Area α) × Gen.outside.Sink)) := do
  let mut err_stream := err_stream
  let parts := Rs.split text (Rs.pChar ',')
  if (Int.ofNat parts.size) ≠ (4 : Int) then
    throw ((Gen.bin.cs2cs.fail_plain (α := α)) (1 : Int) ("Incorrect number of values for option --bbox: " ++ text), err_stream)
  let mut values := Array.replicate (Int.toNat (4 : Int)) (0.0 : α)
  for (index, part) in parts.mapIdx fun k x => ((k : Int), x) do
    let t'1 ← Except.mapError (fun e => (e, err_stream)) (Except.mapError (fun (message : String) => (Gen.bin.cs2cs.fail_plain (α := α)) (1 : Int) ("Invalid value for option --bbox: " ++ text ++ ", " ++ message)) ((Gen.bin.cs2cs.parse_locale_f64 (α := α)) part))
    values := Rs.setIdx values index t'1
  let t'2 := values
  let west := Rs.idx t'2 0
  let south := Rs.idx t'2 1
  let east := Rs.idx t'2 2
  let north := Rs.idx t'2 3
  let MARGIN : α := (10.0 : α)
  if ((south < ((-90.0 : α) - MARGIN)) ∧ ((Num.abs west) ≤ (90.0 : α))) ∧ ((Num.abs east) ≤ (90.0 : α)) then
    let t'4 := Gen.outside.Sink.print (α := α) err_stream ("Warning: suspicious south latitude: " ++ (Num.disp south) ++ "\n")
    err_stream := t'4
  if ((north > ((90.0 : α) + MARGIN)) ∧ ((Num.abs west) ≤ (90.0 : α))) ∧ ((Num.abs east) ≤ (90.0 : α)) then
    let t'6 := Gen.outside.Sink.print (α := α) err_stream ("Warning: suspicious north latitude: " ++ (Num.disp north) ++ "\n")
    err_stream := t'6
  return ((Gen.proj.Area.new (α := α)) west south east north, err_stream)

@[nospecialize] def Gen.bin.cs2cs.parse_num_fmt {α : Type} [Num α] (fmt : String) : (Option Gen.bin.cs2cs.NumFmt) := do
  let bytes := Rs.bytes fmt
  if ((Rs.getO bytes 0) ≠ (some (37 : Int))) ∨ ((Int.ofNat bytes.size) < (2 : Int)) then
    return (← none)
  let mut i := (1 : Int)
  let mut t'1 : Bool := default
  if (Rs.getO bytes i) = (some (43 : Int)) then
    i := i + (1 : Int)
    t'1 := true
  else
    t'1 := false
  let plus := t'1
  let mut width : (Option Int) := none
  let mut zero_pad := false
  if ((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO bytes i)).getD false) = true then
    zero_pad := decide ((Rs.idx bytes i) = (48 : Int))
    let mut value := (0 : Int)
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO bytes i)).getD false) = true) then break
      value := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (value * (10 : Int)))) + ((Rs.idx bytes i) - (48 : Int))))
      if value > (1000 : Int) then
        return (← none)
      i := i + (1 : Int)
    width := some value
  let mut precision : (Option Int) := none
  if (Rs.getO bytes i) = (some (46 : Int)) then
    i := i + (1 : Int)
    if ((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO bytes i)).getD false) = true then
      let mut value := (0 : Int)
      for _ in [0:Rs.loopFuel] do
        if ¬ (((Option.map (fun (x__ : Int) => Rs.isDigit x__) (Rs.getO bytes i)).getD false) = true) then break
        value := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (value * (10 : Int)))) + ((Rs.idx bytes i) - (48 : Int))))
        if value > (1000 : Int) then
          return (← none)
        i := i + (1 : Int)
      precision := some value
    else
      precision := some (0 : Int)
  let t'2 ← Rs.getO bytes i
  let spec := t'2
  if ((i + (1 : Int)) ≠ (Int.ofNat bytes.size)) ∨ (¬ ((decide ((spec = (101 : Int)) ∨ (spec = (69 : Int)) ∨ (spec = (102 : Int)) ∨ (spec = (70 : Int)) ∨ (spec = (103 : Int)) ∨ (spec = (71 : Int)))) = true)) then
    return (← none)
  some ({ plus := plus, zero_pad := zero_pad, width := width, precision := precision, spec := spec } : Gen.bin.cs2cs.NumFmt)

@[nospecialize] def Gen.bin.cs2cs.parse {α : Type} [Num α] (prog : String) (args : (Array String)) (err_stream : Gen.outside.Sink) : (Except (Gen.bin.cs2cs.AppError × Gen.outside.Sink) ((Gen.bin.cs2cs.Options α) × Gen.outside.Sink)) := do
  let mut err_stream := err_stream
  let mut opts := ({ inverse := Rs.startsWith prog (Rs.pStr "inv"), echo := false, reverse_in := false, reverse_out := false, monitor := false, allow_ballpark := true, promote_3d := false, dms_wide := false, list := false, dms_fract := (3 : Int), tag := '#', error_text := "*\t*", number_fmt := none, debug_level := none, area_name := none, bbox := none, authority := none, accuracy := none, only_best := none, source_epoch := none, target_epoch := none, source := "", target := "", files := #[] } : (Gen.bin.cs2cs.Options α))
  let proj4 := args.any (fun (arg : String) => Rs.startsWith arg (Rs.pChar '+'))
  let mut have_to := false
  let mut raw_fmt : (Option String) := none
  let mut i := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (i < (Int.ofNat args.size)) then break
    let arg := Rs.idx args i
    if arg = "--area" then
      i := i + (1 : Int)
      let t'1 ← Except.mapError (fun e => (e, err_stream)) (Rs.okOr (Rs.getO args i) ((Gen.bin.cs2cs.fail (α := α)) (1 : Int) "missing argument for --area"))
      let value := t'1
      opts := ({ opts with area_name := some value } : (Gen.bin.cs2cs.Options α))
    else
      if arg = "--bbox" then
        i := i + (1 : Int)
        let t'2 ← Except.mapError (fun e => (e, err_stream)) (Rs.okOr (Rs.getO args i) ((Gen.bin.cs2cs.fail (α := α)) (1 : Int) "missing argument for --bbox"))
        let value := t'2
        let (t'3, t'4) ← Except.mapError (fun (e, t'4) => (e, t'4)) (Gen.bin.cs2cs.parse_bbox (α := α) value err_stream)
        err_stream := t'4
        opts := ({ opts with bbox := some t'3 } : (Gen.bin.cs2cs.Options α))
      else
        if arg = "--authority" then
          i := i + (1 : Int)
          let t'5 ← Except.mapError (fun e => (e, err_stream)) (Rs.okOr (Rs.getO args i) ((Gen.bin.cs2cs.fail (α := α)) (1 : Int) "missing argument for --authority"))
          let value := t'5
          opts := ({ opts with authority := some value } : (Gen.bin.cs2cs.Options α))
        else
          if arg = "--accuracy" then
            i := i + (1 : Int)
            let t'6 ← Except.mapError (fun e => (e, err_stream)) (Rs.okOr (Rs.getO args i) ((Gen.bin.cs2cs.fail (α := α)) (1 : Int) "missing argument for --accuracy"))
            let value := t'6
            let t'7 ← Except.mapError (fun e => (e, err_stream)) (Except.mapError (fun (message : String) => (Gen.bin.cs2cs.fail_plain (α := α)) (1 : Int) ("Invalid value for option --accuracy: " ++ message)) ((Gen.bin.cs2cs.parse_locale_f64 (α := α)) value))
            opts := ({ opts with accuracy := some t'7 } : (Gen.bin.cs2cs.Options α))
          else
            if arg = "--no-ballpark" then
              opts := ({ opts with allow_ballpark := false } : (Gen.bin.cs2cs.Options α))
            else
              if (arg = "--only-best") ∨ (arg = "--only-best=yes") then
                opts := ({ opts with only_best := some true } : (Gen.bin.cs2cs.Options α))
              else
                if arg = "--only-best=no" then
                  opts := ({ opts with only_best := some false } : (Gen.bin.cs2cs.Options α))
                else
                  if arg = "--3d" then
                    opts := ({ opts with promote_3d := true } : (Gen.bin.cs2cs.Options α))
                  else
                    if arg = "--s_epoch" then
                      i := i + (1 : Int)
                      let t'8 ← Except.mapError (fun e => (e, err_stream)) (Rs.okOr (Rs.getO args i) ((Gen.bin.cs2cs.fail (α := α)) (1 : Int) "missing argument for --s_epoch"))
                      let value := t'8
                      let t'9 ← Except.mapError (fun e => (e, err_stream)) (Except.mapError (fun (message : String) => (Gen.bin.cs2cs.fail (α := α)) (3 : Int) ("invalid --s_epoch: " ++ message)) ((Gen.bin.cs2cs.parse_locale_f64 (α := α)) value))
                      opts := ({ opts with source_epoch := some t'9 } : (Gen.bin.cs2cs.Options α))
                    else
                      if arg = "--t_epoch" then
                        i := i + (1 : Int)
                        let t'10 ← Except.mapError (fun e => (e, err_stream)) (Rs.okOr (Rs.getO args i) ((Gen.bin.cs2cs.fail (α := α)) (1 : Int) "missing argument for --t_epoch"))
                        let value := t'10
                        let t'11 ← Except.mapError (fun e => (e, err_stream)) (Except.mapError (fun (message : String) => (Gen.bin.cs2cs.fail (α := α)) (3 : Int) ("invalid --t_epoch: " ++ message)) ((Gen.bin.cs2cs.parse_locale_f64 (α := α)) value))
                        opts := ({ opts with target_epoch := some t'11 } : (Gen.bin.cs2cs.Options α))
                      else
                        if (Rs.startsWith arg (Rs.pChar '-')) = true then
                          let (t'12, t'13, t'14, t'15) ← Except.mapError (fun (e, t'13, t'14, t'15) => (e, err_stream)) (Gen.bin.cs2cs.cluster (α := α) arg i args opts raw_fmt)
                          i := t'13
                          opts := t'14
                          raw_fmt := t'15
                          match t'12 with
                          | Gen.bin.cs2cs.Cluster.Stay =>
                            pure ()
                          | Gen.bin.cs2cs.Cluster.List =>
                            return (opts, err_stream)
                        else
                          if ¬ (proj4 = true) then
                            if opts.source.isEmpty = true then
                              opts := ({ opts with source := arg } : (Gen.bin.cs2cs.Options α))
                            else
                              if opts.target.isEmpty = true then
                                opts := ({ opts with target := arg } : (Gen.bin.cs2cs.Options α))
                              else
                                opts := ({ opts with files := opts.files.push arg } : (Gen.bin.cs2cs.Options α))
                          else
                            if arg = "+to" then
                              have_to := true
                            else
                              if (Rs.startsWith arg (Rs.pChar '+')) = true then
                                if have_to = true then
                                  if ¬ (opts.target.isEmpty = true) then
                                    opts := ({ opts with target := opts.target.push ' ' } : (Gen.bin.cs2cs.Options α))
                                  opts := ({ opts with target := opts.target ++ arg } : (Gen.bin.cs2cs.Options α))
                                else
                                  if ¬ (opts.source.isEmpty = true) then
                                    opts := ({ opts with source := opts.source.push ' ' } : (Gen.bin.cs2cs.Options α))
                                  opts := ({ opts with source := opts.source ++ arg } : (Gen.bin.cs2cs.Options α))
                              else
                                if ¬ (have_to = true) then
                                  opts := ({ opts with source := arg } : (Gen.bin.cs2cs.Options α))
                                else
                                  if opts.target.isEmpty = true then
                                    opts := ({ opts with target := arg } : (Gen.bin.cs2cs.Options α))
                                  else
                                    opts := ({ opts with files := opts.files.push arg } : (Gen.bin.cs2cs.Options α))
    i := i + (1 : Int)
  match raw_fmt with
  | some fmt =>
    let t'17 ← Except.mapError (fun e => (e, err_stream)) (Rs.okOr ((Gen.bin.cs2cs.parse_num_fmt (α := α)) fmt) ((Gen.bin.cs2cs.fail (α := α)) (3 : Int) "invalid format string"))
    opts := ({ opts with number_fmt := some t'17 } : (Gen.bin.cs2cs.Options α))
  | _ =>
    pure ()
  return (opts, err_stream)

@[nospecialize] def Gen.bin.cs2cs.program_name {α : Type} [Num α] (argv : (Array String)) : String :=
  (let exe := (Option.map (fun (x__ : String) => x__) (Rs.getO argv 0)).getD "cs2cs"; ((Gen.outside.file_stem (α := α)) exe).getD "cs2cs")

@[nospecialize] def Gen.bin.cs2cs.proj_debug_level {α : Type} [Num α] (err_stream : Gen.outside.Sink) : (Int × Gen.outside.Sink) := Id.run do
  let mut err_stream := err_stream
  match (Gen.outside.var (α := α)) "PROJ_DEBUG" with
  | .error _ =>
    return ((1 : Int), err_stream)
  | .ok value =>
    match (Gen.bin.cs2cs.debug_level_of (α := α)) value with
    | some level =>
      return (level, err_stream)
    | none =>
      let t'2 := Gen.outside.Sink.print (α := α) err_stream ("Invalid value for PROJ_DEBUG: " ++ value ++ "\n")
      err_stream := t'2
      return ((1 : Int), err_stream)

@[nospecialize] def Gen.bin.cs2cs.promoted_text {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option String) := do
  let promoted := Gen.iso19111.model.Crs.promote_to_3d (α := α) crs (some db)
  let t'1 ← Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) promoted) 0
  let identifier := t'1
  some ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) ++ ":" ++ (Gen.iso19111.model.Identifier.code' (α := α) identifier))

@[nospecialize] def Gen.bin.cs2cs.promoted_by_name {α : Type} [Num α] (source : String) (target : String) : (String × String) := Id.run do
  let unchanged := (source, target)
  let .ok db := Gen.iso19111.factory.DatabaseContext.create (α := α)
    | return unchanged
  let (.ok src, .ok dst) := ((Gen.iso19111.json.create_from_user_input (α := α)) source db, (Gen.iso19111.json.create_from_user_input (α := α)) target db)
    | return unchanged
  if (((((Gen.bin.cs2cs.is_3d_crs (α := α)) dst) = true) ∧ (¬ (((Gen.bin.cs2cs.is_3d_crs (α := α)) src) = true))) ∧ (¬ ((Gen.iso19111.model.Crs.identifiers (α := α) src).isEmpty = true))) ∧ (((Gen.iso19111.equiv.equivalent_name (α := α)) source (Gen.iso19111.model.Crs.name (α := α) src)) = true) then
    match (Gen.bin.cs2cs.promoted_text (α := α)) src db with
    | some text =>
      return (text, target)
    | _ =>
      pure ()
  else
    if (((((Gen.bin.cs2cs.is_3d_crs (α := α)) src) = true) ∧ (¬ (((Gen.bin.cs2cs.is_3d_crs (α := α)) dst) = true))) ∧ (¬ ((Gen.iso19111.model.Crs.identifiers (α := α) dst).isEmpty = true))) ∧ (((Gen.iso19111.equiv.equivalent_name (α := α)) target (Gen.iso19111.model.Crs.name (α := α) dst)) = true) then
      match (Gen.bin.cs2cs.promoted_text (α := α)) dst db with
      | some text =>
        return (source, text)
      | _ =>
        pure ()
  return unchanged

inductive Gen.bin.cs2cs.LineSlot where
  | First
  | Later
deriving Inhabited, Repr, DecidableEq
def Gen.bin.cs2cs.LineSlot.toIdx : Gen.bin.cs2cs.LineSlot → Int
  | .First => 0
  | .Later => 1

inductive Gen.bin.cs2cs.AxisOrder where
  | Forward
  | Reversed
deriving Inhabited, Repr, DecidableEq
def Gen.bin.cs2cs.AxisOrder.toIdx : Gen.bin.cs2cs.AxisOrder → Int
  | .Forward => 0
  | .Reversed => 1

inductive Gen.bin.cs2cs.AxisText where
  | Dms
  | Decimal
deriving Inhabited, Repr, DecidableEq
def Gen.bin.cs2cs.AxisText.toIdx : Gen.bin.cs2cs.AxisText → Int
  | .Dms => 0
  | .Decimal => 1

inductive Gen.bin.cs2cs.Drawn (α : Type) where
  | Value (f0 : α) (f1 : α) (f2 : α)
  | Failed (f0 : α)
deriving Inhabited

@[nospecialize] def Gen.bin.cs2cs.SidePair.apply {α : Type} [Num α] (self : (Gen.bin.cs2cs.SidePair α)) (x : α) (y : α) (z : α) (t : α) : (Except Unit (Gen.engine.Coord α)) := do
  let input_height := z
  let mut coord := ({ x := x, y := y, z := z, t := t } : (Gen.engine.Coord α))
  match self.src_scale with
  | some scale =>
    coord := ({ coord with x := coord.x * scale } : (Gen.engine.Coord α))
    coord := ({ coord with y := coord.y * scale } : (Gen.engine.Coord α))
  | _ =>
    pure ()
  match self.src_geoc with
  | some geoc =>
    let t'4 ← Except.mapError (fun (_ : Gen.engine.TransformError) => ()) (Gen.engine.Operation.inverse (α := α) geoc coord)
    coord := t'4
  | _ =>
    pure ()
  let t'6 ← Except.mapError (fun (_ : Gen.engine.TransformError) => ()) (Gen.engine.Operation.inverse (α := α) self.source coord)
  coord := t'6
  if ¬ (self.src_has_height = true) then
    coord := ({ coord with z := input_height } : (Gen.engine.Coord α))
  let height := coord.z
  let t'7 ← Except.mapError (fun (_ : Gen.engine.TransformError) => ()) (Gen.engine.Operation.forward (α := α) self.target coord)
  coord := t'7
  match self.dst_geoc with
  | some geoc =>
    let t'9 ← Except.mapError (fun (_ : Gen.engine.TransformError) => ()) (Gen.engine.Operation.forward (α := α) geoc coord)
    coord := t'9
  | _ =>
    pure ()
  match self.dst_scale with
  | some scale =>
    let out := (1.0 : α) / scale
    coord := ({ coord with x := coord.x * out } : (Gen.engine.Coord α))
    coord := ({ coord with y := coord.y * out } : (Gen.engine.Coord α))
  | _ =>
    pure ()
  if ¬ (self.dst_has_height = true) then
    coord := ({ coord with z := height } : (Gen.engine.Coord α))
  return coord

@[nospecialize] def Gen.bin.cs2cs.Engine.apply {α : Type} [Num α] (self : (Gen.bin.cs2cs.Engine α)) (x : α) (y : α) (z : α) (t : α) (used : Bool) (err_stream : Gen.outside.Sink) : (Except (Unit × Bool × Gen.outside.Sink) ((α × α × α) × Bool × Gen.outside.Sink)) := do
  let mut used := used
  let mut err_stream := err_stream
  match self with
  | Gen.bin.cs2cs.Engine.Pair pair =>
    let t'2 ← Except.mapError (fun e => (e, used, err_stream)) (Except.map (fun (coord : (Gen.engine.Coord α)) => (coord.x, coord.y, coord.z)) (Gen.bin.cs2cs.SidePair.apply (α := α) pair x y z t))
    return (t'2, used, err_stream)
  | Gen.bin.cs2cs.Engine.Pipe pipe =>
    let t'4 ← Except.mapError (fun e => (e, used, err_stream)) (Except.mapError (fun (_ : Gen.engine.TransformError) => ()) (Except.map (fun (coord : (Gen.engine.Coord α)) => (coord.x, coord.y, coord.z)) (Gen.engine.Operation.forward (α := α) pipe.operation ({ x := x, y := y, z := z, t := t } : (Gen.engine.Coord α)))))
    return (t'4, used, err_stream)
  | Gen.bin.cs2cs.Engine.Facade facade =>
    let (x'6, y'7) := if facade.swap_in = true then (y, x) else (x, y)
    let t'8 ← Except.mapError (fun e => (e, used, err_stream)) (Except.mapError (fun (_ : Gen.proj.ProjError) => ()) (Gen.proj.Proj.convert_xyz (α := α) facade.proj x'6 y'7 z))
    let (x'9, y'10, z'11) := t'8
    return (if facade.swap_out = true then (y'10, x'9, z'11) else (x'9, y'10, z'11), used, err_stream)
  | Gen.bin.cs2cs.Engine.Failing message =>
    let t'14 := Gen.bin.cs2cs.print_line (α := α) ((Gen.iso19111.alternatives.LogLine.error (α := α)) message) err_stream
    err_stream := t'14
    throw ((), used, err_stream)
  | Gen.bin.cs2cs.Engine.LoggedFailing failing =>
    let first := !used
    used := true
    if first = true then
      match failing.log.first_use with
      | some line =>
        let t'18 := Gen.bin.cs2cs.print_line (α := α) line err_stream
        err_stream := t'18
      | _ =>
        pure ()
    let t'21 := Gen.bin.cs2cs.print_line (α := α) ((Gen.iso19111.alternatives.LogLine.error (α := α)) failing.message) err_stream
    err_stream := t'21
    throw ((), used, err_stream)
  | Gen.bin.cs2cs.Engine.Logged logged =>
    let first := !used
    used := true
    if first = true then
      match logged.log.first_use with
      | some line =>
        let t'25 := Gen.bin.cs2cs.print_line (α := α) line err_stream
        err_stream := t'25
      | _ =>
        pure ()
    let t'27 ← Except.mapError (fun e => (e, used, err_stream)) (Except.mapError (fun (_ : Gen.engine.TransformError) => ()) (Except.map (fun (coord : (Gen.engine.Coord α)) => (coord.x, coord.y, coord.z)) (Gen.engine.Operation.forward (α := α) logged.pipe.operation ({ x := x, y := y, z := z, t := t } : (Gen.engine.Coord α)))))
    return (t'27, used, err_stream)
  | Gen.bin.cs2cs.Engine.Alternatives alternatives =>
    let mut lines : (Array Gen.iso19111.alternatives.LogLine) := #[]
    let t'31 := Gen.iso19111.alternatives.Alternatives.forward_logged (α := α) alternatives ({ x := x, y := y, z := z, t := t } : (Gen.engine.Coord α)) lines
    match t'31 with
    | .ok (t'29, t'30) =>
      lines := t'30
    | .error _ => pure ()
    let result := Except.map (fun x => x.1) t'31
    for line in lines do
      let t'33 := Gen.bin.cs2cs.print_line (α := α) line err_stream
      err_stream := t'33
    match result with
    | .ok coord =>
      return ((coord.x, coord.y, coord.z), used, err_stream)
    | .error error =>
      match error with
      | Gen.iso19111.alternatives.AlternativeError.MissingGrid message =>
        let t'38 := Gen.bin.cs2cs.print_line (α := α) ((Gen.iso19111.alternatives.LogLine.error (α := α)) message) err_stream
        err_stream := t'38
      | _ =>
        pure ()
      throw ((), used, err_stream)
  | Gen.bin.cs2cs.Engine.Unavailable =>
    throw ((), used, err_stream)

@[nospecialize] def Gen.bin.cs2cs.HeightAxis.apply {α : Type} [Num α] (self : Gen.bin.cs2cs.HeightAxis) (z : α) : α :=
  match self with | Gen.bin.cs2cs.HeightAxis.Up => z | Gen.bin.cs2cs.HeightAxis.Down => (0.0 : α) - z

structure Gen.bin.cs2cs.Parsed (α : Type) where
  x : α
  y : α
  z : α
  t : α
  tail : Int
  had_time : Bool
  bad : Bool
deriving Inhabited

@[nospecialize] def Gen.bin.cs2cs.DEGREE_SCALE {α : Type} [Num α] : (Array α) :=
  #[(1.0 : α), (1.0 : α) / (60.0 : α), (1.0 : α) / (3600.0 : α)]

inductive Gen.bin.cs2cs.DmsMark where
  | Unit (which : Int) (adv : Int)
  | Radians
  | Plain
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.bin.cs2cs.dms_marker {α : Type} [Num α] (bytes : (Array Int)) (s : Int) : Gen.bin.cs2cs.DmsMark := Id.run do
  if s ≥ (Int.ofNat bytes.size) then
    return Gen.bin.cs2cs.DmsMark.Plain
  if (((Rs.idx bytes s) = (68 : Int)) ∨ ((Rs.idx bytes s) = (100 : Int))) ∨ ((Rs.idx bytes s) = (176 : Int)) then
    return Gen.bin.cs2cs.DmsMark.Unit (0 : Int) (1 : Int)
  if (Rs.idx bytes s) = (39 : Int) then
    return Gen.bin.cs2cs.DmsMark.Unit (1 : Int) (1 : Int)
  if (Rs.idx bytes s) = (34 : Int) then
    return Gen.bin.cs2cs.DmsMark.Unit (2 : Int) (1 : Int)
  if (((s + (1 : Int)) < (Int.ofNat bytes.size)) ∧ ((Rs.idx bytes s) = (194 : Int))) ∧ ((Rs.idx bytes (s + (1 : Int))) = (176 : Int)) then
    return Gen.bin.cs2cs.DmsMark.Unit (0 : Int) (2 : Int)
  if ((Rs.idx bytes s) = (114 : Int)) ∨ ((Rs.idx bytes s) = (82 : Int)) then
    return Gen.bin.cs2cs.DmsMark.Radians
  return Gen.bin.cs2cs.DmsMark.Plain

@[nospecialize] def Gen.bin.cs2cs.is_hemisphere {α : Type} [Num α] (byte : Int) : Bool :=
  decide ((byte = (78 : Int)) ∨ (byte = (110 : Int)) ∨ (byte = (69 : Int)) ∨ (byte = (101 : Int)) ∨ (byte = (83 : Int)) ∨ (byte = (115 : Int)) ∨ (byte = (87 : Int)) ∨ (byte = (119 : Int)))

@[nospecialize] def Gen.bin.cs2cs.parse_dms_token {α : Type} [Num α] (token : String) : (α × Int) := Id.run do
  let bytes := Rs.bytes token
  let mut s := (0 : Int)
  let mut sign := (1.0 : α)
  if ((Rs.getO bytes 0) = (some (43 : Int))) ∨ ((Rs.getO bytes 0) = (some (45 : Int))) then
    if (Rs.idx bytes (0 : Int)) = (45 : Int) then
      sign := (-1.0 : α)
    s := (1 : Int)
  let mut value := (0.0 : α)
  let mut level := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (level < (3 : Int)) then break
    if (s ≥ (Int.ofNat bytes.size)) ∨ (¬ (((Rs.isDigit (Rs.idx bytes s)) = true) ∨ ((Rs.idx bytes s) = (46 : Int)))) then
      break
    let (number, width) := (Gen.bin.cs2cs.strtod_strict (α := α)) (Rs.sliceStr token s (Rs.slen token))
    if width = (0 : Int) then
      break
    if ¬ ((Num.isFinite number) = true) then
      return ((Num.infinity : α), s)
    s := s + width
    match (Gen.bin.cs2cs.dms_marker (α := α)) bytes s with
    | Gen.bin.cs2cs.DmsMark.Unit which adv =>
      if which < level then
        return ((Num.infinity : α), s)
      let scale := Rs.idx (Gen.bin.cs2cs.DEGREE_SCALE (α := α) : (Array α)) ((if 0 ≤ which ∧ which ≤ (2 ^ 64 - 1) then Except.ok which else Except.error ()).toOption.getD (0 : Int))
      value := value + (number * scale)
      s := s + adv
      level := which + (1 : Int)
    | Gen.bin.cs2cs.DmsMark.Radians =>
      if level ≠ (0 : Int) then
        return ((Num.infinity : α), s)
      s := s + (1 : Int)
      value := Rs.toDegrees number
      level := (4 : Int)
    | Gen.bin.cs2cs.DmsMark.Plain =>
      let scale := Rs.idx (Gen.bin.cs2cs.DEGREE_SCALE (α := α) : (Array α)) ((if 0 ≤ level ∧ level ≤ (2 ^ 64 - 1) then Except.ok level else Except.error ()).toOption.getD (0 : Int))
      value := value + (number * scale)
      level := (4 : Int)
  if (s < (Int.ofNat bytes.size)) ∧ (((Gen.bin.cs2cs.is_hemisphere (α := α)) (Rs.idx bytes s)) = true) then
    sign := if (decide (((Rs.idx bytes s) = (83 : Int)) ∨ ((Rs.idx bytes s) = (115 : Int)) ∨ ((Rs.idx bytes s) = (87 : Int)) ∨ ((Rs.idx bytes s) = (119 : Int)))) = true then (-1.0 : α) else (1.0 : α)
    s := s + (1 : Int)
  return (value * sign, s)

@[nospecialize] def Gen.bin.cs2cs.dmstor_degrees {α : Type} [Num α] (text : String) (start : Int) : (α × Int) := Id.run do
  let bytes := Rs.bytes text
  let mut i := start
  for _ in [0:Rs.loopFuel] do
    if ¬ ((i < (Int.ofNat bytes.size)) ∧ ((Rs.isAsciiWs (Rs.idx bytes i)) = true)) then break
    i := i + (1 : Int)
  let token_start := i
  let mut count := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ ((i < (Int.ofNat bytes.size)) ∧ (count < (63 : Int))) then break
    if (((Rs.idx bytes i) = (194 : Int)) ∧ ((i + (1 : Int)) < (Int.ofNat bytes.size))) ∧ ((Rs.idx bytes (i + (1 : Int))) = (176 : Int)) then
      i := i + (2 : Int)
      count := count + (2 : Int)
      continue
    if (Rs.isGraphic (Rs.idx bytes i)) = true then
      i := i + (1 : Int)
      count := count + (1 : Int)
      continue
    break
  let token := Rs.sliceStr text token_start i
  let (value, used) := (Gen.bin.cs2cs.parse_dms_token (α := α)) token
  return (value, token_start + (Rs.imin used (Rs.slen token)))

@[nospecialize] def Gen.bin.cs2cs.read_axis {α : Type} [Num α] (text : String) (start : Int) (kind : Gen.bin.cs2cs.AxisText) : (α × Int) :=
  match kind with | Gen.bin.cs2cs.AxisText.Dms => (Gen.bin.cs2cs.dmstor_degrees (α := α)) text start | Gen.bin.cs2cs.AxisText.Decimal => (let (value, next, _) := (Gen.bin.cs2cs.strtod_full (α := α)) text start; (value, next))

@[nospecialize] def Gen.bin.cs2cs.read_number {α : Type} [Num α] (text : String) (start : Int) : (α × Int) :=
  (let (value, next, _) := (Gen.bin.cs2cs.strtod_full (α := α)) text start; (value, next))

@[nospecialize] def Gen.bin.cs2cs.read_number_consumed {α : Type} [Num α] (text : String) (start : Int) : Bool :=
  (let (_, _, consumed) := (Gen.bin.cs2cs.strtod_full (α := α)) text start; consumed)

@[nospecialize] def Gen.bin.cs2cs.parse_point {α : Type} [Num α] (line : String) (text : Gen.bin.cs2cs.AxisText) (order : Gen.bin.cs2cs.AxisOrder) : (Gen.bin.cs2cs.Parsed α) := Id.run do
  let (x, i1) := (Gen.bin.cs2cs.read_axis (α := α)) line (0 : Int) text
  let (y, i2) := (Gen.bin.cs2cs.read_axis (α := α)) line i1 text
  let (z, i3) := (Gen.bin.cs2cs.read_number (α := α)) line i2
  let had_time := (Gen.bin.cs2cs.read_number_consumed (α := α)) line i3
  let t := if had_time = true then ((Gen.bin.cs2cs.read_number (α := α)) line i3).1 else (Num.infinity : α)
  let mut x'1 := x
  let mut y'2 := y
  if ¬ ((Num.isFinite y'2) = true) then
    x'1 := (Num.infinity : α)
  let bad := (!(Num.isFinite x'1)) || (!(Num.isFinite y'2))
  if (match order with | Gen.bin.cs2cs.AxisOrder.Reversed => true | _ => false) = true then
    let t'3 := x'1
    x'1 := y'2
    y'2 := t'3
  return ({ x := x'1, y := y'2, z := z, t := t, tail := i3, had_time := had_time, bad := bad } : (Gen.bin.cs2cs.Parsed α))

@[nospecialize] def Gen.bin.cs2cs.pad_number {α : Type} [Num α] (body : String) (fmt : Gen.bin.cs2cs.NumFmt) : String := Id.run do
  let some width := fmt.width.filter (fun (width : Int) => decide (width > (0 : Int)))
    | return body
  if (Rs.slen body) ≥ width then
    return body
  if ¬ (fmt.zero_pad = true) then
    return Rs.padLeft (Int.toNat width) ' ' body
  let pad := width - (Rs.slen body)
  match Rs.stripPrefix body (Rs.pAny #['-', '+']) with
  | some rest =>
    let sign := Rs.sliceStr body 0 ((Rs.slen body) - (Rs.slen rest))
    return sign ++ (Rs.padLeft (Int.toNat pad) '0' "") ++ rest
  | _ =>
    return Rs.padLeft (Int.toNat width) '0' body

@[nospecialize] def Gen.bin.cs2cs.format_number {α : Type} [Num α] (fmt : Gen.bin.cs2cs.NumFmt) (value : α) : String := Id.run do
  let precision := fmt.precision.getD (6 : Int)
  let upper := decide ((69 : Int) ≤ fmt.spec ∧ fmt.spec ≤ (71 : Int))
  if (Num.isNan value) = true then
    let body := if upper = true then "NAN" else "nan"
    return (Gen.bin.cs2cs.pad_number (α := α)) body fmt
  if (Num.isInfinite value) = true then
    let mut body := if (Num.isSignNegative value) = true then (if upper = true then "-INF" else "-inf") else (if fmt.plus = true then (if upper = true then "+INF" else "+inf") else (if upper = true then "INF" else "inf"))
    if upper = true then
      body := Rs.upper body
    return (Gen.bin.cs2cs.pad_number (α := α)) body fmt
  let mut body := match fmt.spec with | 101 | 69 => Num.expo (Int.toNat precision) value | _ => Num.fixed (Int.toNat precision) value
  if upper = true then
    body := Rs.upper body
  if (fmt.plus = true) ∧ (¬ ((Rs.startsWith body (Rs.pChar '-')) = true)) then
    body := Rs.sliceStr body 0 (0 : Int) ++ (String.singleton '+') ++ Rs.sliceStr body (0 : Int) (Rs.slen body)
  return (Gen.bin.cs2cs.pad_number (α := α)) body fmt

@[nospecialize] def Gen.bin.cs2cs.float_to_i32 {α : Type} [Num α] (value : α) : Int := Id.run do
  if ¬ ((Num.isFinite value) = true) then
    return (0 : Int)
  let truncated := Num.trunc value
  if truncated ≥ (Num.ofInt ((2 ^ 31 - 1) : Int) : α) then
    return ((2 ^ 31 - 1) : Int)
  else
    if truncated ≤ (Num.ofInt ((-(2 ^ 31)) : Int) : α) then
      return ((-(2 ^ 31)) : Int)
    else
      if True then
        return Rs.satInt (-(2 ^ 31)) (2 ^ 31 - 1) truncated
      else
        return default

@[nospecialize] def Gen.bin.cs2cs.strip_fraction_zeros {α : Type} [Num α] (text : String) : String := Id.run do
  let some dot := Rs.find text (Rs.pChar '.')
    | return text
  let bytes := Rs.bytes text
  let mut end' := Int.ofNat bytes.size
  for _ in [0:Rs.loopFuel] do
    if ¬ ((end' > (dot + (1 : Int))) ∧ ((Rs.idx bytes (end' - (1 : Int))) = (48 : Int))) then break
    end' := end' - (1 : Int)
  if end' = (dot + (1 : Int)) then
    end' := dot
  return Rs.sliceStr text 0 end'

@[nospecialize] def Gen.bin.cs2cs.zero_pad {α : Type} [Num α] (text : String) (width : Int) : String :=
  if (Rs.slen text) ≥ width then text else (Rs.padLeft (Int.toNat width) '0' text)

@[nospecialize] def Gen.bin.cs2cs.rtodms {α : Type} [Num α] (degrees : α) (pos : Char) (neg : Char) (fract : Int) (form : Gen.bin.cs2cs.SecondForm) : String := Id.run do
  let fract'1 := Rs.imax (0 : Int) (Rs.imin fract (8 : Int))
  let res := Num.powi (10.0 : α) fract'1
  let res60 := res * (60.0 : α)
  let mut radians := Rs.toRadians degrees
  let conv := (((180.0 : α) * (3600.0 : α)) * res) / (Num.pi : α)
  let mut prefixed : String := ""
  let mut t'2 : Char := default
  if radians < (0.0 : α) then
    radians := -radians
    if pos = '\x00' then
      prefixed := prefixed.push '-'
      t'2 := '\x00'
    else
      t'2 := neg
  else
    t'2 := pos
  let sign := t'2
  let mut ticks := Num.floor ((radians * conv) + (0.5 : α))
  let sec := Num.rem (ticks / res) (60.0 : α)
  ticks := Num.floor (ticks / res60)
  let min' := (Gen.bin.cs2cs.float_to_i32 (α := α)) (Num.rem ticks (60.0 : α))
  ticks := Num.floor (ticks / (60.0 : α))
  let deg := (Gen.bin.cs2cs.float_to_i32 (α := α)) ticks
  let sign_text := if sign = '\x00' then "" else (String.singleton sign)
  let fract_usize := (if 0 ≤ fract'1 ∧ fract'1 ≤ (2 ^ 64 - 1) then Except.ok fract'1 else Except.error ()).toOption.getD (0 : Int)
  if (match form with | Gen.bin.cs2cs.SecondForm.Fixed => true | _ => false) = true then
    let sec_width := (fract_usize + (2 : Int)) + (if (decide (fract'1 > (0 : Int))) then (1 : Int) else 0)
    let sec_text := (Gen.bin.cs2cs.zero_pad (α := α)) (Num.fixed (Int.toNat fract_usize) sec) sec_width
    prefixed := prefixed ++ ((toString deg) ++ "d" ++ (Rs.padLeft 2 '0' (toString min')) ++ "'" ++ sec_text ++ "\"" ++ sign_text)
  else
    if ¬ Num.eq sec (0.0 : α) then
      let sec_text := (Gen.bin.cs2cs.strip_fraction_zeros (α := α)) (Num.fixed (Int.toNat fract_usize) sec)
      prefixed := prefixed ++ ((toString deg) ++ "d" ++ (toString min') ++ "'" ++ sec_text ++ "\"" ++ sign_text)
    else
      if min' ≠ (0 : Int) then
        prefixed := prefixed ++ ((toString deg) ++ "d" ++ (toString min') ++ "'" ++ sign_text)
      else
        prefixed := prefixed ++ ((toString deg) ++ "d" ++ sign_text)
  return prefixed

@[nospecialize] def Gen.bin.cs2cs.render_point {α : Type} [Num α] (job : (Gen.bin.cs2cs.Job α)) (drawn : (Gen.bin.cs2cs.Drawn α)) (echo_prefix : String) (tail : String) : String := Id.run do
  let mut out : String := ""
  if job.echo = true then
    out := out ++ echo_prefix
    out := out.push '\t'
  let mut t'1 : α := default
  match drawn with
  | Gen.bin.cs2cs.Drawn.Failed z =>
    out := out ++ job.error_text
    t'1 := z
  | Gen.bin.cs2cs.Drawn.Value x y z =>
    match job.style.xy with
    | Gen.bin.cs2cs.XyStyle.Dms fract form =>
      let (left, right, left_pos, left_neg, right_pos, right_neg) := match (job.lat_first, job.reverse_out) with | (true, false) => (x, y, 'N', 'S', 'E', 'W') | (true, true) => (y, x, 'E', 'W', 'N', 'S') | (false, true) => (y, x, 'N', 'S', 'E', 'W') | (false, false) => (x, y, 'E', 'W', 'N', 'S')
      out := out ++ ((Gen.bin.cs2cs.rtodms (α := α)) left left_pos left_neg fract form)
      out := out.push '\t'
      out := out ++ ((Gen.bin.cs2cs.rtodms (α := α)) right right_pos right_neg fract form)
    | Gen.bin.cs2cs.XyStyle.Number fmt =>
      let (left, right) := if job.reverse_out = true then (y, x) else (x, y)
      out := out ++ ((Gen.bin.cs2cs.format_number (α := α)) fmt left)
      out := out.push '\t'
      out := out ++ ((Gen.bin.cs2cs.format_number (α := α)) fmt right)
    t'1 := z
  let z := t'1
  out := out.push ' '
  out := out ++ ((Gen.bin.cs2cs.format_number (α := α)) job.style.z z)
  out := out ++ tail
  return out

@[nospecialize] def Gen.bin.cs2cs.emit_line {α : Type} [Num α] (line : String) (slot : Gen.bin.cs2cs.LineSlot) (job : (Gen.bin.cs2cs.Job α)) (used : Bool) (stdout : Gen.outside.Sink) (err_stream : Gen.outside.Sink) : (Bool × Gen.outside.Sink × Gen.outside.Sink) := Id.run do
  let mut used := used
  let mut stdout := stdout
  let mut err_stream := err_stream
  let mut logical := line
  if (match slot with | Gen.bin.cs2cs.LineSlot.First => true | _ => false) = true then
    match Rs.stripPrefix line (Rs.pChar '﻿') with
    | some rest =>
      logical := rest
    | _ =>
      pure ()
  if (Rs.startsWith logical (Rs.pChar job.tag)) = true then
    let t'3 := Gen.outside.Sink.write_all (α := α) stdout (Rs.bytes (line ++ "\n"))
    match t'3 with
    | .ok t'2 =>
      stdout := t'2
    | .error _ => pure ()
    return (used, stdout, err_stream)
  let text_kind := if job.degree_in = true then Gen.bin.cs2cs.AxisText.Dms else Gen.bin.cs2cs.AxisText.Decimal
  let order := if job.reverse_in = true then Gen.bin.cs2cs.AxisOrder.Reversed else Gen.bin.cs2cs.AxisOrder.Forward
  let parsed := (Gen.bin.cs2cs.parse_point (α := α)) logical text_kind order
  if (¬ (parsed.had_time = true)) ∧ ((job.src_dynamic = true) ∨ (job.dst_dynamic = true)) then
    if job.src_dynamic = true then
      let t'5 := Gen.outside.Sink.print (α := α) err_stream "Input coordinates lack a coordinate epoch, whereas the source CRS is dynamic. Results might be inaccurate.\n"
      err_stream := t'5
    else
      let t'7 := Gen.outside.Sink.print (α := α) err_stream "Input coordinates lack a coordinate epoch, whereas the destination CRS is dynamic. Results might be inaccurate.\n"
      err_stream := t'7
  let mut t'8 : (Gen.bin.cs2cs.Drawn α) := default
  if parsed.bad = true then
    t'8 := Gen.bin.cs2cs.Drawn.Failed parsed.z
  else
    let t := job.epoch.getD parsed.t
    let z := Gen.bin.cs2cs.HeightAxis.apply (α := α) job.heights.1 parsed.z
    let t'12 := Gen.bin.cs2cs.Engine.apply (α := α) job.engine parsed.x parsed.y z t used err_stream
    match t'12 with
    | .ok (t'9, t'10, t'11) =>
      used := t'10
      err_stream := t'11
    | .error (_, t'10, t'11) =>
      used := t'10
      err_stream := t'11
    match Except.map (fun x => x.1) (Except.mapError (fun e => e.1) t'12) with
    | .ok (x, y, z'13) =>
      t'8 := Gen.bin.cs2cs.Drawn.Value (x * job.dst_to_degrees) (y * job.dst_to_degrees) (Gen.bin.cs2cs.HeightAxis.apply (α := α) job.heights.2 z'13)
    | .error _ =>
      t'8 := Gen.bin.cs2cs.Drawn.Failed (Num.infinity : α)
  let drawn := t'8
  let cut := parsed.tail
  let text := (Gen.bin.cs2cs.render_point (α := α)) job drawn (Rs.sliceStr logical 0 cut) (Rs.sliceStr logical cut (Rs.slen logical))
  let t'16 := Gen.outside.Sink.write_all (α := α) stdout (Rs.bytes (text ++ "\n"))
  match t'16 with
  | .ok t'15 =>
    stdout := t'15
  | .error _ => pure ()
  return (used, stdout, err_stream)

@[nospecialize] def Gen.bin.cs2cs.read_buf {α : Type} [Num α] (reader : Gen.outside.File) (job : (Gen.bin.cs2cs.Job α)) (used : Bool) (stdout : Gen.outside.Sink) (err_stream : Gen.outside.Sink) : (Int × Gen.outside.File × Bool × Gen.outside.Sink × Gen.outside.Sink) := Id.run do
  let mut reader := reader
  let mut used := used
  let mut stdout := stdout
  let mut err_stream := err_stream
  let (t'1, t'2) := Gen.outside.File.lines (α := α) reader
  reader := t'2
  for (index, line) in t'1.mapIdx fun k x => ((k : Int), x) do
    let .ok line'5 := line
      | let t'4 := Gen.outside.Sink.print (α := α) err_stream "cs2cs: could not read input\n"
        err_stream := t'4
        return ((1 : Int), reader, used, stdout, err_stream)
    let slot := if index = (0 : Int) then Gen.bin.cs2cs.LineSlot.First else Gen.bin.cs2cs.LineSlot.Later
    let (t'8, t'9, t'10) := Gen.bin.cs2cs.emit_line (α := α) line'5 slot job used stdout err_stream
    used := t'8
    stdout := t'9
    err_stream := t'10
  return ((0 : Int), reader, used, stdout, err_stream)

@[nospecialize] def Gen.bin.cs2cs.RELEASE {α : Type} [Num α] : String :=
  "Rel. 9.9.1, December 15th, 2026"

@[nospecialize] def Gen.bin.cs2cs.report {α : Type} [Num α] (prog : String) (code : Int) (message : String) (os : (Option Gen.outside.IoError)) (err_stream : Gen.outside.Sink) : Gen.outside.Sink := Id.run do
  let mut err_stream := err_stream
  if ((Gen.outside.var (α := α)) "PROJ_DISPLAY_PROGRAM_NAME").toOption ≠ (some "NO") then
    let t'2 := Gen.outside.Sink.print (α := α) err_stream ((Gen.bin.cs2cs.RELEASE (α := α) : String) ++ "\n")
    err_stream := t'2
    let t'4 := Gen.outside.Sink.print (α := α) err_stream ("<" ++ prog ++ ">: ")
    err_stream := t'4
  let t'6 := Gen.outside.Sink.print (α := α) err_stream "\n"
  err_stream := t'6
  if (code = (2 : Int)) ∨ (code = (-2 : Int)) then
    match os with
    | some os'7 =>
      let errno := (Gen.outside.IoError.raw_os_error (α := α) os'7).getD (0 : Int)
      let t'10 := Gen.outside.Sink.print (α := α) err_stream ("Sys errno: " ++ (toString errno) ++ ": " ++ (Gen.outside.IoError.to_string (α := α) os'7) ++ "\n")
      err_stream := t'10
    | _ =>
      pure ()
  let t'13 := Gen.outside.Sink.print (α := α) err_stream (message ++ "\n")
  err_stream := t'13
  if code > (0 : Int) then
    let t'15 := Gen.outside.Sink.print (α := α) err_stream "program abnormally terminated\n"
    err_stream := t'15
  else
    let t'17 := Gen.outside.Sink.print (α := α) err_stream "\n"
    err_stream := t'17
  return err_stream

@[nospecialize] def Gen.bin.cs2cs.projected_base {α : Type} [Num α] (db : (Gen.outside.Connection α)) (auth : String) (code : String) : (Option (String × String)) :=
  (Gen.outside.Connection.query_row (α := α) db "SELECT geodetic_crs_auth_name, geodetic_crs_code\n         FROM projected_crs WHERE auth_name = ?1 AND code = ?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← Gen.outside.Row.get_text (α := α) row (0 : Int)
          let t'2 ← (Gen.bin.cs2cs.cell_code (α := α)) row (1 : Int)
          return (t'1, t'2))) : (Except Gen.outside.SqlError (String × String))).toOption

@[nospecialize] def Gen.bin.cs2cs.keep_geographic_key {α : Type} [Num α] (key : String) : Bool :=
  (match key with | "ellps" | "datum" | "a" | "b" | "rf" | "f" | "es" | "e" | "R" | "towgs84" | "nadgrids" | "pm" => true | _ => false) || (Rs.startsWith key (Rs.pStr "R_"))

@[nospecialize] def Gen.bin.cs2cs.synthesize_longlat {α : Type} [Num α] (def' : String) : String := Id.run do
  let mut out := "+proj=longlat"
  for token in Rs.words def' do
    let bare := Rs.trimStartMatches token (Rs.pChar '+')
    let key := (Rs.getO (Rs.split bare (Rs.pChar '=')) 0).getD ""
    if ((Gen.bin.cs2cs.keep_geographic_key (α := α)) key) = true then
      out := out.push ' '
      if (Rs.startsWith token (Rs.pChar '+')) = true then
        out := out ++ token
      else
        out := out.push '+'
        out := out ++ bare
  return out

@[nospecialize] def Gen.bin.cs2cs.Catalog.geographic_base {α : Type} [Num α] (self : (Gen.bin.cs2cs.Catalog α)) (def' : String) : (Option String) := do
  match (Gen.bin.cs2cs.object_text (α := α)) def' with
  | some crs =>
    let Gen.iso19111.model.Crs.Projected projected := crs
      | return (← none)
    let t'4 := Gen.iso19111.model.Crs.export_to_wkt (α := α) (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected)) ((Gen.iso19111.wkt.WktFormatter.create (α := α)) Gen.iso19111.wkt.WktConvention.Wkt2_2019)
    match t'4 with
    | .ok (t'2, t'3) =>
      pure ()
    | .error _ => pure ()
    return (← (Except.map (fun x => x.1) t'4).toOption)
  | _ =>
    pure ()
  if ((Gen.bin.cs2cs.explicit_proj (α := α)) def').isSome = true then
    return (← some ((Gen.bin.cs2cs.synthesize_longlat (α := α)) def'))
  let t'5 ← ((Gen.bin.cs2cs.first_auth (α := α)) def').or ((Gen.bin.cs2cs.init_authority (α := α)) def')
  let (auth, code) := t'5
  let t'6 ← self.db
  let t'7 ← (Gen.bin.cs2cs.projected_base (α := α)) t'6 auth code
  let (base_auth, base_code) := t'7
  some (base_auth ++ ":" ++ base_code)

inductive Gen.bin.cs2cs.Given where
  | Crs
  | NotACrs
  | Missing
deriving Inhabited, Repr, DecidableEq
def Gen.bin.cs2cs.Given.toIdx : Gen.bin.cs2cs.Given → Int
  | .Crs => 0
  | .NotACrs => 1
  | .Missing => 2

@[nospecialize] def Gen.bin.cs2cs.created {α : Type} [Num α] (text : String) (err_stream : Gen.outside.Sink) : (Gen.bin.cs2cs.Given × Gen.outside.Sink) := Id.run do
  let mut err_stream := err_stream
  if text.isEmpty = true then
    return (Gen.bin.cs2cs.Given.Missing, err_stream)
  let .ok db := Gen.iso19111.factory.DatabaseContext.create (α := α)
    | return (Gen.bin.cs2cs.Given.Crs, err_stream)
  let text'1 := (Gen.iso19111.factory.add_type_crs_if_needed (α := α)) text
  match (Gen.iso19111.json.create_object_from_user_input_with_init_rules (α := α)) text'1 db Gen.iso19111.json.InitRules.Proj4 with
  | .ok (Gen.iso19111.json.UserObject.Crs _) | .ok (Gen.iso19111.json.UserObject.CoordinateMetadata _) =>
    return (Gen.bin.cs2cs.Given.Crs, err_stream)
  | .ok _ =>
    return (Gen.bin.cs2cs.Given.NotACrs, err_stream)
  | .error error =>
    let t'3 := Gen.outside.Sink.print (α := α) err_stream ("proj_create: " ++ ((Gen.iso19111.model.proj_wording (α := α)) ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) ++ "\n")
    err_stream := t'3
    return (Gen.bin.cs2cs.Given.Missing, err_stream)

@[nospecialize] def Gen.bin.cs2cs.resolve_pair {α : Type} [Num α] (opts : (Gen.bin.cs2cs.Options α)) (catalog : (Gen.bin.cs2cs.Catalog α)) (err_stream : Gen.outside.Sink) : (Except (Gen.bin.cs2cs.AppError × Gen.outside.Sink) ((String × String × (Gen.bin.cs2cs.Side α) × (Gen.bin.cs2cs.Side α)) × Gen.outside.Sink)) := do
  let mut err_stream := err_stream
  let (source, target) := Gen.bin.cs2cs.Options.sides (α := α) opts
  let (source'1, target'2) := (source, target)
  let mut source'1 := source'1
  let mut target'2 := target'2
  if (source'1.isEmpty = true) ∧ (target'2.isEmpty = true) then
    throw ((Gen.bin.cs2cs.fail (α := α)) (3 : Int) "missing source and target coordinate systems", err_stream)
  let (t'3, t'4) := Gen.bin.cs2cs.created (α := α) source'1 err_stream
  err_stream := t'4
  let (t'5, t'6) := Gen.bin.cs2cs.created (α := α) target'2 err_stream
  err_stream := t'6
  let given' := (t'3, t'5)
  for (side, name) in #[(given'.1, "source"), (given'.2, "target")] do
    if (match side with | Gen.bin.cs2cs.Given.NotACrs => true | _ => false) = true then
      throw ((Gen.bin.cs2cs.fail (α := α)) (3 : Int) ("cannot instantiate " ++ name ++ " coordinate system"), err_stream)
  if (match given'.2 with | Gen.bin.cs2cs.Given.Missing => true | _ => false) = true then
    let side := Gen.bin.cs2cs.Catalog.layout (α := α) catalog source'1
    if ((Gen.bin.cs2cs.Layout.beq (α := α) side.layout Gen.bin.cs2cs.Layout.Projected) = false) ∨ ((match given'.1 with | Gen.bin.cs2cs.Given.Missing => true | _ => false) = true) then
      throw ((Gen.bin.cs2cs.fail (α := α)) (3 : Int) "missing target CRS and source CRS is not a projected CRS", err_stream)
    let t'7 ← Except.mapError (fun e => (e, err_stream)) (Rs.okOr (Gen.bin.cs2cs.Catalog.geographic_base (α := α) catalog source'1) ((Gen.bin.cs2cs.fail (α := α)) (3 : Int) "missing target CRS and source CRS is not a projected CRS"))
    target'2 := t'7
  else
    if (match given'.1 with | Gen.bin.cs2cs.Given.Missing => true | _ => false) = true then
      let side := Gen.bin.cs2cs.Catalog.layout (α := α) catalog target'2
      if (Gen.bin.cs2cs.Layout.beq (α := α) side.layout Gen.bin.cs2cs.Layout.Projected) = false then
        throw ((Gen.bin.cs2cs.fail (α := α)) (3 : Int) "missing source CRS and target CRS is not a projected CRS", err_stream)
      let t'8 ← Except.mapError (fun e => (e, err_stream)) (Rs.okOr (Gen.bin.cs2cs.Catalog.geographic_base (α := α) catalog target'2) ((Gen.bin.cs2cs.fail (α := α)) (3 : Int) "missing source CRS and target CRS is not a projected CRS"))
      source'1 := t'8
  let src_side := Gen.bin.cs2cs.Catalog.layout (α := α) catalog source'1
  let dst_side := Gen.bin.cs2cs.Catalog.layout (α := α) catalog target'2
  return ((source'1, target'2, src_side, dst_side), err_stream)

@[nospecialize] def Gen.bin.cs2cs.fixed_fmt {α : Type} [Num α] (precision : Int) : Gen.bin.cs2cs.NumFmt :=
  ({ plus := false, zero_pad := false, width := none, precision := some precision, spec := (102 : Int) } : Gen.bin.cs2cs.NumFmt)

@[nospecialize] def Gen.bin.cs2cs.style_for {α : Type} [Num α] (opts : (Gen.bin.cs2cs.Options α)) (layout : (Gen.bin.cs2cs.Layout α)) : Gen.bin.cs2cs.Style := Id.run do
  match opts.number_fmt with
  | some fmt =>
    return ({ z := fmt, xy := Gen.bin.cs2cs.XyStyle.Number fmt } : Gen.bin.cs2cs.Style)
  | _ =>
    pure ()
  if (Gen.bin.cs2cs.Layout.is_geographic (α := α) layout) = true then
    return ({ xy := Gen.bin.cs2cs.XyStyle.Dms opts.dms_fract (if opts.dms_wide = true then Gen.bin.cs2cs.SecondForm.Fixed else Gen.bin.cs2cs.SecondForm.Compact), z := (Gen.bin.cs2cs.fixed_fmt (α := α)) (3 : Int) } : Gen.bin.cs2cs.Style)
  let fmt := (Gen.bin.cs2cs.fixed_fmt (α := α)) (2 : Int)
  return ({ xy := Gen.bin.cs2cs.XyStyle.Number fmt, z := fmt } : Gen.bin.cs2cs.Style)

@[nospecialize] def Gen.bin.cs2cs.BuildPath.name {α : Type} [Num α] (self : Gen.bin.cs2cs.BuildPath) : String :=
  match self with | Gen.bin.cs2cs.BuildPath.Iso => "iso" | Gen.bin.cs2cs.BuildPath.SidePair => "side-pair" | Gen.bin.cs2cs.BuildPath.Facade => "facade"

@[nospecialize] def Gen.bin.cs2cs.trace_path {α : Type} [Num α] (built : (Gen.bin.cs2cs.BuiltEngine α)) (err_stream : Gen.outside.Sink) : Gen.outside.Sink := Id.run do
  let mut err_stream := err_stream
  if ((Gen.outside.var_os (α := α)) "PROJ_RS_TRACE_PATH").isNone = true then
    return err_stream
  if built.path = Gen.bin.cs2cs.BuildPath.Iso then
    let t'2 := Gen.outside.Sink.print (α := α) err_stream ("cs2cs: path=" ++ (Gen.bin.cs2cs.BuildPath.name (α := α) built.path) ++ "\n")
    err_stream := t'2
    return err_stream
  match built.iso with
  | Gen.bin.cs2cs.IsoStatus.NotTried =>
    let t'5 := Gen.outside.Sink.print (α := α) err_stream ("cs2cs: path=" ++ (Gen.bin.cs2cs.BuildPath.name (α := α) built.path) ++ " iso=not-tried\n")
    err_stream := t'5
  | Gen.bin.cs2cs.IsoStatus.Failed error =>
    let t'8 := Gen.outside.Sink.print (α := α) err_stream ("cs2cs: path=" ++ (Gen.bin.cs2cs.BuildPath.name (α := α) built.path) ++ " iso=failed: " ++ (Rs.replace error (Rs.pChar '\n') " ") ++ "\n")
    err_stream := t'8
  return err_stream

@[nospecialize] def Gen.bin.cs2cs.usage {α : Type} [Num α] (prog : String) : String :=
  (Gen.bin.cs2cs.RELEASE (α := α) : String) ++ "\nusage: " ++ prog ++ " [-dDeEfIlrstvwW [args]]\n[[--area name_or_code] | [--bbox west_long,south_lat,east_long,north_lat]]\n[--authority {name}] [--3d]\n[--accuracy {accuracy}] [--only-best[=yes|=no]] [--no-ballpark]\n[--s_epoch {epoch}] [--t_epoch {epoch}]\n[+opt[=arg] ...] [+to +opt[=arg] ...] [file ...]"

@[nospecialize] def Gen.bin.cs2cs.command {α : Type} [Num α] (argv : (Array String)) (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) (in_stream : Gen.outside.File) : (Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let mut in_stream := in_stream
  let (t'1, t'2) := Gen.bin.cs2cs.proj_debug_level (α := α) err_stream
  err_stream := t'2
  let prog := (Gen.bin.cs2cs.program_name (α := α)) argv
  let args := Rs.slice argv (1 : Int) (Int.ofNat argv.size)
  if args.isEmpty = true then
    let t'4 := Gen.outside.Sink.print (α := α) err_stream (((Gen.bin.cs2cs.usage (α := α)) prog) ++ "\n")
    err_stream := t'4
    return ((0 : Int), out_stream, err_stream, in_stream)
  if (args.any (fun (arg : String) => (decide (arg = "-h")) || (decide (arg = "--help")))) = true then
    let t'6 := Gen.outside.Sink.print (α := α) err_stream (((Gen.bin.cs2cs.usage (α := α)) prog) ++ "\n")
    err_stream := t'6
    return ((0 : Int), out_stream, err_stream, in_stream)
  let mut t'7 : (Gen.bin.cs2cs.Options α) := default
  let t'10 := Gen.bin.cs2cs.parse (α := α) prog args err_stream
  match t'10 with
  | .ok (t'8, t'9) =>
    err_stream := t'9
  | .error (_, t'9) =>
    err_stream := t'9
  match Except.map (fun x => x.1) (Except.mapError (fun e => e.1) t'10) with
  | .ok opts =>
    t'7 := opts
  | .error error =>
    if error.plain = true then
      let t'12 := Gen.outside.Sink.print (α := α) err_stream (error.message ++ "\n")
      err_stream := t'12
    else
      let t'14 := Gen.bin.cs2cs.report (α := α) prog error.code error.message none err_stream
      err_stream := t'14
    return ((Gen.bin.cs2cs.exit_code (α := α)) error.code, out_stream, err_stream, in_stream)
  let mut opts := t'7
  opts := ({ opts with only_best := opts.only_best.or ((fun (_ : Unit) => Gen.bin.cs2cs.default_only_best (α := α)) ()) } : (Gen.bin.cs2cs.Options α))
  if opts.list = true then
    let t'16 := Gen.outside.Sink.print (α := α) err_stream "cs2cs: listing is not built in proj-rs\n"
    err_stream := t'16
    return ((0 : Int), out_stream, err_stream, in_stream)
  if (opts.bbox.isSome = true) ∧ (opts.area_name.isSome = true) then
    let t'18 := Gen.outside.Sink.print (α := α) err_stream "ERROR: --bbox and --area are exclusive\n"
    err_stream := t'18
    return ((1 : Int), out_stream, err_stream, in_stream)
  let catalog := Gen.bin.cs2cs.Catalog.open' (α := α)
  let mut t'19 : (Option (Gen.proj.Area α)) := default
  match opts.area_name with
  | some name =>
    match Gen.bin.cs2cs.Catalog.area_bbox (α := α) catalog name with
    | .ok area =>
      t'19 := some area
    | .error error =>
      let t'22 := Gen.outside.Sink.print (α := α) err_stream (error.message ++ "\n")
      err_stream := t'22
      return ((Gen.bin.cs2cs.exit_code (α := α)) error.code, out_stream, err_stream, in_stream)
  | _ =>
    t'19 := opts.bbox
  let area := t'19
  let mut t'24 : (String × String × (Gen.bin.cs2cs.Side α) × (Gen.bin.cs2cs.Side α)) := default
  let t'27 := Gen.bin.cs2cs.resolve_pair (α := α) opts catalog err_stream
  match t'27 with
  | .ok (t'25, t'26) =>
    err_stream := t'26
  | .error (_, t'26) =>
    err_stream := t'26
  match Except.map (fun x => x.1) (Except.mapError (fun e => e.1) t'27) with
  | .ok pair =>
    t'24 := pair
  | .error error =>
    let t'29 := Gen.bin.cs2cs.report (α := α) prog error.code error.message none err_stream
    err_stream := t'29
    return ((Gen.bin.cs2cs.exit_code (α := α)) error.code, out_stream, err_stream, in_stream)
  let (source, target, src_side, dst_side) := t'24
  let (build_source, build_target) := if opts.promote_3d = true then (source, target) else ((Gen.bin.cs2cs.promoted_by_name (α := α)) source target)
  let mut t'30 : (String × (Option α)) := default
  let t'33 := Gen.bin.cs2cs.dated_side (α := α) "source" build_source opts.source_epoch err_stream
  match t'33 with
  | .ok (t'31, t'32) =>
    err_stream := t'32
  | .error (_, t'32) =>
    err_stream := t'32
  match Except.map (fun x => x.1) (Except.mapError (fun e => e.1) t'33) with
  | .ok side =>
    t'30 := side
  | .error error =>
    let t'35 := Gen.bin.cs2cs.report (α := α) prog error.code error.message none err_stream
    err_stream := t'35
    return ((Gen.bin.cs2cs.exit_code (α := α)) error.code, out_stream, err_stream, in_stream)
  let (build_source'36, source_epoch) := t'30
  let mut t'37 : (String × (Option α)) := default
  let t'40 := Gen.bin.cs2cs.dated_side (α := α) "target" build_target opts.target_epoch err_stream
  match t'40 with
  | .ok (t'38, t'39) =>
    err_stream := t'39
  | .error (_, t'39) =>
    err_stream := t'39
  match Except.map (fun x => x.1) (Except.mapError (fun e => e.1) t'40) with
  | .ok side =>
    t'37 := side
  | .error error =>
    let t'42 := Gen.bin.cs2cs.report (α := α) prog error.code error.message none err_stream
    err_stream := t'42
    return ((Gen.bin.cs2cs.exit_code (α := α)) error.code, out_stream, err_stream, in_stream)
  let (build_target'43, target_epoch) := t'37
  let build_target'44 := if opts.promote_3d = true then build_target'43 else ((Gen.bin.cs2cs.geoid_without_height (α := α)) build_source'36 build_target'43)
  let (source_height, build_source'45) := (Gen.bin.cs2cs.HeightAxis.split (α := α)) build_source'36
  let (target_height, build_target'46) := (Gen.bin.cs2cs.HeightAxis.split (α := α)) build_target'44
  let filter := ({ accuracy := opts.accuracy, ballpark := if opts.allow_ballpark = true then Gen.iso19111.select.Ballpark.Allowed else Gen.iso19111.select.Ballpark.Forbidden, area_of_interest := none } : (Gen.iso19111.select.CandidateFilter α))
  let promotion := if opts.promote_3d = true then Gen.bin.cs2cs.Promotion.To3d else Gen.bin.cs2cs.Promotion.Off
  let mut t'47 : (Gen.bin.cs2cs.BuiltEngine α) := default
  let t'50 := Gen.bin.cs2cs.build_engine (α := α) ({ source := build_source'45, target := build_target'46, promotion := promotion, epochs := (source_epoch, target_epoch) } : (Gen.bin.cs2cs.Pair α)) area opts.area_name opts.only_best filter opts.authority err_stream
  match t'50 with
  | .ok (t'48, t'49) =>
    err_stream := t'49
  | .error (_, t'49) =>
    err_stream := t'49
  match Except.map (fun x => x.1) (Except.mapError (fun e => e.1) t'50) with
  | .ok built =>
    t'47 := built
  | .error (Gen.bin.cs2cs.InitError.Cause error) =>
    let t'52 := Gen.bin.cs2cs.report (α := α) prog (3 : Int) ("cannot initialize transformation\ncause: " ++ error) none err_stream
    err_stream := t'52
    return ((3 : Int), out_stream, err_stream, in_stream)
  | .error (Gen.bin.cs2cs.InitError.Grid text) =>
    if ((Gen.outside.var (α := α)) "PROJ_DISPLAY_PROGRAM_NAME").toOption = (some "NO") then
      let t'54 := Gen.outside.Sink.print (α := α) err_stream (text ++ "\n")
      err_stream := t'54
      let t'56 := Gen.outside.Sink.print (α := α) err_stream "program abnormally terminated\n"
      err_stream := t'56
    else
      let t'58 := Gen.bin.cs2cs.report (α := α) prog (3 : Int) text none err_stream
      err_stream := t'58
    return ((3 : Int), out_stream, err_stream, in_stream)
  let built := t'47
  let t'60 := Gen.bin.cs2cs.trace_path (α := α) built err_stream
  err_stream := t'60
  let engine := built.engine
  let lat_first := (Gen.bin.cs2cs.Engine.lat_first (α := α) engine) && (Gen.bin.cs2cs.Layout.is_geographic (α := α) dst_side.layout)
  let dst_to_degrees := match dst_side.layout with | Gen.bin.cs2cs.Layout.AngularLongLat to_degrees => to_degrees | _ => (1.0 : α)
  let u_selection := (opts.promote_3d, opts.debug_level)
  let style := (Gen.bin.cs2cs.style_for (α := α)) opts dst_side.layout
  if opts.monitor = true then
    let (given_source, given_target) := Gen.bin.cs2cs.Options.sides (α := α) opts
    let t'63 := Gen.outside.Sink.write_all (α := α) out_stream (Rs.bytes ((String.singleton opts.tag) ++ " ---- From Coordinate System ----\n"))
    match t'63 with
    | .ok t'62 =>
      out_stream := t'62
    | .error _ => pure ()
    let t'66 := Gen.outside.Sink.write_all (α := α) out_stream (Rs.bytes (given_source ++ "\n"))
    match t'66 with
    | .ok t'65 =>
      out_stream := t'65
    | .error _ => pure ()
    let t'69 := Gen.outside.Sink.write_all (α := α) out_stream (Rs.bytes ((String.singleton opts.tag) ++ " ---- To Coordinate System ----\n"))
    match t'69 with
    | .ok t'68 =>
      out_stream := t'68
    | .error _ => pure ()
    let t'72 := Gen.outside.Sink.write_all (α := α) out_stream (Rs.bytes (given_target ++ "\n"))
    match t'72 with
    | .ok t'71 =>
      out_stream := t'71
    | .error _ => pure ()
  let job := ({ engine := engine, style := style, heights := (source_height, target_height), echo := opts.echo, reverse_out := opts.reverse_out, error_text := opts.error_text, tag := opts.tag, src_dynamic := src_side.dynamic && source_epoch.isNone, dst_dynamic := dst_side.dynamic && target_epoch.isNone, epoch := source_epoch.or target_epoch, degree_in := decide ((Gen.bin.cs2cs.Layout.beq (α := α) src_side.layout Gen.bin.cs2cs.Layout.DegreeLongLat) = true), reverse_in := opts.reverse_in, lat_first := lat_first, dst_to_degrees := dst_to_degrees } : (Gen.bin.cs2cs.Job α))
  let mut used := false
  if opts.files.isEmpty = true then
    let (t'73, t'74, t'75, t'76, t'77) := Gen.bin.cs2cs.read_buf (α := α) in_stream job used out_stream err_stream
    in_stream := t'74
    used := t'75
    out_stream := t'76
    err_stream := t'77
    return (t'73, out_stream, err_stream, in_stream)
  for file in opts.files do
    if file = "-" then
      let (t'78, t'79, t'80, t'81, t'82) := Gen.bin.cs2cs.read_buf (α := α) in_stream job used out_stream err_stream
      in_stream := t'79
      used := t'80
      out_stream := t'81
      err_stream := t'82
      let code := t'78
      if code ≠ (0 : Int) then
        return (code, out_stream, err_stream, in_stream)
      continue
    match (Gen.outside.File.open' (α := α)) file with
    | .ok handle =>
      let mut handle := handle
      let (t'83, t'84, t'85, t'86, t'87) := Gen.bin.cs2cs.read_buf (α := α) handle job used out_stream err_stream
      handle := t'84
      used := t'85
      out_stream := t'86
      err_stream := t'87
      let code := t'83
      if code ≠ (0 : Int) then
        return (code, out_stream, err_stream, in_stream)
    | .error error =>
      let t'89 := Gen.bin.cs2cs.report (α := α) prog (-2 : Int) ("input file: " ++ file) (some error) err_stream
      err_stream := t'89
  return ((0 : Int), out_stream, err_stream, in_stream)

@[nospecialize] def Gen.bin.cs2cs.run_with {α : Type} [Num α] (argv : (Array String)) (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) (in_stream : Gen.outside.File) : (Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let mut in_stream := in_stream
  let (t'1, t'2, t'3, t'4) := Gen.bin.cs2cs.command (α := α) argv out_stream err_stream in_stream
  out_stream := t'2
  err_stream := t'3
  in_stream := t'4
  return (t'1, out_stream, err_stream, in_stream)

@[nospecialize] def Gen.bin.cs2cs.main {α : Type} [Num α] (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) (in_stream : Gen.outside.File) : (Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let mut in_stream := in_stream
  let (t'1, t'2, t'3, t'4) := Gen.bin.cs2cs.run_with (α := α) (Gen.outside.arguments (α := α)) out_stream err_stream in_stream
  out_stream := t'2
  err_stream := t'3
  in_stream := t'4
  return (t'1, out_stream, err_stream, in_stream)

@[nospecialize] def Gen.bin.cs2cs.STACK_SIZE {α : Type} [Num α] : Int :=
  ((64 : Int) * (1024 : Int)) * (1024 : Int)

end ProjModel

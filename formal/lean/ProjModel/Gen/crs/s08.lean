-- Written by formal/extract from src/crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s00
import ProjModel.Gen.crs.s01
import ProjModel.Gen.crs.s02
import ProjModel.Gen.engine.s00
import ProjModel.Gen.gridpath.s07
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projdb.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.crs.horizontal_grids {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (from_datums : (Array (String × String))) (to_datums : (Array (String × String))) (allowed : (Array String)) : (Except Gen.outside.SqlError (Array (Gen.crs.DatumChoice α))) := do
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
  let sql := "SELECT g.auth_name, g.accuracy,\n                s.datum_auth_name, s.datum_code,\n                t.datum_auth_name, t.datum_code,\n                a.proj_grid_name, a.inverse_direction\n         FROM grid_transformation g\n         JOIN geodetic_crs s\n           ON s.auth_name = g.source_crs_auth_name AND s.code = g.source_crs_code\n         JOIN geodetic_crs t\n           ON t.auth_name = g.target_crs_auth_name AND t.code = g.target_crs_code\n         JOIN grid_alternatives a ON a.original_grid_name = g.grid_name\n         WHERE g.deprecated = 0\n           AND a.proj_method = 'hgridshift'\n           AND (((" ++ from_sql ++ ") AND (" ++ to_sql ++ ")) OR ((" ++ from_rev ++ ") AND (" ++ to_rev ++ ")))"
  let t'9 ← Gen.outside.Connection.prepare (α := α) connection sql
  let mut statement := t'9
  let t'18 ← (Gen.outside.Statement.query_map (α := α) statement (binds.map fun x => (Gen.outside.ValueRef.Text (Rs.bytes x))) (fun (row : (Gen.outside.Row α)) => (do
          let t'10 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'11 ← (Gen.crs.column_f64_opt (α := α)) row (1 : Int)
          let t'12 ← (Gen.crs.column_text (α := α)) row (2 : Int)
          let t'13 ← (Gen.crs.column_text (α := α)) row (3 : Int)
          let t'14 ← (Gen.crs.column_text (α := α)) row (4 : Int)
          let t'15 ← (Gen.crs.column_text (α := α)) row (5 : Int)
          let t'16 ← (Gen.crs.column_text (α := α)) row (6 : Int)
          let t'17 ← (Gen.crs.column_i64 (α := α)) row (7 : Int)
          return (t'10, t'11.getD (1.7976931348623157e308 : α), t'12, t'13, t'14, t'15, t'16, decide (t'17 ≠ (0 : Int))))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError (String × α × String × String × String × String × String × Bool)))))
  let mapped := t'18
  let mut choices : (Array (Gen.crs.DatumChoice α)) := #[]
  for row in mapped do
    let t'19 ← row
    let (auth, accuracy, source_auth, source_code, target_auth, target_code, grid, inverse_file) := t'19
    let some rank := (Gen.crs.authority_kept (α := α)) auth allowed
      | continue
    if ¬ (((Gen.gridpath.known_available (α := α)) grid) = true) then
      continue
    let forward := ((Gen.crs.datum_listed (α := α)) from_datums source_auth source_code) && ((Gen.crs.datum_listed (α := α)) to_datums target_auth target_code)
    let reverse := ((Gen.crs.datum_listed (α := α)) from_datums target_auth target_code) && ((Gen.crs.datum_listed (α := α)) to_datums source_auth source_code)
    if forward = reverse then
      continue
    let inverse := inverse_file != (!forward)
    let step := if inverse = true then ("+inv +proj=hgridshift +grids=" ++ grid) else ("+proj=hgridshift +grids=" ++ grid)
    choices := choices.push ({ accuracy := accuracy, rank := rank, step := Gen.crs.DatumStep.HorizontalGrid step } : (Gen.crs.DatumChoice α))
  return choices

@[nospecialize] def Gen.crs.require_bridge {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (from' : (Gen.crs.Earth α)) (to : (Gen.crs.Earth α)) : (Except Gen.outside.SqlError Gen.crs.DatumStep) := do
  let t'1 ← (Gen.crs.datum_family (α := α)) connection from'.datum_auth from'.datum_code
  let from_datums := t'1
  let t'2 ← (Gen.crs.datum_family (α := α)) connection to.datum_auth to.datum_code
  let to_datums := t'2
  let t'3 ← (Gen.crs.allowed_authorities (α := α)) connection
  let allowed := t'3
  let t'4 ← (Gen.crs.helmert_candidates (α := α)) connection from_datums to_datums allowed
  let helmerts := t'4
  let mut choices := helmerts.map (fun (item : (Gen.crs.HelmertCandidate α)) => ({ accuracy := item.accuracy, rank := item.rank, step := Gen.crs.DatumStep.Helmert item.step } : (Gen.crs.DatumChoice α)))
  let t'5 ← (Gen.crs.horizontal_grids (α := α)) connection from_datums to_datums allowed
  choices := choices ++ t'5
  let t'6 ← (Gen.crs.blockers_of (α := α)) connection from_datums to_datums allowed
  let blockers := t'6
  let choice := Rs.minBy (fun (left : (Gen.crs.DatumChoice α)) (right : (Gen.crs.DatumChoice α)) => Ordering.then (Rs.totalCmpF left.accuracy right.accuracy) (Rs.cmpI left.rank right.rank)) choices
  let blocker := Rs.minBy (fun (left : (Gen.crs.Blocker α)) (right : (Gen.crs.Blocker α)) => Rs.totalCmpF left.accuracy right.accuracy) blockers
  let choice_accuracy := Option.map (fun (item : (Gen.crs.DatumChoice α)) => item.accuracy) choice
  match blocker with
  | some blocker'7 =>
    let wins := (Option.map (fun (accuracy : α) => decide (blocker'7.accuracy < accuracy)) choice_accuracy).getD true
    if wins = true then
      throw ((Gen.crs.unsupported (α := α)) (if blocker'7.grid = true then "grid step" else "method is not built"))
  | _ =>
    pure ()
  Rs.okOr (Option.map (fun (item : (Gen.crs.DatumChoice α)) => item.step) choice) ((Gen.crs.unsupported (α := α)) ("EPSG datum " ++ from'.datum_code ++ " to " ++ to.datum_code ++ " needs a grid, a deformation model, or a method this crate does not build"))

@[nospecialize] def Gen.crs.vertical_step {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (src : (Gen.crs.Bound α)) (dst : (Gen.crs.Bound α)) : (Except Gen.outside.SqlError (Option String)) := do
  let mut t'1 : ((Gen.crs.Earth α) × String × String × Bool) := default
  let t'2 := (src.height, dst.height)
  match t'2 with
  | (Gen.crs.Height.Ellipsoidal, Gen.crs.Height.Vertical auth code) =>
    t'1 := (src.earth, auth, code, true)
  | (Gen.crs.Height.Vertical auth code, Gen.crs.Height.Ellipsoidal) =>
    t'1 := (dst.earth, auth, code, false)
  | (Gen.crs.Height.Vertical left_auth left_code, Gen.crs.Height.Vertical right_auth right_code) =>
    if ((left_auth = right_auth) ∧ (left_code = right_code)) then
      return none
    else
      match t'2 with
      | (Gen.crs.Height.Vertical _ _, Gen.crs.Height.Vertical _ _) =>
        throw ((Gen.crs.unsupported (α := α)) "grid step")
      | _ =>
        return none
  | _ =>
    match t'2 with
    | (Gen.crs.Height.Vertical _ _, Gen.crs.Height.Vertical _ _) =>
      throw ((Gen.crs.unsupported (α := α)) "grid step")
    | _ =>
      return none
  let (earth, vertical_auth, vertical_code, ellip_to_vert) := t'1
  let t'3 ← (Gen.crs.datum_family (α := α)) connection earth.datum_auth earth.datum_code
  let family := t'3
  let t'4 ← (Gen.crs.allowed_authorities (α := α)) connection
  let allowed := t'4
  let t'5 ← Gen.outside.Connection.prepare (α := α) connection "SELECT g.auth_name, g.accuracy,\n                g.source_crs_auth_name, g.source_crs_code,\n                g.target_crs_auth_name, g.target_crs_code,\n                s.datum_auth_name, s.datum_code,\n                t.datum_auth_name, t.datum_code,\n                a.proj_grid_name, a.inverse_direction, g.name\n         FROM grid_transformation g\n         JOIN grid_alternatives a ON a.original_grid_name = g.grid_name\n         LEFT JOIN geodetic_crs s\n           ON s.auth_name = g.source_crs_auth_name AND s.code = g.source_crs_code\n         LEFT JOIN geodetic_crs t\n           ON t.auth_name = g.target_crs_auth_name AND t.code = g.target_crs_code\n         WHERE g.deprecated = 0\n           AND a.proj_method = 'geoid_like'\n           AND ((g.target_crs_auth_name = ?1 AND g.target_crs_code = ?2)\n             OR (g.source_crs_auth_name = ?1 AND g.source_crs_code = ?2))"
  let mut statement := t'5
  let t'19 ← (Gen.outside.Statement.query_map (α := α) statement #[(Gen.outside.ValueRef.Text (Rs.bytes vertical_auth)), (Gen.outside.ValueRef.Text (Rs.bytes vertical_code))] (fun (row : (Gen.outside.Row α)) => (do
          let t'6 ← (Gen.crs.column_text (α := α)) row (0 : Int)
          let t'7 ← (Gen.crs.column_f64_opt (α := α)) row (1 : Int)
          let t'8 ← (Gen.crs.column_text (α := α)) row (2 : Int)
          let t'9 ← (Gen.crs.column_text (α := α)) row (3 : Int)
          let t'10 ← (Gen.crs.column_text (α := α)) row (4 : Int)
          let t'11 ← (Gen.crs.column_text (α := α)) row (5 : Int)
          let t'12 ← (Gen.crs.column_text_opt (α := α)) row (6 : Int)
          let t'13 ← (Gen.crs.column_text_opt (α := α)) row (7 : Int)
          let t'14 ← (Gen.crs.column_text_opt (α := α)) row (8 : Int)
          let t'15 ← (Gen.crs.column_text_opt (α := α)) row (9 : Int)
          let t'16 ← (Gen.crs.column_text (α := α)) row (10 : Int)
          let t'17 ← (Gen.crs.column_i64 (α := α)) row (11 : Int)
          let t'18 ← (Gen.crs.column_text (α := α)) row (12 : Int)
          return (t'6, t'7.getD (1.7976931348623157e308 : α), t'8, t'9, t'10, t'11, t'12, t'13, t'14, t'15, t'16, decide (t'17 ≠ (0 : Int)), t'18))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError (String × α × String × String × String × String × (Option String) × (Option String) × (Option String) × (Option String) × String × Bool × String)))))
  let mapped := t'19
  let mut best_available : (Option (α × Int × String × String)) := none
  let mut best_missing := (1.7976931348623157e308 : α)
  for row in mapped do
    let t'20 ← row
    let (auth, accuracy, source_auth, source_code, target_auth, target_code, source_datum_auth, source_datum_code, target_datum_auth, target_datum_code, grid, inverse_file, name) := t'20
    let some rank := (Gen.crs.authority_kept (α := α)) auth allowed
      | continue
    let target_is_vertical := (decide (target_auth = vertical_auth)) && (decide (target_code = vertical_code))
    let source_is_vertical := (decide (source_auth = vertical_auth)) && (decide (source_code = vertical_code))
    let mut t'21 : ((Option String) × (Option String) × Bool) := default
    if target_is_vertical = true then
      t'21 := (source_datum_auth, source_datum_code, true)
    else
      if source_is_vertical = true then
        t'21 := (target_datum_auth, target_datum_code, false)
      else
        continue
    let (datum_auth, datum_code, registered_ellip_to_vert) := t'21
    let (some datum_auth'22, some datum_code'23) := (datum_auth, datum_code)
      | continue
    if ¬ (((Gen.crs.datum_listed (α := α)) family datum_auth'22 datum_code'23) = true) then
      continue
    if ¬ (((Gen.gridpath.known_available (α := α)) grid) = true) then
      if accuracy < best_missing then
        best_missing := accuracy
      continue
    let applying_forward := decide (registered_ellip_to_vert = ellip_to_vert)
    let inverse := inverse_file != applying_forward
    let step := if inverse = true then ("+inv +proj=vgridshift +grids=" ++ grid ++ " +multiplier=1") else ("+proj=vgridshift +grids=" ++ grid ++ " +multiplier=1")
    let replace := (Option.map (fun ((best_accuracy, best_rank, best_name, _) : (α × Int × String × String)) => (decide (accuracy < best_accuracy)) || ((decide (Num.eq accuracy best_accuracy)) && ((decide (rank < best_rank)) || ((decide (rank = best_rank)) && ((Gen.crs.name_first (α := α)) name best_name))))) best_available).getD true
    if replace = true then
      best_available := some (accuracy, rank, name, step)
  match best_available with
  | some (accuracy, _, _, step) =>
    if best_missing < accuracy then
      throw ((Gen.crs.unsupported (α := α)) "grid step")
    return some step
  | _ =>
    pure ()
  if best_missing < (1.7976931348623157e308 : α) then
    throw ((Gen.crs.unsupported (α := α)) "grid step")
  throw ((Gen.crs.unsupported (α := α)) "grid step")

@[nospecialize] def Gen.crs.pipeline_of {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (source : Int) (target : Int) : (Except Gen.outside.SqlError (String × Bool)) := do
  let t'1 ← (Gen.crs.bound_of (α := α)) connection source
  let src := t'1
  let t'2 ← (Gen.crs.bound_of (α := α)) connection target
  let dst := t'2
  let mut t'3 : (Option Gen.crs.DatumStep) := default
  if ((Gen.crs.same_datum (α := α)) src.earth dst.earth) = true then
    t'3 := none
  else
    let t'4 ← (Gen.crs.require_bridge (α := α)) connection src.earth dst.earth
    t'3 := some t'4
  let datum := t'3
  let t'5 ← (Gen.crs.vertical_step (α := α)) connection src dst
  let vertical := t'5
  let steps := (Gen.crs.assemble (α := α)) src dst datum vertical
  let text := (Gen.crs.pipeline_string (α := α)) dst.earth steps
  let lat_or_northing_first := dst.swap && (!(match dst.horizontal with | Gen.crs.Horizontal.Geocentric => true | _ => false))
  return (text, lat_or_northing_first)

@[nospecialize] def Gen.crs.epsg_pipeline {α : Type} [Num α] (source : String) (target : String) : (Except Gen.engine.CreateError (String × Bool)) := do
  let t'1 ← Rs.okOr ((Gen.crs.authority_code (α := α)) (Rs.trim source)) (Gen.engine.CreateError.Unsupported "authority string")
  let source'2 := t'1
  let t'3 ← Rs.okOr ((Gen.crs.authority_code (α := α)) (Rs.trim target)) (Gen.engine.CreateError.Unsupported "authority string")
  let target'4 := t'3
  Except.mapError (Gen.crs.pipeline_error (α := α)) ((Gen.projdb.with_db (α := α)) (fun (connection : (Gen.outside.Connection α)) => (Gen.crs.pipeline_of (α := α)) connection source'2 target'4) : (Except Gen.projdb.DbFail (String × Bool)))

end ProjModel

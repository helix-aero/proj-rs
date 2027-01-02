-- Written by formal/extract from src/projections/nkg.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.nkg.s00
import ProjModel.Gen.engine.s00
import ProjModel.Gen.error
import ProjModel.Gen.helmert
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.nkg.helmert_at {α : Type} [Num α] (shift : (Gen.engine.nkg.Shift α)) (t : α) : (Except Gen.engine.TransformError (Gen.helmert.Helmert α)) := do
  let t_obs := if (((Gen.engine.nkg.Shift.rated (α := α) shift) = true) ∧ ((Num.isFinite t) = true)) ∧ (¬ Num.eq t (0.0 : α)) then t else shift.epoch
  let dt := t_obs - shift.epoch
  let scale := shift.scale + (shift.ds * dt)
  let params := ({ translation_x := shift.tx + (shift.dx * dt), translation_y := shift.ty + (shift.dy * dt), translation_z := shift.tz + (shift.dz * dt), rotation_x_arcsec := shift.rx + (shift.drx * dt), rotation_y_arcsec := shift.ry + (shift.dry * dt), rotation_z_arcsec := shift.rz + (shift.drz * dt), scale_ppm := scale, convention := shift.convention } : (Gen.helmert.HelmertParams α))
  if (((((((scale ≤ (-1.0e6 : α)) ∨ (¬ ((Num.isFinite params.translation_x) = true))) ∨ (¬ ((Num.isFinite params.translation_y) = true))) ∨ (¬ ((Num.isFinite params.translation_z) = true))) ∨ (¬ ((Num.isFinite params.rotation_x_arcsec) = true))) ∨ (¬ ((Num.isFinite params.rotation_y_arcsec) = true))) ∨ (¬ ((Num.isFinite params.rotation_z_arcsec) = true))) ∨ (¬ ((Num.isFinite params.scale_ppm) = true)) then
    throw Gen.engine.TransformError.InvalidCoord
  Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.TransformError.NonFinite) ((Gen.helmert.Helmert.try_new (α := α)) params)

@[nospecialize] def Gen.engine.nkg.apply_shift {α : Type} [Num α] (shift : (Gen.engine.nkg.Shift α)) (coord : (Gen.engine.Coord α)) (direction : Gen.engine.nkg.Direction) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← (Gen.engine.nkg.helmert_at (α := α)) shift coord.t
  let helmert := t'1
  let (x, y, z) := match direction with | Gen.engine.nkg.Direction.Forward => Gen.helmert.Helmert.apply (α := α) helmert coord.x coord.y coord.z | Gen.engine.nkg.Direction.Inverse => Gen.helmert.Helmert.apply_inverse (α := α) helmert coord.x coord.y coord.z
  return ({ x := x, y := y, z := z, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.engine.nkg.cell_text {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option String)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) row index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Text bytes =>
    let t'2 ← Except.mapError (fun (error : Unit) => Gen.outside.SqlError.ToSqlConversionFailure "") (Rs.fromUtf8 bytes)
    let text := t'2
    return some text
  | Gen.outside.ValueRef.Integer value =>
    return some (toString value)
  | Gen.outside.ValueRef.Real value =>
    return some (((Gen.engine.nkg.whole_real (α := α)) value).getD (Num.disp value))
  | Gen.outside.ValueRef.Blob _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "blob" Gen.outside.Type'.Blob)

@[nospecialize] def Gen.engine.nkg.cell_f64 {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option α)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) row index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Real value =>
    return some value
  | Gen.outside.ValueRef.Integer value =>
    return some ((Gen.engine.nkg.i64_to_f64 (α := α)) value)
  | Gen.outside.ValueRef.Text bytes =>
    let t'2 ← Except.mapError (fun (error : Unit) => Gen.outside.SqlError.ToSqlConversionFailure "") (Rs.fromUtf8 bytes)
    let text := t'2
    Except.mapError (fun (error : Unit) => Gen.outside.SqlError.ToSqlConversionFailure "") (Except.map some (Rs.parseF text : Except Unit α))
  | Gen.outside.ValueRef.Blob _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "blob" Gen.outside.Type'.Blob)

@[nospecialize] def Gen.engine.nkg.cell_i64 {α : Type} [Num α] (row : (Gen.outside.Row α)) (index : Int) : (Except Gen.outside.SqlError (Option Int)) := do
  let t'1 ← Gen.outside.Row.get_ref (α := α) row index
  match t'1 with
  | Gen.outside.ValueRef.Null =>
    return none
  | Gen.outside.ValueRef.Integer value =>
    return some value
  | Gen.outside.ValueRef.Text bytes =>
    let t'2 ← Except.mapError (fun (error : Unit) => Gen.outside.SqlError.ToSqlConversionFailure "") (Rs.fromUtf8 bytes)
    let text := t'2
    Except.mapError (fun (error : Unit) => Gen.outside.SqlError.ToSqlConversionFailure "") (Except.map some (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) text))
  | Gen.outside.ValueRef.Real value =>
    Rs.okOr (Option.map some ((Gen.engine.nkg.whole_i64 (α := α)) value)) (Gen.outside.SqlError.InvalidColumnType index "real" Gen.outside.Type'.Real)
  | Gen.outside.ValueRef.Blob _ =>
    throw (Gen.outside.SqlError.InvalidColumnType index "blob" Gen.outside.Type'.Blob)

@[nospecialize] def Gen.engine.nkg.conv {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : String) (code : String) : (Except Gen.outside.SqlError (Option α)) :=
  match (Gen.outside.Connection.query_row (α := α) connection "SELECT conv_factor FROM unit_of_measure WHERE auth_name=?1 AND code=?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (Gen.engine.nkg.cell_f64 (α := α)) row (0 : Int)) : (Except Gen.outside.SqlError (Option α))) with | .ok value => .ok value | .error Gen.outside.SqlError.QueryReturnedNoRows => .ok none | .error error => .error error

@[nospecialize] def Gen.engine.nkg.unit_factor {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : (Option String)) (code : (Option String)) : (Except Gen.outside.SqlError (Option α)) :=
  match (auth, code) with | (some auth'1, some code'2) => (Gen.engine.nkg.conv (α := α)) connection auth'1 code'2 | _ => .ok none

@[nospecialize] def Gen.engine.nkg.read_helmert {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : String) (code : String) (targets : (Gen.engine.nkg.Targets α)) : (Except Gen.outside.SqlError (Gen.engine.nkg.Found α)) := do
  let row := (Gen.outside.Connection.query_row (α := α) connection "SELECT method_code, tx, ty, tz, translation_uom_auth_name, translation_uom_code,\n                rx, ry, rz, rotation_uom_auth_name, rotation_uom_code,\n                scale_difference, scale_difference_uom_auth_name, scale_difference_uom_code,\n                rate_tx, rate_ty, rate_tz, rate_translation_uom_auth_name, rate_translation_uom_code,\n                rate_rx, rate_ry, rate_rz, rate_rotation_uom_auth_name, rate_rotation_uom_code,\n                rate_scale_difference, rate_scale_difference_uom_auth_name,\n                rate_scale_difference_uom_code,\n                epoch, epoch_uom_auth_name, epoch_uom_code, px, py, pz\n         FROM helmert_transformation WHERE auth_name=?1 AND code=?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← (Gen.engine.nkg.cell_i64 (α := α)) row (0 : Int)
          let t'2 ← (Gen.engine.nkg.cell_f64 (α := α)) row (1 : Int)
          let t'3 ← (Gen.engine.nkg.cell_f64 (α := α)) row (2 : Int)
          let t'4 ← (Gen.engine.nkg.cell_f64 (α := α)) row (3 : Int)
          let t'5 ← (Gen.engine.nkg.cell_text (α := α)) row (4 : Int)
          let t'6 ← (Gen.engine.nkg.cell_text (α := α)) row (5 : Int)
          let t'7 ← (Gen.engine.nkg.cell_f64 (α := α)) row (6 : Int)
          let t'8 ← (Gen.engine.nkg.cell_f64 (α := α)) row (7 : Int)
          let t'9 ← (Gen.engine.nkg.cell_f64 (α := α)) row (8 : Int)
          let t'10 ← (Gen.engine.nkg.cell_text (α := α)) row (9 : Int)
          let t'11 ← (Gen.engine.nkg.cell_text (α := α)) row (10 : Int)
          let t'12 ← (Gen.engine.nkg.cell_f64 (α := α)) row (11 : Int)
          let t'13 ← (Gen.engine.nkg.cell_text (α := α)) row (12 : Int)
          let t'14 ← (Gen.engine.nkg.cell_text (α := α)) row (13 : Int)
          let t'15 ← (Gen.engine.nkg.cell_f64 (α := α)) row (14 : Int)
          let t'16 ← (Gen.engine.nkg.cell_f64 (α := α)) row (15 : Int)
          let t'17 ← (Gen.engine.nkg.cell_f64 (α := α)) row (16 : Int)
          let t'18 ← (Gen.engine.nkg.cell_text (α := α)) row (17 : Int)
          let t'19 ← (Gen.engine.nkg.cell_text (α := α)) row (18 : Int)
          let t'20 ← (Gen.engine.nkg.cell_f64 (α := α)) row (19 : Int)
          let t'21 ← (Gen.engine.nkg.cell_f64 (α := α)) row (20 : Int)
          let t'22 ← (Gen.engine.nkg.cell_f64 (α := α)) row (21 : Int)
          let t'23 ← (Gen.engine.nkg.cell_text (α := α)) row (22 : Int)
          let t'24 ← (Gen.engine.nkg.cell_text (α := α)) row (23 : Int)
          let t'25 ← (Gen.engine.nkg.cell_f64 (α := α)) row (24 : Int)
          let t'26 ← (Gen.engine.nkg.cell_text (α := α)) row (25 : Int)
          let t'27 ← (Gen.engine.nkg.cell_text (α := α)) row (26 : Int)
          let t'28 ← (Gen.engine.nkg.cell_f64 (α := α)) row (27 : Int)
          let t'29 ← (Gen.engine.nkg.cell_text (α := α)) row (28 : Int)
          let t'30 ← (Gen.engine.nkg.cell_text (α := α)) row (29 : Int)
          let t'31 ← (Gen.engine.nkg.cell_f64 (α := α)) row (30 : Int)
          let t'32 ← (Gen.engine.nkg.cell_f64 (α := α)) row (31 : Int)
          let t'33 ← (Gen.engine.nkg.cell_f64 (α := α)) row (32 : Int)
          return (t'1, t'2, t'3, t'4, t'5, t'6, t'7, t'8, t'9, t'10, t'11, t'12, t'13, t'14, t'15, t'16, t'17, t'18, t'19, t'20, t'21, t'22, t'23, t'24, t'25, t'26, t'27, t'28, t'29, t'30, t'31, t'32, t'33))) : (Except Gen.outside.SqlError ((Option Int) × (Option α) × (Option α) × (Option α) × (Option String) × (Option String) × (Option α) × (Option α) × (Option α) × (Option String) × (Option String) × (Option α) × (Option String) × (Option String) × (Option α) × (Option α) × (Option α) × (Option String) × (Option String) × (Option α) × (Option α) × (Option α) × (Option String) × (Option String) × (Option α) × (Option String) × (Option String) × (Option α) × (Option String) × (Option String) × (Option α) × (Option α) × (Option α))))
  let mut t'34 : ((Option Int) × (Option α) × (Option α) × (Option α) × (Option String) × (Option String) × (Option α) × (Option α) × (Option α) × (Option String) × (Option String) × (Option α) × (Option String) × (Option String) × (Option α) × (Option α) × (Option α) × (Option String) × (Option String) × (Option α) × (Option α) × (Option α) × (Option String) × (Option String) × (Option α) × (Option String) × (Option String) × (Option α) × (Option String) × (Option String) × (Option α) × (Option α) × (Option α)) := default
  match row with
  | .ok values =>
    t'34 := values
  | .error Gen.outside.SqlError.QueryReturnedNoRows =>
    return Gen.engine.nkg.Found.Missing
  | .error error =>
    throw error
  let (method, tx, ty, tz, translation_auth, translation_code, rx, ry, rz, rotation_auth, rotation_code, scale, scale_auth, scale_code, dx, dy, dz, rate_translation_auth, rate_translation_code, drx, dry, drz, rate_rotation_auth, rate_rotation_code, ds, rate_scale_auth, rate_scale_code, epoch, epoch_auth, epoch_code, px, py, pz) := t'34
  if ((Gen.engine.nkg.pivot_set (α := α)) px py pz) = true then
    return Gen.engine.nkg.Found.Unsupported "molodensky"
  let some method'38 := method
    | return Gen.engine.nkg.Found.Unsupported "helmert method"
  let mut t'39 : Gen.helmert.HelmertConvention := default
  match (Gen.engine.nkg.geocentric_convention (α := α)) method'38 with
  | .ok convention =>
    t'39 := convention
  | .error reason =>
    return Gen.engine.nkg.Found.Unsupported reason
  let convention := t'39
  let t'40 ← (Gen.engine.nkg.unit_factor (α := α)) connection translation_auth translation_code
  let translation_unit := t'40
  let t'41 ← (Gen.engine.nkg.unit_factor (α := α)) connection rotation_auth rotation_code
  let rotation_unit := t'41
  let t'42 ← (Gen.engine.nkg.unit_factor (α := α)) connection scale_auth scale_code
  let scale_unit := t'42
  let t'43 ← (Gen.engine.nkg.unit_factor (α := α)) connection rate_translation_auth rate_translation_code
  let rate_translation_unit := t'43
  let t'44 ← (Gen.engine.nkg.unit_factor (α := α)) connection rate_rotation_auth rate_rotation_code
  let rate_rotation_unit := t'44
  let t'45 ← (Gen.engine.nkg.unit_factor (α := α)) connection rate_scale_auth rate_scale_code
  let rate_scale_unit := t'45
  let t'46 ← (Gen.engine.nkg.unit_factor (α := α)) connection epoch_auth epoch_code
  let epoch_unit := t'46
  let mut t'47 : (Gen.engine.nkg.Shift α) := default
  match (Gen.engine.nkg.scaled_shift (α := α)) ({ targets := targets, convention := convention, tx := tx.getD (0.0 : α), ty := ty.getD (0.0 : α), tz := tz.getD (0.0 : α), translation_unit := translation_unit, rx := rx.getD (0.0 : α), ry := ry.getD (0.0 : α), rz := rz.getD (0.0 : α), rotation_unit := rotation_unit, scale := scale.getD (0.0 : α), scale_unit := scale_unit, dx := dx.getD (0.0 : α), dy := dy.getD (0.0 : α), dz := dz.getD (0.0 : α), rate_translation_unit := rate_translation_unit, drx := drx.getD (0.0 : α), dry := dry.getD (0.0 : α), drz := drz.getD (0.0 : α), rate_rotation_unit := rate_rotation_unit, ds := ds.getD (0.0 : α), rate_scale_unit := rate_scale_unit, epoch := epoch.getD (0.0 : α), epoch_unit := epoch_unit } : (Gen.engine.nkg.ShiftParts α)) with
  | .ok shift =>
    t'47 := shift
  | .error reason =>
    return Gen.engine.nkg.Found.Unsupported reason
  let shift := t'47
  return Gen.engine.nkg.Found.Ready #[Gen.engine.nkg.Link.Helmert Gen.engine.nkg.Sense.Forward shift]

@[nospecialize] def Gen.engine.nkg.table_has {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (sql : String) (auth : String) (code : String) : (Except Gen.outside.SqlError Bool) :=
  match (Gen.outside.Connection.query_row (α := α) connection sql #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (_ : (Gen.outside.Row α)) => .ok ()) : (Except Gen.outside.SqlError Unit)) with | .ok () => .ok true | .error Gen.outside.SqlError.QueryReturnedNoRows => .ok false | .error error => .error error

@[nospecialize] def Gen.engine.nkg.required_conv {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (code : String) : (Except Gen.outside.SqlError α) := do
  let t'1 ← (Gen.engine.nkg.conv (α := α)) connection "EPSG" code
  Rs.okOr t'1 Gen.outside.SqlError.QueryReturnedNoRows

@[nospecialize] def Gen.engine.nkg.targets {α : Type} [Num α] (connection : (Gen.outside.Connection α)) : (Except Gen.outside.SqlError (Gen.engine.nkg.Targets α)) := do
  let t'1 ← (Gen.engine.nkg.required_conv (α := α)) connection "9001"
  let t'2 ← (Gen.engine.nkg.required_conv (α := α)) connection "9104"
  let t'3 ← (Gen.engine.nkg.required_conv (α := α)) connection "9202"
  let t'4 ← (Gen.engine.nkg.required_conv (α := α)) connection "1042"
  let t'5 ← (Gen.engine.nkg.required_conv (α := α)) connection "1043"
  let t'6 ← (Gen.engine.nkg.required_conv (α := α)) connection "1041"
  let t'7 ← (Gen.engine.nkg.required_conv (α := α)) connection "1029"
  return ({ metre := t'1, arcsec := t'2, ppm := t'3, metre_per_year := t'4, arcsec_per_year := t'5, ppm_per_year := t'6, year := t'7 } : (Gen.engine.nkg.Targets α))

@[nospecialize] def Gen.engine.nkg.unused_frame {α : Type} [Num α] : (Gen.engine.Frame α) :=
  ({ earth := Gen.ellipsoid.Ellipsoid.grs80 (α := α), factor_es := Gen.ellipsoid.Ellipsoid.es' (α := α) (Gen.ellipsoid.Ellipsoid.grs80 (α := α)), factor_one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) (Gen.ellipsoid.Ellipsoid.grs80 (α := α)), lam0 := (0.0 : α), phi0 := (0.0 : α), x0 := (0.0 : α), y0 := (0.0 : α), z0 := (0.0 : α), k0 := (1.0 : α), to_meter := (1.0 : α), fr_meter := (1.0 : α), vto_meter := (1.0 : α), vfr_meter := (1.0 : α), over := false, geoc := false, from_greenwich := (0.0 : α), lon_wrap := none, prepare := Gen.engine.Prepare.Run } : (Gen.engine.Frame α))

end ProjModel

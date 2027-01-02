-- Written by formal/extract from src/projections/nkg.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.nkg.s00
import ProjModel.Gen.engine.nkg.s01
import ProjModel.Gen.engine.s00
import ProjModel.Gen.gridpath.s07
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projdb.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.nkg.grids_available {α : Type} [Num α] (definition : String) : Bool := Id.run do
  for token in Rs.words definition do
    let some (key, value) := Rs.splitOnce (Rs.trimStartMatches token (Rs.pChar '+')) (Rs.pChar '=')
      | continue
    if ¬ ((match key with | "grids" | "xy_grids" | "z_grids" => true | _ => false) = true) then
      continue
    for name in Rs.split value (Rs.pChar ',') do
      if ((¬ (name.isEmpty = true)) ∧ (¬ ((Rs.startsWith name (Rs.pChar '@')) = true))) ∧ (¬ (((Gen.gridpath.known_available (α := α)) name) = true)) then
        return false
  return true

@[nospecialize] def Gen.engine.nkg.read_other {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : String) (code : String) : (Except Gen.outside.SqlError (Gen.engine.nkg.Found α)) := do
  let t'5 ← (Gen.outside.Connection.query_row (α := α) connection "SELECT method_auth_name, method_code, method_name, grid_name\n         FROM other_transformation WHERE auth_name=?1 AND code=?2" #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (do
          let t'1 ← (Gen.engine.nkg.cell_text (α := α)) row (0 : Int)
          let t'2 ← (Gen.engine.nkg.cell_text (α := α)) row (1 : Int)
          let t'3 ← (Gen.engine.nkg.cell_text (α := α)) row (2 : Int)
          let t'4 ← (Gen.engine.nkg.cell_text (α := α)) row (3 : Int)
          return (t'1, t'2, t'3, t'4))) : (Except Gen.outside.SqlError ((Option String) × (Option String) × (Option String) × (Option String))))
  let (method_auth, method_code, method_name, grid_name) := t'5
  let some method_name'6 := method_name
    | return if grid_name.isSome = true then Gen.engine.nkg.Found.Grid else (Gen.engine.nkg.Found.Unsupported "authority string")
  if (method_code = (some "PROJString")) ∧ (method_auth = (some "PROJ")) then
    if ¬ (((Gen.engine.nkg.grids_available (α := α)) method_name'6) = true) then
      return Gen.engine.nkg.Found.Grid
    return Gen.engine.nkg.Found.Ready #[Gen.engine.nkg.Link.Proj Gen.engine.nkg.Sense.Forward method_name'6]
  if (grid_name.isSome = true) ∨ (((Gen.engine.nkg.needs_grid (α := α)) method_name'6) = true) then
    return Gen.engine.nkg.Found.Grid
  return Gen.engine.nkg.Found.Unsupported "authority string"

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.engine.nkg.describe.Cycle (α : Type) [Num α] where
  engine_nkg_describe : ∀ (connection : (Gen.outside.Connection α)) (auth : String) (code : String) (stack : (Array (String × String))), (Except Gen.outside.SqlError ((Gen.engine.nkg.Found α) × (Array (String × String))))
  engine_nkg_describe_concat : ∀ (connection : (Gen.outside.Connection α)) (auth : String) (code : String) (stack : (Array (String × String))), (Except Gen.outside.SqlError ((Gen.engine.nkg.Found α) × (Array (String × String))))
  engine_nkg_describe_one : ∀ (connection : (Gen.outside.Connection α)) (auth : String) (code : String) (stack : (Array (String × String))), (Except Gen.outside.SqlError ((Gen.engine.nkg.Found α) × (Array (String × String))))

@[nospecialize] def Gen.engine.nkg.describe.once {α : Type} [Num α] (rec' : Unit → Gen.engine.nkg.describe.Cycle α) (connection : (Gen.outside.Connection α)) (auth : String) (code : String) (stack : (Array (String × String))) : (Except Gen.outside.SqlError ((Gen.engine.nkg.Found α) × (Array (String × String)))) := do
  let mut stack := stack
  if (stack.any (fun ((seen_auth, seen_code) : (String × String)) => (decide (seen_auth = auth)) && (decide (seen_code = code)))) = true then
    return (Gen.engine.nkg.Found.Unsupported "authority string", stack)
  stack := stack.push (auth, code)
  let (t'1, t'2) ← (rec' ()).engine_nkg_describe_one connection auth code stack
  stack := t'2
  let found := t'1
  let t'3 := stack.back?
  stack := stack.pop
  return (found, stack)

@[nospecialize] def Gen.engine.nkg.describe_concat.once {α : Type} [Num α] (rec' : Unit → Gen.engine.nkg.describe.Cycle α) (connection : (Gen.outside.Connection α)) (auth : String) (code : String) (stack : (Array (String × String))) : (Except Gen.outside.SqlError ((Gen.engine.nkg.Found α) × (Array (String × String)))) := do
  let mut stack := stack
  let t'1 ← Gen.outside.Connection.prepare (α := α) connection "SELECT step_auth_name, step_code, step_direction\n         FROM concatenated_operation_step\n         WHERE operation_auth_name=?1 AND operation_code=?2\n         ORDER BY step_number"
  let mut statement := t'1
  let t'5 ← (Gen.outside.Statement.query_map (α := α) statement #[(Gen.outside.ValueRef.Text (Rs.bytes auth)), (Gen.outside.ValueRef.Text (Rs.bytes code))] (fun (row : (Gen.outside.Row α)) => (do
          let t'2 ← (Gen.engine.nkg.cell_text (α := α)) row (0 : Int)
          let t'3 ← (Gen.engine.nkg.cell_text (α := α)) row (1 : Int)
          let t'4 ← (Gen.engine.nkg.cell_text (α := α)) row (2 : Int)
          return (t'2, t'3, t'4))) : (Except Gen.outside.SqlError (Array (Except Gen.outside.SqlError ((Option String) × (Option String) × (Option String))))))
  let rows := t'5
  let mut links : (Array (Gen.engine.nkg.Link α)) := #[]
  let mut unsupported : (Option String) := none
  let mut saw_step := false
  for row in rows do
    let t'6 ← row
    let (step_auth, step_code, direction) := t'6
    let (some step_auth'7, some step_code'8) := (step_auth, step_code)
      | return (Gen.engine.nkg.Found.Unsupported "authority string", stack)
    saw_step := true
    let sense := (Gen.engine.nkg.sense_of (α := α)) direction
    let (t'9, t'10) ← (rec' ()).engine_nkg_describe connection step_auth'7 step_code'8 stack
    stack := t'10
    match t'9 with
    | Gen.engine.nkg.Found.Grid =>
      return (Gen.engine.nkg.Found.Grid, stack)
    | Gen.engine.nkg.Found.Missing =>
      return (Gen.engine.nkg.Found.Unsupported "authority string", stack)
    | Gen.engine.nkg.Found.Unsupported reason =>
      unsupported := some reason
    | Gen.engine.nkg.Found.Ready more =>
      if unsupported.isNone = true then
        links := links ++ (more.map (fun (link : (Gen.engine.nkg.Link α)) => Gen.engine.nkg.Link.with_sense (α := α) link sense))
  if ¬ (saw_step = true) then
    return (Gen.engine.nkg.Found.Unsupported "authority string", stack)
  match unsupported with
  | some reason =>
    return (Gen.engine.nkg.Found.Unsupported reason, stack)
  | _ =>
    pure ()
  return (Gen.engine.nkg.Found.Ready links, stack)

@[nospecialize] def Gen.engine.nkg.describe_one.once {α : Type} [Num α] (rec' : Unit → Gen.engine.nkg.describe.Cycle α) (connection : (Gen.outside.Connection α)) (auth : String) (code : String) (stack : (Array (String × String))) : (Except Gen.outside.SqlError ((Gen.engine.nkg.Found α) × (Array (String × String)))) := do
  let mut stack := stack
  let t'1 ← (Gen.engine.nkg.table_has (α := α)) connection "SELECT 1 FROM concatenated_operation WHERE auth_name=?1 AND code=?2" auth code
  if t'1 = true then
    let t'4 := (rec' ()).engine_nkg_describe_concat connection auth code stack
    match t'4 with
    | .ok (t'2, t'3) =>
      stack := t'3
    | .error _ => pure ()
    let t'5 ← Except.map (fun x => x.1) t'4
    return (t'5, stack)
  let t'6 ← (Gen.engine.nkg.table_has (α := α)) connection "SELECT 1 FROM helmert_transformation WHERE auth_name=?1 AND code=?2" auth code
  if t'6 = true then
    let t'7 ← (Gen.engine.nkg.targets (α := α)) connection
    let targets := t'7
    let t'8 ← (Gen.engine.nkg.read_helmert (α := α)) connection auth code targets
    return (t'8, stack)
  let t'9 ← (Gen.engine.nkg.table_has (α := α)) connection "SELECT 1 FROM other_transformation WHERE auth_name=?1 AND code=?2" auth code
  if t'9 = true then
    let t'10 ← (Gen.engine.nkg.read_other (α := α)) connection auth code
    return (t'10, stack)
  let t'11 ← (Gen.engine.nkg.table_has (α := α)) connection "SELECT 1 FROM grid_transformation WHERE auth_name=?1 AND code=?2" auth code
  if t'11 = true then
    return (Gen.engine.nkg.Found.Grid, stack)
  return (Gen.engine.nkg.Found.Missing, stack)

@[nospecialize] def Gen.engine.nkg.describe.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.engine.nkg.describe.Cycle α :=
  match n with
  | 0 => fun _ => {
      engine_nkg_describe := fun connection auth code stack => default
      engine_nkg_describe_concat := fun connection auth code stack => default
      engine_nkg_describe_one := fun connection auth code stack => default
    }
  | n + 1 => fun _ => {
      engine_nkg_describe := fun connection auth code stack => Gen.engine.nkg.describe.once (α := α) (Gen.engine.nkg.describe.deep (α := α) n) connection auth code stack
      engine_nkg_describe_concat := fun connection auth code stack => Gen.engine.nkg.describe_concat.once (α := α) (Gen.engine.nkg.describe.deep (α := α) n) connection auth code stack
      engine_nkg_describe_one := fun connection auth code stack => Gen.engine.nkg.describe_one.once (α := α) (Gen.engine.nkg.describe.deep (α := α) n) connection auth code stack
    }

@[nospecialize] def Gen.engine.nkg.describe {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : String) (code : String) (stack : (Array (String × String))) : (Except Gen.outside.SqlError ((Gen.engine.nkg.Found α) × (Array (String × String)))) :=
  Gen.engine.nkg.describe.once (α := α) (Gen.engine.nkg.describe.deep (α := α) Rs.loopFuel) connection auth code stack

@[nospecialize] def Gen.engine.nkg.describe_concat {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : String) (code : String) (stack : (Array (String × String))) : (Except Gen.outside.SqlError ((Gen.engine.nkg.Found α) × (Array (String × String)))) :=
  Gen.engine.nkg.describe_concat.once (α := α) (Gen.engine.nkg.describe.deep (α := α) Rs.loopFuel) connection auth code stack

@[nospecialize] def Gen.engine.nkg.describe_one {α : Type} [Num α] (connection : (Gen.outside.Connection α)) (auth : String) (code : String) (stack : (Array (String × String))) : (Except Gen.outside.SqlError ((Gen.engine.nkg.Found α) × (Array (String × String)))) :=
  Gen.engine.nkg.describe_one.once (α := α) (Gen.engine.nkg.describe.deep (α := α) Rs.loopFuel) connection auth code stack

@[nospecialize] def Gen.engine.nkg.load {α : Type} [Num α] (code : String) : (Except Gen.engine.CreateError (Gen.engine.nkg.Found α)) :=
  (match ((Gen.projdb.with_db (α := α)) (fun (connection : (Gen.outside.Connection α)) => (do
          let t'3 := Gen.engine.nkg.describe (α := α) connection "NKG" code #[]
          match t'3 with
          | .ok (t'1, t'2) =>
            pure ()
          | .error _ => pure ()
          Except.map (fun x => x.1) t'3)) : (Except Gen.projdb.DbFail (Gen.engine.nkg.Found α))) with | .ok found => .ok found | .error (Gen.projdb.DbFail.Open _) | .error (Gen.projdb.DbFail.Sql _) => .error (Gen.engine.CreateError.Unsupported "proj.db"))

end ProjModel

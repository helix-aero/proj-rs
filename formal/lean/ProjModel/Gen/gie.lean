-- Written by formal/extract from src/gie.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.datadir.s01
import ProjModel.Gen.datadir.s03
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.engine.s16
import ProjModel.Gen.network.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.gie.Config where
  network : Bool
  grid_dirs : (Array String)
deriving Inhabited, Repr, DecidableEq

structure Gen.gie.Counts where
  passed : Int
  failed : Int
  skipped : Int
deriving Inhabited, Repr, DecidableEq

inductive Gen.gie.Readiness where
  | Ready
  | Unsupported
  | Rejected
  | RejectedNoInverse
deriving Inhabited, Repr, DecidableEq
def Gen.gie.Readiness.toIdx : Gen.gie.Readiness → Int
  | .Ready => 0
  | .Unsupported => 1
  | .Rejected => 2
  | .RejectedNoInverse => 3

structure Gen.gie.OpState (α : Type) where
  readiness : Gen.gie.Readiness
  operation : (Option (Gen.engine.Operation α))
  definition : String
  inverse : Bool
  tolerance : α
  accepted : (Gen.engine.Coord α)
  skip_rest : Bool
  crs_src : String
  crs_dst : String
  crs_pair : Bool
  swap_xy : Bool
  config : Gen.gie.Config
deriving Inhabited

structure Gen.gie.Report where
  counts : Gen.gie.Counts
  notes : (Array String)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.gie.config_from_env {α : Type} [Num α] : Gen.gie.Config :=
  ({ network := (Gen.network.context (α := α)).enabled, grid_dirs := Gen.datadir.Lookup.directories (α := α) ((Gen.datadir.Lookup.of (α := α)) (Gen.network.context (α := α))) } : Gen.gie.Config)

@[nospecialize] def Gen.gie.decorative {α : Type} [Num α] (line : String) : Bool := Id.run do
  let mut chars := Rs.chars line
  let t'1 := Rs.getO chars 0
  chars := Rs.slice chars 1 (Int.ofNat chars.size)
  let some first := t'1
    | return false
  if (((Rs.isAlnum (Rs.cp first)) = true) ∨ (first = '+')) ∨ (first = '<') then
    return false
  return decide ((Int.ofNat ((Rs.slice (Rs.chars line) 0 (5 : Int)).filter (fun (ch : Char) => decide (ch = first))).size) ≥ (5 : Int))

@[nospecialize] def Gen.gie.deg_to_rad {α : Type} [Num α] (coord : (Gen.engine.Coord α)) : (Gen.engine.Coord α) :=
  ({ x := Rs.toRadians coord.x, y := Rs.toRadians coord.y, z := coord.z, t := coord.t } : (Gen.engine.Coord α))

@[nospecialize] def Gen.gie.deviation {α : Type} [Num α] (state : (Gen.gie.OpState α)) (operation : (Gen.engine.Operation α)) (got : (Gen.engine.Coord α)) (expected : (Gen.engine.Coord α)) (inverse : Bool) : α := Id.run do
  let mut got := got
  let mut expected := expected
  if ((Num.isNan got.x) = true) ∧ ((Num.isNan expected.x) = true) then
    return (0.0 : α)
  if (Gen.engine.Operation.angular_output (α := α) operation inverse) = true then
    expected := (Gen.gie.deg_to_rad (α := α)) expected
    let (a, es) := Gen.engine.Operation.distance_ellipsoid (α := α) operation
    return (Gen.engine.lpz_dist (α := α)) a es expected got
  if (state.crs_pair = true) ∧ ((Gen.engine.Operation.degree_output (α := α) operation inverse) = true) then
    expected := (Gen.gie.deg_to_rad (α := α)) expected
    got := (Gen.gie.deg_to_rad (α := α)) got
    if state.swap_xy = true then
      let t'1 := expected.x
      expected := ({ expected with x := expected.y } : (Gen.engine.Coord α))
      expected := ({ expected with y := t'1 } : (Gen.engine.Coord α))
      let t'2 := got.x
      got := ({ got with x := got.y } : (Gen.engine.Coord α))
      got := ({ got with y := t'2 } : (Gen.engine.Coord α))
    let (a, es) := Gen.engine.Operation.distance_ellipsoid (α := α) operation
    return (Gen.engine.lpz_dist (α := α)) a es expected got
  return (Gen.engine.xyz_dist (α := α)) expected got

@[noinline, nospecialize] def Gen.gie.grid_present.hit {α : Type} [Num α] (a0 : String) (a1 : Gen.gie.Config) : Bool :=
  dbgTrace "opaque gie::grid_present" fun _ => default
@[implemented_by Gen.gie.grid_present.hit] opaque Gen.gie.grid_present {α : Type} [Num α] (a0 : String) (a1 : Gen.gie.Config) : Bool

@[nospecialize] def Gen.gie.open_crs {α : Type} [Num α] (state : (Gen.gie.OpState α)) : (Gen.gie.OpState α) := Id.run do
  let mut state := state
  if (state.crs_src.isEmpty = true) ∨ (state.crs_dst.isEmpty = true) then
    return state
  let t'1 := state.crs_src
  state := ({ state with crs_src := default } : (Gen.gie.OpState α))
  let source := t'1
  let t'2 := state.crs_dst
  state := ({ state with crs_dst := default } : (Gen.gie.OpState α))
  let target := t'2
  state := ({ state with inverse := false } : (Gen.gie.OpState α))
  state := ({ state with tolerance := (5.0e-4 : α) } : (Gen.gie.OpState α))
  state := ({ state with skip_rest := false } : (Gen.gie.OpState α))
  state := ({ state with crs_pair := false } : (Gen.gie.OpState α))
  state := ({ state with swap_xy := false } : (Gen.gie.OpState α))
  state := ({ state with definition := source ++ " -> " ++ target } : (Gen.gie.OpState α))
  match (Gen.engine.CrsPipeline.create (α := α)) source target with
  | .ok built =>
    state := ({ state with swap_xy := built.lat_or_northing_first } : (Gen.gie.OpState α))
    state := ({ state with crs_pair := true } : (Gen.gie.OpState α))
    state := ({ state with operation := some built.operation } : (Gen.gie.OpState α))
    state := ({ state with readiness := Gen.gie.Readiness.Ready } : (Gen.gie.OpState α))
  | .error (Gen.engine.CreateError.UnknownProj _) | .error (Gen.engine.CreateError.UnknownParameter _) | .error (Gen.engine.CreateError.Unsupported _) =>
    state := ({ state with operation := none } : (Gen.gie.OpState α))
    state := ({ state with readiness := Gen.gie.Readiness.Unsupported } : (Gen.gie.OpState α))
  | .error (Gen.engine.CreateError.IllegalValue _) | .error (Gen.engine.CreateError.MissingArgument _) | .error (Gen.engine.CreateError.Rejected _ _) | .error Gen.engine.CreateError.NoShape | .error (Gen.engine.CreateError.Syntax _) =>
    state := ({ state with operation := none } : (Gen.gie.OpState α))
    state := ({ state with readiness := Gen.gie.Readiness.Rejected } : (Gen.gie.OpState α))
  | .error (Gen.engine.CreateError.NoInverse _) =>
    state := ({ state with operation := none } : (Gen.gie.OpState α))
    state := ({ state with readiness := Gen.gie.Readiness.RejectedNoInverse } : (Gen.gie.OpState α))
  return state

@[nospecialize] def Gen.gie.take_tolerance_number {α : Type} [Num α] (text : String) : (Option (α × String)) := do
  let mut end' := (0 : Int)
  let bytes := Rs.bytes text
  if ((Rs.getO bytes 0) = (some (43 : Int))) ∨ ((Rs.getO bytes 0) = (some (45 : Int))) then
    end' := (1 : Int)
  let mut saw := false
  let mut dot := false
  for _ in [0:Rs.loopFuel] do
    if ¬ (end' < (Int.ofNat bytes.size)) then break
    let t'1 := Rs.idx bytes end'
    let part__2 := t'1
    if ((48 : Int) ≤ part__2 ∧ part__2 ≤ (57 : Int)) then
      saw := true
      end' := end' + (1 : Int)
    else
      match t'1 with
      | 95 =>
        let t'5 := end'
        end' := end' + (1 : Int)
      | 46 =>
        let t'8 := end'
        if (¬ (dot = true)) then
          dot := true
          end' := end' + (1 : Int)
        else
          match t'1 with
          | 101 | 69 =>
            let t'11 := end'
            if (saw = true) then
              let exp := end' + (1 : Int)
              let mut cursor := exp
              if (cursor < (Int.ofNat bytes.size)) ∧ (((Rs.idx bytes cursor) = (43 : Int)) ∨ ((Rs.idx bytes cursor) = (45 : Int))) then
                cursor := cursor + (1 : Int)
              let digits := cursor
              for _ in [0:Rs.loopFuel] do
                if ¬ ((cursor < (Int.ofNat bytes.size)) ∧ ((Rs.isDigit (Rs.idx bytes cursor)) = true)) then break
                cursor := cursor + (1 : Int)
              if cursor > digits then
                end' := cursor
              break
            else
              match t'1 with
              | _ =>
                let t'14 := end'
                break
          | _ =>
            match t'1 with
            | _ =>
              let t'17 := end'
              break
      | _ =>
        match t'1 with
        | 101 | 69 =>
          let t'20 := end'
          if (saw = true) then
            let exp := end' + (1 : Int)
            let mut cursor := exp
            if (cursor < (Int.ofNat bytes.size)) ∧ (((Rs.idx bytes cursor) = (43 : Int)) ∨ ((Rs.idx bytes cursor) = (45 : Int))) then
              cursor := cursor + (1 : Int)
            let digits := cursor
            for _ in [0:Rs.loopFuel] do
              if ¬ ((cursor < (Int.ofNat bytes.size)) ∧ ((Rs.isDigit (Rs.idx bytes cursor)) = true)) then break
              cursor := cursor + (1 : Int)
            if cursor > digits then
              end' := cursor
            break
          else
            match t'1 with
            | _ =>
              let t'23 := end'
              break
        | _ =>
          match t'1 with
          | _ =>
            let t'26 := end'
            break
  if ¬ (saw = true) then
    return (← none)
  let t'27 ← (Rs.parseF (Rs.replace (Rs.sliceStr text 0 end') (Rs.pChar '_') "") : Except Unit α).toOption
  let value := t'27
  some (value, Rs.sliceStr text end' (Rs.slen text))

@[nospecialize] def Gen.gie.scaled_tolerance {α : Type} [Num α] (args : String) : (Option α) := do
  let args'1 := Rs.trim args
  let t'2 ← (Gen.gie.take_tolerance_number (α := α)) args'1
  let (number, rest) := t'2
  let unit := Rs.trim rest
  let scale := match unit with | "km" => (1000.0 : α) | "m" => (1.0 : α) | "dm" => (0.1 : α) | "cm" => (0.01 : α) | "mm" => (0.001 : α) | "um" => (1.0e-6 : α) | "nm" => (1.0e-9 : α) | "rad" => (111319.4908 : α) * ((180.0 : α) / (Num.pi : α)) | "deg" => (111319.4908 : α) | _ => (1.0 : α)
  some (number * scale)

@[nospecialize] def Gen.gie.errno_name {α : Type} [Num α] (error : Gen.engine.TransformError) : String :=
  match error with | Gen.engine.TransformError.OutsideDomain => "coord_transfm_outside_projection_domain" | Gen.engine.TransformError.OutsideGrid => "coord_transfm_outside_grid" | Gen.engine.TransformError.MissingTime => "coord_transfm_missing_time" | Gen.engine.TransformError.InvalidCoord => "coord_transfm_invalid_coord" | Gen.engine.TransformError.NoInverse => "no_inverse_op" | Gen.engine.TransformError.NonFinite => "coord_transfm_invalid_coord" | Gen.engine.TransformError.NetworkUnavailable => "network_error"

@[nospecialize] def Gen.gie.step {α : Type} [Num α] (operation : (Gen.engine.Operation α)) (inverse : Bool) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  if inverse = true then (Gen.engine.Operation.inverse (α := α) operation coord) else (Gen.engine.Operation.forward (α := α) operation coord)

@[nospecialize] def Gen.gie.transform {α : Type} [Num α] (state : (Gen.gie.OpState α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Rs.okOr state.operation Gen.engine.TransformError.NoInverse
  let operation := t'1
  let inverse := state.inverse
  let input := if (Gen.engine.Operation.angular_input (α := α) operation inverse) = true then ((Gen.gie.deg_to_rad (α := α)) state.accepted) else state.accepted
  (Gen.gie.step (α := α)) operation inverse input

@[nospecialize] def Gen.gie.score_expect {α : Type} [Num α] (args : String) (state : (Gen.gie.OpState α)) (counts : Gen.gie.Counts) (notes : (Array String)) : (Gen.gie.Counts × (Array String)) := Id.run do
  let mut counts := counts
  let mut notes := notes
  if (state.skip_rest = true) ∨ ((match state.readiness with | Gen.gie.Readiness.Unsupported => true | _ => false) = true) then
    counts := ({ counts with skipped := counts.skipped + (1 : Int) } : Gen.gie.Counts)
    return (counts, notes)
  match Rs.stripPrefix args (Rs.pStr "failure") with
  | some errno =>
    let wanted := Rs.getO (Rs.words errno) (1 : Int)
    let got := match state.readiness with | Gen.gie.Readiness.Rejected => some "invalid_op" | Gen.gie.Readiness.RejectedNoInverse => some "no_inverse_op" | Gen.gie.Readiness.Ready => Option.map (Gen.gie.errno_name (α := α)) (Rs.errOf ((Gen.gie.transform (α := α)) state)) | Gen.gie.Readiness.Unsupported => none
    if ((Option.map (fun (name : String) => (Option.map (fun (item : String) => (Rs.startsWith name (Rs.pStr item)) || (Rs.startsWith item (Rs.pStr name))) wanted).getD true) got).getD false) = true then
      counts := ({ counts with passed := counts.passed + (1 : Int) } : Gen.gie.Counts)
    else
      counts := ({ counts with failed := counts.failed + (1 : Int) } : Gen.gie.Counts)
      notes := notes.push "failure errno [{:?}] wanted {wanted:?} got {got:?}"
    return (counts, notes)
  | _ =>
    pure ()
  if ¬ ((match state.readiness with | Gen.gie.Readiness.Ready => true | _ => false) = true) then
    counts := ({ counts with failed := counts.failed + (1 : Int) } : Gen.gie.Counts)
    notes := notes.push ("rejected [" ++ state.definition ++ "] expected " ++ args)
    return (counts, notes)
  let some operation := state.operation
    | counts := ({ counts with failed := counts.failed + (1 : Int) } : Gen.gie.Counts)
      return (counts, notes)
  let some (expected, dims) := (Gen.engine.parse_gie_coord (α := α)) args
    | counts := ({ counts with failed := counts.failed + (1 : Int) } : Gen.gie.Counts)
      notes := notes.push ("could not parse expect " ++ args)
      return (counts, notes)
  let inverse := state.inverse
  let input := if (Gen.engine.Operation.angular_input (α := α) operation inverse) = true then ((Gen.gie.deg_to_rad (α := α)) state.accepted) else state.accepted
  let transformed := if inverse = true then (Gen.engine.Operation.inverse (α := α) operation input) else (Gen.engine.Operation.forward (α := α) operation input)
  let .ok got := transformed
    | counts := ({ counts with failed := counts.failed + (1 : Int) } : Gen.gie.Counts)
      notes := notes.push ("transform failed [" ++ state.definition ++ "] expected " ++ args)
      return (counts, notes)
  let mut got := got
  if dims < (4 : Int) then
    got := ({ got with t := (0.0 : α) } : (Gen.engine.Coord α))
  if dims < (3 : Int) then
    got := ({ got with z := (0.0 : α) } : (Gen.engine.Coord α))
  let distance := (Gen.gie.deviation (α := α)) state operation got expected inverse
  if distance ≤ state.tolerance then
    counts := ({ counts with passed := counts.passed + (1 : Int) } : Gen.gie.Counts)
  else
    counts := ({ counts with failed := counts.failed + (1 : Int) } : Gen.gie.Counts)
    notes := notes.push ("deviation " ++ (Num.disp distance) ++ " m > " ++ (Num.disp state.tolerance) ++ " m [" ++ state.definition ++ "] expected " ++ args ++ " got " ++ (Num.fixed 6 got.x) ++ " " ++ (Num.fixed 6 got.y))
  return (counts, notes)

@[nospecialize] def Gen.gie.score_roundtrip {α : Type} [Num α] (args : String) (state : (Gen.gie.OpState α)) (counts : Gen.gie.Counts) (notes : (Array String)) : (Gen.gie.Counts × (Array String)) := Id.run do
  let mut counts := counts
  let mut notes := notes
  if (state.skip_rest = true) ∨ (¬ ((match state.readiness with | Gen.gie.Readiness.Ready => true | _ => false) = true)) then
    counts := ({ counts with skipped := counts.skipped + (1 : Int) } : Gen.gie.Counts)
    return (counts, notes)
  let some operation := state.operation
    | counts := ({ counts with skipped := counts.skipped + (1 : Int) } : Gen.gie.Counts)
      return (counts, notes)
  let mut parts := Rs.words args
  let t'2 := Rs.getO parts 0
  parts := Rs.slice parts 1 (Int.ofNat parts.size)
  let trips := (t'2.bind (fun (text : String) => (Rs.parseInt 0 (2 ^ 64 - 1) text).toOption)).getD (100 : Int)
  let t'3 := Rs.getO parts 0
  parts := Rs.slice parts 1 (Int.ofNat parts.size)
  let tolerance := (t'3.bind (Gen.gie.scaled_tolerance (α := α))).getD state.tolerance
  let inverse := state.inverse
  let mut coord := if (Gen.engine.Operation.angular_input (α := α) operation inverse) = true then ((Gen.gie.deg_to_rad (α := α)) state.accepted) else state.accepted
  let original := coord
  let first := (Gen.gie.step (α := α)) operation inverse coord
  let .ok coord_now := first
    | counts := ({ counts with failed := counts.failed + (1 : Int) } : Gen.gie.Counts)
      notes := notes.push "roundtrip failed on the first half-step"
      return (counts, notes)
  let mut coord_now := coord_now
  coord := coord_now
  for _ in Rs.rangeI (0 : Int) (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (trips - (1 : Int)))) do
    let mut t'4 : (Gen.engine.Coord α) := default
    match (Gen.gie.step (α := α)) operation (!inverse) coord with
    | .ok value =>
      t'4 := value
    | .error _ =>
      counts := ({ counts with failed := counts.failed + (1 : Int) } : Gen.gie.Counts)
      return (counts, notes)
    let back := t'4
    match (Gen.gie.step (α := α)) operation inverse back with
    | .ok value =>
      coord := value
    | .error _ =>
      counts := ({ counts with failed := counts.failed + (1 : Int) } : Gen.gie.Counts)
      return (counts, notes)
  let mut t'5 : (Gen.engine.Coord α) := default
  match (Gen.gie.step (α := α)) operation (!inverse) coord with
  | .ok value =>
    t'5 := value
  | .error _ =>
    counts := ({ counts with failed := counts.failed + (1 : Int) } : Gen.gie.Counts)
    return (counts, notes)
  coord_now := t'5
  let distance := if ((((Num.isNan original.x) = true) ∧ ((Num.isNan coord_now.x) = true)) ∧ ((Num.isNan coord_now.y) = true)) ∧ ((Num.isNan coord_now.z) = true) then (0.0 : α) else (if (Gen.engine.Operation.angular_input (α := α) operation inverse) = true then (let (a, es) := Gen.engine.Operation.distance_ellipsoid (α := α) operation; (Gen.engine.lpz_dist (α := α)) a es original coord_now) else ((Gen.engine.xyz_dist (α := α)) original coord_now))
  if distance ≤ tolerance then
    counts := ({ counts with passed := counts.passed + (1 : Int) } : Gen.gie.Counts)
  else
    counts := ({ counts with failed := counts.failed + (1 : Int) } : Gen.gie.Counts)
    notes := notes.push ("roundtrip deviation " ++ (Num.disp distance) ++ " m > " ++ (Num.disp tolerance) ++ " m")
  return (counts, notes)

@[nospecialize] def Gen.gie.dispatch {α : Type} [Num α] (tag : String) (args : String) (state : (Gen.gie.OpState α)) (counts : Gen.gie.Counts) (notes : (Array String)) : ((Gen.gie.OpState α) × Gen.gie.Counts × (Array String)) := Id.run do
  let mut state := state
  let mut counts := counts
  let mut notes := notes
  match tag with
  | "operation" =>
    state := ({ state with definition := args } : (Gen.gie.OpState α))
    state := ({ state with inverse := false } : (Gen.gie.OpState α))
    state := ({ state with tolerance := (5.0e-4 : α) } : (Gen.gie.OpState α))
    state := ({ state with skip_rest := false } : (Gen.gie.OpState α))
    state := ({ state with accepted := (Gen.engine.Coord.xy (α := α)) (0.0 : α) (0.0 : α) } : (Gen.gie.OpState α))
    state := ({ state with crs_pair := false } : (Gen.gie.OpState α))
    state := ({ state with swap_xy := false } : (Gen.gie.OpState α))
    state := ({ state with crs_src := "" } : (Gen.gie.OpState α))
    state := ({ state with crs_dst := "" } : (Gen.gie.OpState α))
    match (Gen.engine.Operation.create (α := α)) args with
    | .ok operation =>
      state := ({ state with operation := some operation } : (Gen.gie.OpState α))
      state := ({ state with readiness := Gen.gie.Readiness.Ready } : (Gen.gie.OpState α))
    | .error (Gen.engine.CreateError.UnknownProj _) | .error (Gen.engine.CreateError.UnknownParameter _) | .error (Gen.engine.CreateError.Unsupported _) =>
      state := ({ state with operation := none } : (Gen.gie.OpState α))
      state := ({ state with readiness := Gen.gie.Readiness.Unsupported } : (Gen.gie.OpState α))
    | .error (Gen.engine.CreateError.IllegalValue _) | .error (Gen.engine.CreateError.MissingArgument _) | .error (Gen.engine.CreateError.Rejected _ _) | .error Gen.engine.CreateError.NoShape | .error (Gen.engine.CreateError.Syntax _) =>
      state := ({ state with operation := none } : (Gen.gie.OpState α))
      state := ({ state with readiness := Gen.gie.Readiness.Rejected } : (Gen.gie.OpState α))
    | .error (Gen.engine.CreateError.NoInverse _) =>
      state := ({ state with operation := none } : (Gen.gie.OpState α))
      state := ({ state with readiness := Gen.gie.Readiness.RejectedNoInverse } : (Gen.gie.OpState α))
  | "direction" =>
    let word := Rs.trim args
    state := ({ state with inverse := (((Rs.startsWith word (Rs.pChar 'i')) || (Rs.startsWith word (Rs.pChar 'I'))) || (Rs.startsWith word (Rs.pChar 'r'))) || (Rs.startsWith word (Rs.pChar 'R')) } : (Gen.gie.OpState α))
  | "tolerance" =>
    match (Gen.gie.scaled_tolerance (α := α)) args with
    | some value =>
      state := ({ state with tolerance := value } : (Gen.gie.OpState α))
    | _ =>
      pure ()
  | "require_grid" =>
    if ¬ (((Gen.gie.grid_present (α := α)) args state.config) = true) then
      state := ({ state with skip_rest := true } : (Gen.gie.OpState α))
  | "crs_src" =>
    state := ({ state with crs_src := args } : (Gen.gie.OpState α))
    let t'7 := Gen.gie.open_crs (α := α) state
    state := t'7
  | "crs_dst" =>
    state := ({ state with crs_dst := args } : (Gen.gie.OpState α))
    let t'10 := Gen.gie.open_crs (α := α) state
    state := t'10
  | "accept" =>
    match (Gen.engine.parse_gie_coord (α := α)) args with
    | some (coord, _) =>
      state := ({ state with accepted := coord } : (Gen.gie.OpState α))
    | _ =>
      pure ()
  | "expect" =>
    let (t'14, t'15) := Gen.gie.score_expect (α := α) args state counts notes
    counts := t'14
    notes := t'15
  | "roundtrip" =>
    let (t'18, t'19) := Gen.gie.score_roundtrip (α := α) args state counts notes
    counts := t'18
    notes := t'19
  | "skip" =>
    state := ({ state with skip_rest := true } : (Gen.gie.OpState α))
  | _ =>
    pure ()
  return (state, counts, notes)

@[noinline, nospecialize] def Gen.gie.run_gie.hit {α : Type} [Num α] (a0 : String) (a1 : Gen.gie.Config) : (Gen.gie.Counts × (Array String)) :=
  dbgTrace "opaque gie::run_gie" fun _ => default
@[implemented_by Gen.gie.run_gie.hit] opaque Gen.gie.run_gie {α : Type} [Num α] (a0 : String) (a1 : Gen.gie.Config) : (Gen.gie.Counts × (Array String))

@[nospecialize] def Gen.gie.run_text {α : Type} [Num α] (text : String) (config : Gen.gie.Config) : Gen.gie.Report :=
  (let (counts, notes) := (Gen.gie.run_gie (α := α)) text config; ({ counts := counts, notes := notes } : Gen.gie.Report))

@[nospecialize] def Gen.gie.split_tag {α : Type} [Num α] (line : String) : (String × String) := Id.run do
  let TAGS : (Array String) := #["operation", "accept", "expect", "roundtrip", "direction", "tolerance",
    "require_grid", "ignore", "skip", "banner", "verbose", "echo",
    "crs_src", "crs_dst", "use_proj4_init_rules"]
  for tag in TAGS do
    if ((line = tag) ∨ ((Rs.startsWith line (Rs.pStr (tag ++ " "))) = true)) ∨ ((Rs.startsWith line (Rs.pStr (tag ++ "\t"))) = true) then
      return (tag, Rs.trim (Rs.sliceStr line (Rs.slen tag) (Rs.slen line)))
  return ("", line)

@[nospecialize] def Gen.gie.strip_comment {α : Type} [Num α] (line : String) : String :=
  (Rs.getO (Rs.split line (Rs.pChar '#')) 0).getD line

end ProjModel

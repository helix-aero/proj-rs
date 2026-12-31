import ProjProofs.LemmasC
import ProjModel.Gen.bin.cs2cs

/-! # `cs2cs`: the program, from its arguments to its exit code -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.U1Command

open Gen.bin.cs2cs Gen.height_axis LotC Lean Meta Elab Tactic

variable {α : Type} [Num α]

/-- What the program leaves: its exit code, its standard output, its error output, and the standard input after it. -/
abbrev U1Left := Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File

/-- The files named on the command line, in order; `-` is the standard input. A file that does not open is reported and passed over, and the exit code does not change; a file whose text cannot be read ends the program with its code. -/
def u1_files (prog : String) (job : Job α) : List String → Bool → Gen.outside.Sink → Gen.outside.Sink → Gen.outside.File → U1Left
  | [], _, out, err, input => (0, out, err, input)
  | file :: files, used, out, err, input =>
    if file = "-" then
      match read_buf input job used out err with
      | (code, input, used, out, err) => if code ≠ 0 then (code, out, err, input) else u1_files prog job files used out err input
    else match Gen.outside.File.open' (α := α) file with
      | .ok handle => (match read_buf handle job used out err with
        | (code, _, used, out, err) => if code ≠ 0 then (code, out, err, input) else u1_files prog job files used out err input)
      | .error error => u1_files prog job files used out (report (α := α) prog (-2) ("input file: " ++ file) (some error) err) input

/-- The files, or the standard input when none is named. -/
def u1_read (prog : String) (job : Job α) (files : Array String) (out err : Gen.outside.Sink) (input : Gen.outside.File) : U1Left :=
  if files.isEmpty = true then match read_buf input job false out err with
    | (code, input, _, out, err) => (code, out, err, input)
  else u1_files prog job files.toList false out err input

/-- A text on the standard output; a closed one takes nothing. -/
def u1_write (out : Gen.outside.Sink) (text : String) : Gen.outside.Sink :=
  match out.write_all (α := α) (Rs.bytes text) with
  | .ok out => out
  | .error _ => out

/-- The four lines of `-v`: the two definitions as they were given. -/
def u1_banner (opts : Options α) (out : Gen.outside.Sink) : Gen.outside.Sink :=
  if opts.monitor = true then
    let out := u1_write (α := α) out (String.singleton opts.tag ++ " ---- From Coordinate System ----\n")
    let out := u1_write (α := α) out (opts.sides.1 ++ "\n")
    let out := u1_write (α := α) out (String.singleton opts.tag ++ " ---- To Coordinate System ----\n")
    u1_write (α := α) out (opts.sides.2 ++ "\n")
  else out

/-- What is done with each line: the engine, how the numbers are written, and the options that count there. -/
def u1_job (opts : Options α) (engine : Engine α) (src dst : Side α) (source_epoch target_epoch : Option α) (heights : HeightAxis × HeightAxis) : Job α :=
  { engine := engine, style := style_for opts dst.layout, echo := opts.echo, reverse_out := opts.reverse_out, error_text := opts.error_text, tag := opts.tag,
    src_dynamic := src.dynamic && source_epoch.isNone, dst_dynamic := dst.dynamic && target_epoch.isNone,
    degree_in := decide (Layout.beq src.layout .DegreeLongLat = true), reverse_in := opts.reverse_in,
    lat_first := engine.lat_first && dst.layout.is_geographic, dst_to_degrees := (match dst.layout with | .AngularLongLat k => k | _ => (1.0 : α)),
    epoch := source_epoch.or target_epoch, heights := heights }

/-- The pair asked to `build_engine`: without `--3d` the target loses the geoid model that the source has no height for; the axes of heights that point down are turned up, and kept aside. -/
def u1_pair (opts : Options α) (source target : String) (source_epoch target_epoch : Option α) : Pair α × HeightAxis × HeightAxis :=
  let target := if opts.promote_3d = true then target else geoid_without_height (α := α) source target
  (⟨(HeightAxis.split (α := α) source).2, (HeightAxis.split (α := α) target).2, if opts.promote_3d = true then .To3d else .Off, (source_epoch, target_epoch)⟩,
    (HeightAxis.split (α := α) source).1, (HeightAxis.split (α := α) target).1)

/-- The filter that the command line asks. -/
def u1_filter (opts : Options α) : Gen.iso19111.select.CandidateFilter α :=
  { accuracy := opts.accuracy, ballpark := if opts.allow_ballpark = true then .Allowed else .Forbidden, area_of_interest := none }

/-- The report of a pair that no engine serves: always the exit code 3. A refusal for a grid has no blank line before it when `PROJ_DISPLAY_PROGRAM_NAME` is `NO`. -/
def u1_unserved (prog : String) (error : InitError) (err : Gen.outside.Sink) : Gen.outside.Sink :=
  match error with
  | .Cause text => report (α := α) prog 3 ("cannot initialize transformation\ncause: " ++ text) none err
  | .Grid text => if (Gen.outside.var (α := α) "PROJ_DISPLAY_PROGRAM_NAME").toOption = some "NO" then
      (err.print (α := α) (text ++ "\n")).print (α := α) "program abnormally terminated\n"
    else report (α := α) prog 3 text none err

/-- From the two definitions to the end. -/
def u1_start (prog : String) (opts : Options α) (area : Option (Gen.proj.Area α)) (src dst : Side α) (source target : String) (source_epoch target_epoch : Option α)
    (out err : Gen.outside.Sink) (input : Gen.outside.File) : U1Left :=
  match build_engine (u1_pair opts source target source_epoch target_epoch).1 area opts.area_name opts.only_best (u1_filter opts) opts.authority err with
  | .error (error, err) => (3, out, u1_unserved (α := α) prog error err, input)
  | .ok (built, err) => u1_read prog (u1_job opts built.engine src dst source_epoch target_epoch (u1_pair opts source target source_epoch target_epoch).2)
      opts.files (u1_banner opts out) (trace_path built err) input

/-- The two definitions and their epochs: the pair is resolved, each side is raised to 3D by its name when the other has a height, then the epoch of the source is read, then that of the target. The first refusal is reported and its code is the exit code. -/
def u1_sides (prog : String) (opts : Options α) (area : Option (Gen.proj.Area α)) (out err : Gen.outside.Sink) (input : Gen.outside.File) : U1Left :=
  match resolve_pair opts (Catalog.open' (α := α)) err with
  | .error (e, err) => (exit_code (α := α) e.code, out, report (α := α) prog e.code e.message none err, input)
  | .ok ((source, target, src, dst), err) =>
    let named := if opts.promote_3d = true then (source, target) else promoted_by_name (α := α) source target
    match dated_side "source" named.1 opts.source_epoch err with
    | .error (e, err) => (exit_code (α := α) e.code, out, report (α := α) prog e.code e.message none err, input)
    | .ok ((source, source_epoch), err) => match dated_side "target" named.2 opts.target_epoch err with
      | .error (e, err) => (exit_code (α := α) e.code, out, report (α := α) prog e.code e.message none err, input)
      | .ok ((target, target_epoch), err) => u1_start prog opts area src dst source target source_epoch target_epoch out err input

/-- The program. No argument, `-h` or `--help` anywhere: the usage on the error output, and 0. Then the options are read: a refusal is written alone or reported, and its code is the exit code. `-l` writes one line and gives 0. `--bbox` with `--area` gives 1. An area that names no extent, or several, gives its own code. The rest is `u1_sides`. -/
def u1_program (argv : Array String) (out err : Gen.outside.Sink) (input : Gen.outside.File) : U1Left :=
  let prog := program_name (α := α) argv
  let args := Rs.slice argv 1 (Int.ofNat argv.size)
  let err := (proj_debug_level (α := α) err).2
  if args.isEmpty = true then (0, out, err.print (α := α) (usage (α := α) prog ++ "\n"), input)
  else if args.any (fun arg => decide (arg = "-h") || decide (arg = "--help")) = true then (0, out, err.print (α := α) (usage (α := α) prog ++ "\n"), input)
  else match parse (α := α) prog args err with
    | .error (e, err) => (exit_code (α := α) e.code, out, if e.plain = true then err.print (α := α) (e.message ++ "\n") else report (α := α) prog e.code e.message none err, input)
    | .ok (opts, err) =>
      let opts := { opts with only_best := opts.only_best.or (default_only_best (α := α)) }
      if opts.list = true then (0, out, err.print (α := α) "cs2cs: listing is not built in proj-rs\n", input)
      else if opts.bbox.isSome = true ∧ opts.area_name.isSome = true then (1, out, err.print (α := α) "ERROR: --bbox and --area are exclusive\n", input)
      else match opts.area_name with
        | none => u1_sides prog opts opts.bbox out err input
        | some name => match (Catalog.open' (α := α)).area_bbox name with
          | .ok area => u1_sides prog opts (some area) out err input
          | .error e => (exit_code (α := α) e.code, out, err.print (α := α) (e.message ++ "\n"), input)

/-- The head of both sides of an equation, computed without opening a definition. -/
local elab "u1_head" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | throwError "no equation"
  replaceMainGoal [← g.replaceTargetDefEq (← mkEq (← withReducible (whnfCore l)) (← withReducible (whnfCore r)))]

theorem u1_ok {A B E : Type} (a : A) (b : B) : Except.map (fun x : A × B => x.1) (Except.mapError (fun e : E × B => e.1) (.ok (a, b))) = .ok a := rfl

theorem u1_error {A B E : Type} (e : E) (b : B) : Except.map (fun x : A × B => x.1) (Except.mapError (fun e : E × B => e.1) (.error (e, b))) = .error e := rfl

/-- One turn of the loop on the files. -/
def u1_turn (prog : String) (job : Job α) (file : String) (s : Option U1Left × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File × Bool) :
    ForInStep (Option U1Left × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File × Bool) :=
  if file = "-" then
    match read_buf s.2.2.2.1 job s.2.2.2.2 s.2.1 s.2.2.1 with
    | (code, input, used, out, err) => if code ≠ 0 then .done (some (code, out, err, input), out, err, input, used) else .yield (none, out, err, input, used)
  else match Gen.outside.File.open' (α := α) file with
    | .ok handle => (match read_buf handle job s.2.2.2.2 s.2.1 s.2.2.1 with
      | (code, _, used, out, err) => if code ≠ 0 then .done (some (code, out, err, s.2.2.2.1), out, err, s.2.2.2.1, used) else .yield (none, out, err, s.2.2.2.1, used))
    | .error error => .yield (none, s.2.1, report (α := α) prog (-2) ("input file: " ++ file) (some error) s.2.2.1, s.2.2.2.1, s.2.2.2.2)

theorem u1_files_loop (prog : String) (job : Job α) (F : String → (Option U1Left × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File × Bool) → Id (ForInStep (Option U1Left × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File × Bool)))
    (hF : ∀ file s, F file s = u1_turn prog job file s) (files : List String) : ∀ (used : Bool) (out err : Gen.outside.Sink) (input : Gen.outside.File),
    (match (Id.run (forIn files (none, out, err, input, used) F)).1 with
    | some r => r
    | none => (0, (Id.run (forIn files (none, out, err, input, used) F)).2.1, (Id.run (forIn files (none, out, err, input, used) F)).2.2.1, (Id.run (forIn files (none, out, err, input, used) F)).2.2.2.1)) =
      u1_files prog job files used out err input := by
  induction files with
  | nil => intro used out err input; rfl
  | cons file files ih =>
    intro used out err input
    rw [List.forIn_cons, hF]
    unfold u1_turn u1_files
    by_cases h : file = "-"
    · rw [ite_eq_left h, ite_eq_left h]
      dsimp only
      generalize read_buf input job used out err = r
      obtain ⟨code, input, used, out, err⟩ := r
      dsimp only
      by_cases c : code ≠ 0
      · rw [ite_eq_left c, ite_eq_left c]; rfl
      · rw [ite_eq_right c, ite_eq_right c]; exact ih _ _ _ _
    · rw [ite_eq_right h, ite_eq_right h]
      dsimp only
      cases Gen.outside.File.open' (α := α) file with
      | error e => exact ih _ _ _ _
      | ok handle =>
        dsimp only
        generalize read_buf handle job used out err = r
        obtain ⟨code, h, used, out, err⟩ := r
        dsimp only
        by_cases c : code ≠ 0
        · rw [ite_eq_left c, ite_eq_left c]; rfl
        · rw [ite_eq_right c, ite_eq_right c]; exact ih _ _ _ _

theorem u1_files_done (prog : String) (job : Job α) (F : String → (Option U1Left × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File × Bool) → Id (ForInStep (Option U1Left × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File × Bool)))
    (hF : ∀ file s, F file s = u1_turn prog job file s) (files : List String) (used : Bool) (out err : Gen.outside.Sink) (input : Gen.outside.File)
    (r : Option U1Left × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File × Bool) (h : forIn (m := Id) files (none, out, err, input, used) F = r) :
    (match r.1 with
    | some r => r
    | none => (0, r.2.1, r.2.2.1, r.2.2.2.1)) = u1_files prog job files used out err input := by
  subst h
  exact u1_files_loop prog job F hF files used out err input

theorem u1_open (b : Array Int) (text : Array Int) : Gen.outside.Sink.write_all (α := α) ⟨b, true⟩ text = .ok ⟨b ++ text, true⟩ := rfl

theorem u1_closed (b : Array Int) (text : Array Int) : Gen.outside.Sink.write_all (α := α) ⟨b, false⟩ text = .error (Gen.outside.IoError.new (α := α) .PermissionDenied "Permission denied (os error 13)") := rfl

local macro "u1_leaf" a:term:max o:term:max : tactic => `(tactic| (
  unfold u1_read
  by_cases f : Array.isEmpty (Options.files $o) = true
  · rw [ite_eq_left f, ite_eq_left f]
    dsimp only
    rfl
  · rw [ite_eq_right f, ite_eq_right f, ← Array.forIn_toList]
    dsimp only
    generalize hr : forIn (m := Id) (Array.toList (Options.files $o)) _ _ = r
    refine Eq.trans ?_ (u1_files_done _ _ _ ?_ _ _ _ _ _ r hr)
    case refine_1 =>
      clear hr
      obtain ⟨x, _, _, _, _⟩ := r
      cases x <;> rfl
    case refine_2 =>
      intro file s
      unfold u1_turn
      dsimp only
      by_cases h : file = "-"
      · rw [ite_eq_left h, ite_eq_left h]
        rfl
      · rw [ite_eq_right h, ite_eq_right h]
        cases Gen.outside.File.open' (α := $a) file <;> rfl))

local macro "u1_tail" a:term:max o:term:max han:ident out:ident : tactic => `(tactic| (
  generalize resolve_pair (α := $a) _ _ _ = r
  rcases r with ⟨e, e3⟩ | ⟨⟨source, target, src, dst⟩, e3⟩
  · u1_head
    rw [u1_error]
    rfl
  u1_head
  rw [u1_ok]
  u1_head
  generalize (if Options.promote_3d $o = true then (source, target) else promoted_by_name (α := $a) source target) = named
  obtain ⟨bs, bt⟩ := named
  u1_head
  generalize dated_side (α := $a) "source" _ _ _ = r
  rcases r with ⟨e, e4⟩ | ⟨⟨s, se⟩, e4⟩
  · u1_head
    rw [u1_error]
    rfl
  u1_head
  rw [u1_ok]
  u1_head
  generalize dated_side (α := $a) "target" _ _ _ = r
  rcases r with ⟨e, e5⟩ | ⟨⟨t, te⟩, e5⟩
  · u1_head
    rw [u1_error]
    rfl
  u1_head
  rw [u1_ok]
  u1_head
  unfold u1_start u1_pair u1_filter
  rw [$han:ident]
  conv_rhs => dsimp only
  generalize (if Options.promote_3d $o = true then t else geoid_without_height (α := $a) s t) = t'
  generalize HeightAxis.split (α := $a) s = hs
  obtain ⟨sh, s'⟩ := hs
  u1_head
  generalize HeightAxis.split (α := $a) t' = ht
  obtain ⟨th, t''⟩ := ht
  u1_head
  dsimp (config := { zeta := false, zetaHave := false }) only
  generalize build_engine (α := $a) _ _ _ _ _ _ _ = r
  rcases r with ⟨(text | text), e6⟩ | ⟨built, e6⟩
  · u1_head
    rw [u1_error]
    rfl
  · u1_head
    rw [u1_error]
    u1_head
    unfold u1_unserved
    u1_head
    conv_rhs => dsimp only
    by_cases v : (Gen.outside.var (α := $a) "PROJ_DISPLAY_PROGRAM_NAME").toOption = some "NO"
    · rw [ite_eq_left v, ite_eq_left v]; rfl
    · rw [ite_eq_right v, ite_eq_right v]; rfl
  u1_head
  rw [u1_ok]
  u1_head
  unfold u1_banner u1_job
  by_cases m : Options.monitor $o = true
  · rw [ite_eq_left m, ite_eq_left m]
    generalize Gen.bin.cs2cs.Options.sides $o = given
    obtain ⟨given_source, given_target⟩ := given
    obtain ⟨b, open'⟩ := $out
    cases open'
    · conv_rhs => simp only [u1_write, u1_closed]
      u1_head
      rw [u1_closed]; u1_head
      rw [u1_closed]; u1_head
      rw [u1_closed]; u1_head
      rw [u1_closed]; u1_head
      u1_leaf $a $o
    · conv_rhs => simp only [u1_write, u1_open]
      u1_head
      rw [u1_open]; u1_head
      rw [u1_open]; u1_head
      rw [u1_open]; u1_head
      rw [u1_open]; u1_head
      u1_leaf $a $o
  · rw [ite_eq_right m, ite_eq_right m]
    u1_head
    u1_leaf $a $o))

/-- What `command` returns is `u1_program`: the exit code, what is written on the two outputs, and what is left of the standard input. -/
theorem u1_command (argv : Array String) (out err : Gen.outside.Sink) (input : Gen.outside.File) :
    command (α := α) argv out err input = u1_program (α := α) argv out err input := by
  unfold command u1_program
  rw [id_run]
  u1_head
  cases hd : proj_debug_level (α := α) err with
  | mk l e1 =>
  by_cases c1 : (Rs.slice argv 1 (Int.ofNat argv.size)).isEmpty = true
  · rw [ite_eq_left c1, ite_eq_left c1]; rfl
  rw [ite_eq_right c1, ite_eq_right c1]
  by_cases c2 : (Rs.slice argv 1 (Int.ofNat argv.size)).any (fun arg => decide (arg = "-h") || decide (arg = "--help")) = true
  · rw [ite_eq_left c2, ite_eq_left c2]; rfl
  rw [ite_eq_right c2, ite_eq_right c2]
  u1_head
  cases hp : parse (α := α) (program_name (α := α) argv) (Rs.slice argv 1 (Int.ofNat argv.size)) e1 with
  | error p =>
    obtain ⟨⟨code, message, plain⟩, e2⟩ := p
    cases plain <;> rfl
  | ok p =>
    obtain ⟨opts, e2⟩ := p
    u1_head
    rw [u1_ok]
    u1_head
    generalize ho : ({ opts with only_best := opts.only_best.or (default_only_best (α := α)) } : Options α) = o
    clear ho hp opts
    by_cases c3 : o.list = true
    · rw [ite_eq_left c3, ite_eq_left c3]; rfl
    rw [ite_eq_right c3, ite_eq_right c3]
    by_cases c4 : o.bbox.isSome = true ∧ o.area_name.isSome = true
    · rw [ite_eq_left c4, ite_eq_left c4]; rfl
    rw [ite_eq_right c4, ite_eq_right c4]
    generalize program_name (α := α) argv = prog
    unfold u1_sides
    u1_head
    cases han : o.area_name with
    | none =>
      u1_head
      generalize o.bbox = area
      u1_tail α o han out
    | some name =>
      u1_head
      cases (Catalog.open' (α := α)).area_bbox name with
      | error e => rfl
      | ok box =>
        u1_head
        generalize (some box) = area
        u1_tail α o han out

end ProjModel.U1Command

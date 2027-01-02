-- Written by formal/extract from src/bin/gie.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.errno
import ProjModel.Gen.gie
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.gie.ERROR_CODES {α : Type} [Num α] : (Array (String × Int)) :=
  #[("invalid_op", (1024 : Int)), ("invalid_op_wrong_syntax", (1025 : Int)), ("invalid_op_missing_arg", (1026 : Int)), ("invalid_op_illegal_arg_value", (1027 : Int)), ("invalid_op_mutually_exclusive_args", (1028 : Int)), ("invalid_op_file_not_found_or_invalid", (1029 : Int)),
    ("coord_transfm", (2048 : Int)), ("coord_transfm_invalid_coord", (2049 : Int)), ("coord_transfm_outside_projection_domain", (2050 : Int)), ("coord_transfm_no_operation", (2051 : Int)), ("coord_transfm_outside_grid", (2052 : Int)), ("coord_transfm_grid_at_nodata", (2053 : Int)),
    ("coord_transfm_missing_time", (2055 : Int)), ("other", (4096 : Int)), ("api_misuse", (4097 : Int)), ("no_inverse_op", (4098 : Int)), ("network_error", (4099 : Int))]

structure Gen.bin.gie.Options where
  help : Bool
  version : Bool
  list : Bool
  verbose : Int
  quiet : Bool
  output : (Option String)
  files : (Array String)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.bin.gie.RELEASE {α : Type} [Num α] : String :=
  "Rel. 9.9.1, December 15th, 2026"

@[nospecialize] def Gen.bin.gie.delim {α : Type} [Num α] : String :=
  (Rs.repeatS "-" (79 : Int)) ++ "\n"

@[nospecialize] def Gen.bin.gie.parse {α : Type} [Num α] (args : (Array String)) : (Except String Gen.bin.gie.Options) := do
  let mut options : Gen.bin.gie.Options := (default : Gen.bin.gie.Options)
  let mut iter := args
  let mut only_files := false
  for _ in [0:Rs.loopFuel] do
    let t'1 := Rs.getO iter 0
    iter := Rs.slice iter 1 (Int.ofNat iter.size)
    let some arg := t'1
      | break
    if ((only_files = true) ∨ (arg = "-")) ∨ (¬ ((Rs.startsWith arg (Rs.pChar '-')) = true)) then
      options := ({ options with files := options.files.push arg } : Gen.bin.gie.Options)
    else
      if arg = "--" then
        only_files := true
      else
        match Rs.stripPrefix arg (Rs.pStr "--") with
        | some long =>
          let (name, value) := match Rs.splitOnce long (Rs.pChar '=') with | some (name, value) => (name, some value) | none => (long, none)
          match name with
          | "help" =>
            options := ({ options with help := true } : Gen.bin.gie.Options)
          | "list" =>
            options := ({ options with list := true } : Gen.bin.gie.Options)
          | "version" =>
            options := ({ options with version := true } : Gen.bin.gie.Options)
          | "verbose" =>
            options := ({ options with verbose := options.verbose + (1 : Int) } : Gen.bin.gie.Options)
          | "quiet" =>
            options := ({ options with quiet := true } : Gen.bin.gie.Options)
          | "output" =>
            let mut t'8 : String := default
            match value with
            | some value'9 =>
              t'8 := value'9
            | none =>
              let t'12 := Rs.getO iter 0
              iter := Rs.slice iter 1 (Int.ofNat iter.size)
              let t'13 ← Rs.okOr t'12 ("Invalid option \"" ++ name ++ "\"")
              t'8 := t'13
            let value'14 := t'8
            options := ({ options with output := some value'14 } : Gen.bin.gie.Options)
          | _ =>
            throw ("Invalid option \"" ++ name ++ "\"")
        | _ =>
          let mut chars := Rs.chars (Rs.sliceStr arg (1 : Int) (Rs.slen arg))
          for _ in [0:Rs.loopFuel] do
            let t'16 := Rs.getO chars 0
            chars := Rs.slice chars 1 (Int.ofNat chars.size)
            let some flag := t'16
              | break
            match flag with
            | 'h' =>
              options := ({ options with help := true } : Gen.bin.gie.Options)
            | 'l' =>
              options := ({ options with list := true } : Gen.bin.gie.Options)
            | 'v' =>
              options := ({ options with verbose := options.verbose + (1 : Int) } : Gen.bin.gie.Options)
            | 'q' =>
              options := ({ options with quiet := true } : Gen.bin.gie.Options)
            | 'o' =>
              let rest := String.ofList chars.toList
              let mut t'22 : String := default
              if rest.isEmpty = true then
                let t'23 := Rs.getO iter 0
                iter := Rs.slice iter 1 (Int.ofNat iter.size)
                let t'24 ← Rs.okOr t'23 "Invalid option \"o\""
                t'22 := t'24
              else
                t'22 := rest
              let value := t'22
              options := ({ options with output := some value } : Gen.bin.gie.Options)
              break
            | other =>
              throw ("Invalid option \"" ++ (String.singleton other) ++ "\"")
  return options

@[nospecialize] def Gen.bin.gie.usage {α : Type} [Num α] (program : String) : String :=
  (let rule := Rs.repeatS "-" (80 : Int); let lines := #[rule, "Usage: " ++ program ++ " [-options]... infile...", rule, "Options:", rule, "    -h                Help: print this usage information",
    "    -o /path/to/file  Specify output file name", "    -v                Verbose: Provide non-essential informational output.", "                      Repeat -v for more verbosity (e.g. -vv)", "    -q                Quiet: Opposite of verbose. In quiet mode not even errors", "                      are reported. Only interaction is through the return code", "                      (0 on success, non-zero indicates number of FAILED tests)",
    "    -l                List the PROJ internal system error codes", rule, "Long Options:", rule, "    --output          Alias for -o", "    --verbose         Alias for -v",
    "    --help            Alias for -h", "    --list            Alias for -l", "    --version         Print version number", rule, "Examples:", rule,
    "1. Run all tests in file \"corner-cases.gie\", providing much extra information", "       gie -vvvv corner-cases.gie", "2. Run all tests in files \"foo\" and \"bar\", providing info on failures only", "       gie foo bar", rule]; Rs.join (lines.map (fun (line : String) => line ++ "\n")) "")

@[nospecialize] def Gen.bin.gie.run_with {α : Type} [Num α] (args : (Array String)) (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) : (Int × Gen.outside.Sink × Gen.outside.Sink) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let program := (Option.map (fun (name : String) => name) ((Rs.getO args 0).bind (fun (argv0 : String) => Rs.fileName argv0))).getD ((fun (_ : Unit) => "gie") ())
  if (Int.ofNat args.size) = (1 : Int) then
    let t'2 := Gen.outside.Sink.print (α := α) out_stream ((Gen.bin.gie.usage (α := α)) program)
    out_stream := t'2
    return ((0 : Int), out_stream, err_stream)
  let mut t'3 : Gen.bin.gie.Options := default
  match (Gen.bin.gie.parse (α := α)) (Rs.slice args (1 : Int) (Int.ofNat args.size)) with
  | .ok options =>
    t'3 := options
  | .error message =>
    let t'5 := Gen.outside.Sink.print (α := α) err_stream (message ++ "\n")
    err_stream := t'5
    return ((1 : Int), out_stream, err_stream)
  let options := t'3
  if options.help = true then
    let t'7 := Gen.outside.Sink.print (α := α) out_stream ((Gen.bin.gie.usage (α := α)) program)
    out_stream := t'7
    return ((0 : Int), out_stream, err_stream)
  if options.version = true then
    let t'9 := Gen.outside.Sink.print (α := α) out_stream (program ++ ": " ++ (Gen.bin.gie.RELEASE (α := α) : String) ++ "\n")
    out_stream := t'9
    return ((0 : Int), out_stream, err_stream)
  let verbosity := if options.quiet = true then (-1 : Int) else (Rs.imax (-(2 ^ 63)) (Rs.imin (2 ^ 63 - 1) (((if (-(2 ^ 63)) ≤ options.verbose ∧ options.verbose ≤ (2 ^ 63 - 1) then Except.ok options.verbose else Except.error ()).toOption.getD ((2 ^ 63 - 1) : Int)) + (1 : Int))))
  let mut t'10 : Gen.outside.Sink := default
  match options.output with
  | some path =>
    match (Gen.outside.File.create (α := α)) path with
    | .ok file =>
      t'10 := file
    | .error _ =>
      let t'13 := Gen.outside.Sink.print (α := α) err_stream (program ++ ": Cannot open '" ++ path ++ "' for output\n")
      err_stream := t'13
      return ((1 : Int), out_stream, err_stream)
  | none =>
    t'10 := out_stream
  let mut out := t'10
  if options.list = true then
    for (name, code) in (Gen.bin.gie.ERROR_CODES (α := α) : (Array (String × Int))) do
      let message : String := ((Gen.errno.error_string (α := α)) code).getD default
      let t'17 := Gen.outside.Sink.write_all (α := α) out (Rs.bytes ((Rs.padLeft 25 ' ' name) ++ "  (" ++ (Rs.padLeft 2 ' ' (toString code)) ++ "):  " ++ message ++ "\n"))
      match t'17 with
      | .ok t'16 =>
        out := t'16
      | .error _ => pure ()
    return ((0 : Int), out_stream, err_stream)
  if options.files.isEmpty = true then
    if verbosity = (-1 : Int) then
      return ((255 : Int), out_stream, err_stream)
    let t'20 := Gen.outside.Sink.write_all (α := α) out (Rs.bytes "Nothing to do\n")
    match t'20 with
    | .ok t'19 =>
      out := t'19
    | .error _ => pure ()
    return ((0 : Int), out_stream, err_stream)
  for file in options.files do
    if ((Gen.outside.File.open' (α := α)) file).toOption.isNone = true then
      let t'22 := Gen.outside.Sink.print (α := α) err_stream ((Rs.trimEnd (Gen.bin.gie.delim (α := α))) ++ "\nCannot open specified input file '" ++ file ++ "' - bye!\n")
      err_stream := t'22
      return ((1 : Int), out_stream, err_stream)
  let config := Gen.gie.config_from_env (α := α)
  let mut grand : Gen.gie.Counts := (default : Gen.gie.Counts)
  for file in options.files do
    let mut t'23 : String := default
    match (Gen.outside.read_to_string (α := α)) file with
    | .ok text =>
      t'23 := text
    | .error _ =>
      let t'25 := Gen.outside.Sink.print (α := α) err_stream ((Rs.trimEnd (Gen.bin.gie.delim (α := α))) ++ "\nCannot open specified input file '" ++ file ++ "' - bye!\n")
      err_stream := t'25
      return ((1 : Int), out_stream, err_stream)
    let text := t'23
    let report := (Gen.gie.run_text (α := α)) text config
    if verbosity > (0 : Int) then
      let t'28 := Gen.outside.Sink.write_all (α := α) out (Rs.bytes ((Gen.bin.gie.delim (α := α)) ++ "Reading file '" ++ file ++ "'\n"))
      match t'28 with
      | .ok t'27 =>
        out := t'27
      | .error _ => pure ()
    if verbosity ≥ (0 : Int) then
      for note in report.notes do
        let t'31 := Gen.outside.Sink.write_all (α := α) out (Rs.bytes (note ++ "\n"))
        match t'31 with
        | .ok t'30 =>
          out := t'30
        | .error _ => pure ()
    let counts := report.counts
    grand := ({ grand with passed := grand.passed + counts.passed } : Gen.gie.Counts)
    grand := ({ grand with failed := grand.failed + counts.failed } : Gen.gie.Counts)
    grand := ({ grand with skipped := grand.skipped + counts.skipped } : Gen.gie.Counts)
    if verbosity > (0 : Int) then
      let t'34 := Gen.outside.Sink.write_all (α := α) out (Rs.bytes ((Gen.bin.gie.delim (α := α)) ++ "total: " ++ (Rs.padLeft 2 ' ' (toString counts.passed)) ++ " tests succeeded, " ++ (Rs.padLeft 2 ' ' (toString counts.skipped)) ++ " tests skipped, " ++ (Rs.padLeft 2 ' ' (toString counts.failed)) ++ " tests " ++ (if counts.failed > (0 : Int) then "FAILED!" else "failed.") ++ "\n"))
      match t'34 with
      | .ok t'33 =>
        out := t'33
      | .error _ => pure ()
  if verbosity > (0 : Int) then
    if (Int.ofNat options.files.size) > (1 : Int) then
      let t'37 := Gen.outside.Sink.write_all (α := α) out (Rs.bytes ((Gen.bin.gie.delim (α := α)) ++ "Grand total: " ++ (toString ((grand.passed + grand.failed) + grand.skipped)) ++ ". Success: " ++ (toString grand.passed) ++ ", Skipped: " ++ (toString grand.skipped) ++ ", Failure: " ++ (toString grand.failed) ++ "\n"))
      match t'37 with
      | .ok t'36 =>
        out := t'36
      | .error _ => pure ()
    let t'40 := Gen.outside.Sink.write_all (α := α) out (Rs.bytes ((Rs.trimEnd (Gen.bin.gie.delim (α := α))) ++ "\n"))
    match t'40 with
    | .ok t'39 =>
      out := t'39
    | .error _ => pure ()
  else
    if (grand.failed > (0 : Int)) ∧ (verbosity ≥ (0 : Int)) then
      let t'43 := Gen.outside.Sink.write_all (α := α) out (Rs.bytes ("Failures: " ++ (toString grand.failed)))
      match t'43 with
      | .ok t'42 =>
        out := t'42
      | .error _ => pure ()
  let t'46 := Gen.outside.Sink.flush (α := α) out
  match t'46 with
  | .ok t'45 =>
    out := t'45
  | .error _ => pure ()
  return ((if 0 ≤ grand.failed ∧ grand.failed ≤ (2 ^ 8 - 1) then Except.ok grand.failed else Except.error ()).toOption.getD ((2 ^ 8 - 1) : Int), out_stream, err_stream)

@[nospecialize] def Gen.bin.gie.main {α : Type} [Num α] (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) : (Int × Gen.outside.Sink × Gen.outside.Sink) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let (t'1, t'2, t'3) := Gen.bin.gie.run_with (α := α) (Gen.outside.arguments (α := α)) out_stream err_stream
  out_stream := t'2
  err_stream := t'3
  return (t'1, out_stream, err_stream)

end ProjModel

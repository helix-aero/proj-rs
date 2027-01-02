-- Written by formal/extract from src/bin/cct.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.api.error
import ProjModel.Gen.crs.s15
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.errno
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.json.s03
import ProjModel.Gen.iso19111.json.s16
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.bin.cct.Options (α : Type) where
  help : Bool
  version : Bool
  inverse : Bool
  decimals : (Option Int)
  z : (Option α)
  t : (Option α)
  columns : (Array Int)
  comment : Int
  skip_lines : Int
  output : (Option String)
  definition : String
  files : (Array String)
deriving Inhabited

@[nospecialize] def Gen.bin.cct.MAX_DECIMALS {α : Type} [Num α] : Int :=
  (60000 : Int)

@[nospecialize] def Gen.bin.cct.leading_number {α : Type} [Num α] (text : String) : (Option α) := Id.run do
  let text'1 := Rs.trimStart text
  if ((Option.map (fun (word : String) => Rs.eqIgnoreCase word "nan") (Rs.getStr text'1 0 (3 : Int))).getD false) = true then
    return some (Num.nan : α)
  let mut number : String := ""
  let mut end' := (0 : Int)
  let mut digits := false
  let mut point := false
  let mut exponent := false
  for letter in Rs.chars text'1 do
    let t'2 := letter
    let part__3 := t'2
    if ('0' ≤ part__3 ∧ part__3 ≤ '9') then
      digits := true
    else
      match t'2 with
      | '+' | '-' =>
        if ((number.isEmpty = true) ∨ ((Rs.endsWith number (Rs.pAny #['e', 'E'])) = true)) then
          pure ()
        else
          match t'2 with
          | '.' =>
            if ((¬ (point = true)) ∧ (¬ (exponent = true))) then
              point := true
            else
              match t'2 with
              | 'e' | 'E' =>
                if ((digits = true) ∧ (¬ (exponent = true))) then
                  exponent := true
                else
                  match t'2 with
                  | '_' =>
                    if (digits = true) then
                      continue
                    else
                      match t'2 with
                      | _ =>
                        break
                  | _ =>
                    match t'2 with
                    | _ =>
                      break
              | _ =>
                match t'2 with
                | '_' =>
                  if (digits = true) then
                    continue
                  else
                    match t'2 with
                    | _ =>
                      break
                | _ =>
                  match t'2 with
                  | _ =>
                    break
          | _ =>
            match t'2 with
            | 'e' | 'E' =>
              if ((digits = true) ∧ (¬ (exponent = true))) then
                exponent := true
              else
                match t'2 with
                | '_' =>
                  if (digits = true) then
                    continue
                  else
                    match t'2 with
                    | _ =>
                      break
                | _ =>
                  match t'2 with
                  | _ =>
                    break
            | _ =>
              match t'2 with
              | '_' =>
                if (digits = true) then
                  continue
                else
                  match t'2 with
                  | _ =>
                    break
              | _ =>
                match t'2 with
                | _ =>
                  break
      | _ =>
        match t'2 with
        | '.' =>
          if ((¬ (point = true)) ∧ (¬ (exponent = true))) then
            point := true
          else
            match t'2 with
            | 'e' | 'E' =>
              if ((digits = true) ∧ (¬ (exponent = true))) then
                exponent := true
              else
                match t'2 with
                | '_' =>
                  if (digits = true) then
                    continue
                  else
                    match t'2 with
                    | _ =>
                      break
                | _ =>
                  match t'2 with
                  | _ =>
                    break
            | _ =>
              match t'2 with
              | '_' =>
                if (digits = true) then
                  continue
                else
                  match t'2 with
                  | _ =>
                    break
              | _ =>
                match t'2 with
                | _ =>
                  break
        | _ =>
          match t'2 with
          | 'e' | 'E' =>
            if ((digits = true) ∧ (¬ (exponent = true))) then
              exponent := true
            else
              match t'2 with
              | '_' =>
                if (digits = true) then
                  continue
                else
                  match t'2 with
                  | _ =>
                    break
              | _ =>
                match t'2 with
                | _ =>
                  break
          | _ =>
            match t'2 with
            | '_' =>
              if (digits = true) then
                continue
              else
                match t'2 with
                | _ =>
                  break
            | _ =>
              match t'2 with
              | _ =>
                break
    number := number.push letter
    if ((Rs.isDigit (Rs.cp letter)) = true) ∨ ((letter = '.') ∧ (digits = true)) then
      end' := Rs.slen number
  number := if end' < Rs.slen number then Rs.sliceStr number 0 end' else number
  return (Rs.parseF number : Except Unit α).toOption

@[nospecialize] def Gen.bin.cct.number_option {α : Type} [Num α] (key : Char) (text : String) : (Except String α) :=
  Rs.okOr ((Gen.bin.cct.leading_number (α := α)) text) ("-" ++ (String.singleton key) ++ " " ++ text ++ " is not a number")

@[nospecialize] def Gen.bin.cct.option_of {α : Type} [Num α] (arg : String) : (Except String (Option (Char × (Option String)))) := do
  let unknown := fun (_ : Unit) => .error ("unknown option " ++ arg)
  match Rs.stripPrefix arg (Rs.pStr "--") with
  | some long =>
    let (name, value) := match Rs.splitOnce long (Rs.pChar '=') with | some (name, value) => (name, some value) | none => (long, none)
    let mut t'1 : Char := default
    match name with
    | "output" =>
      t'1 := 'o'
    | "columns" =>
      t'1 := 'c'
    | "decimals" =>
      t'1 := 'd'
    | "height" =>
      t'1 := 'z'
    | "time" =>
      t'1 := 't'
    | "skip-lines" =>
      t'1 := 's'
    | "verbose" =>
      t'1 := 'v'
    | "inverse" =>
      t'1 := 'I'
    | "help" =>
      t'1 := 'h'
    | "version" =>
      t'1 := 'V'
    | _ =>
      return (← unknown ())
    let key := t'1
    return some (key, value)
  | _ =>
    pure ()
  let some short := (Rs.stripPrefix arg (Rs.pChar '-')).filter (fun (short : String) => !short.isEmpty)
    | return none
  if ((Rs.chars short).all (fun (flag : Char) => decide ((flag = 'h') ∨ (flag = 'v') ∨ (flag = 'I')))) = true then
    return some ('f', none)
  let key := (Rs.getO (Rs.chars short) 0).getD '-'
  if ¬ ((decide ((key = 'c') ∨ (key = 'd') ∨ (key = 'o') ∨ (key = 'z') ∨ (key = 't') ∨ (key = 's'))) = true) then
    return (← unknown ())
  let value := Rs.sliceStr short (1 : Int) (Rs.slen short)
  return some (key, if (!value.isEmpty) then some value else none)

@[nospecialize] def Gen.bin.cct.option_value {α : Type} [Num α] (args : (Array String)) (index : Int) (key : Char) (attached : (Option String)) : (Except (String × Int) (String × Int)) := do
  let mut index := index
  match attached with
  | some text =>
    return (text, index)
  | _ =>
    pure ()
  index := index + (1 : Int)
  match Rs.getO args index with
  | some text =>
    return (text, index)
  | none =>
    throw ("missing -" ++ (String.singleton key) ++ " value", index)

@[nospecialize] def Gen.bin.cct.Options.parse {α : Type} [Num α] (args : (Array String)) : (Except String (Gen.bin.cct.Options α)) := do
  let mut help := false
  let mut version := false
  let mut inverse := false
  let mut decimals : (Option Int) := none
  let mut z : (Option α) := none
  let mut t : (Option α) := none
  let mut columns : (Option String) := none
  let mut skip_lines := (0 : Int)
  let mut output : (Option String) := none
  let mut parts : (Array String) := #[]
  let mut files : (Array String) := #[]
  let mut index := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (index < (Int.ofNat args.size)) then break
    let arg := Rs.idx args index
    let t'1 ← (Gen.bin.cct.option_of (α := α)) arg
    match t'1 with
    | some (key, attached) =>
      match key with
      | 'd' =>
        let (t'3, t'4) ← Except.mapError (fun (e, t'4) => e) (Gen.bin.cct.option_value (α := α) args index key attached)
        index := t'4
        let text := t'3
        let t'5 ← Rs.okOr ((Rs.parseInt 0 (2 ^ 64 - 1) text).toOption.filter (fun (count : Int) => decide (count ≤ (Gen.bin.cct.MAX_DECIMALS (α := α) : Int)))) ("-d " ++ text ++ " is not a decimal count")
        decimals := some t'5
      | 'z' =>
        let (t'7, t'8) ← Except.mapError (fun (e, t'8) => e) (Gen.bin.cct.option_value (α := α) args index key attached)
        index := t'8
        let t'9 ← (Gen.bin.cct.number_option (α := α)) 'z' t'7
        z := some t'9
      | 't' =>
        let (t'11, t'12) ← Except.mapError (fun (e, t'12) => e) (Gen.bin.cct.option_value (α := α) args index key attached)
        index := t'12
        let t'13 ← (Gen.bin.cct.number_option (α := α)) 't' t'11
        t := some t'13
      | 'c' =>
        let (t'15, t'16) ← Except.mapError (fun (e, t'16) => e) (Gen.bin.cct.option_value (α := α) args index key attached)
        index := t'16
        columns := some t'15
      | 's' =>
        let (t'18, t'19) ← Except.mapError (fun (e, t'19) => e) (Gen.bin.cct.option_value (α := α) args index key attached)
        index := t'19
        let text := t'18
        let t'20 ← Except.mapError (fun (_ : Unit) => "-s " ++ text ++ " is not a line count") (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) text)
        skip_lines := t'20
      | 'o' =>
        let (t'22, t'23) ← Except.mapError (fun (e, t'23) => e) (Gen.bin.cct.option_value (α := α) args index key attached)
        index := t'23
        output := some t'22
      | _ =>
        for flag in Rs.chars (Rs.trimStartMatches arg (Rs.pChar '-')) do
          match (key, flag) with
          | ('V', _) =>
            version := true
          | ('h', _) | ('f', 'h') =>
            help := true
          | ('I', _) | ('f', 'I') =>
            inverse := true
          | _ =>
            pure ()
      index := index + (1 : Int)
      continue
    | _ =>
      pure ()
    let t'25 := arg
    let other := t'25
    if ((parts.isEmpty = true) ∨ ((Rs.startsWith other (Rs.pChar '+')) = true)) then
      parts := parts.push other
    else
      match t'25 with
      | other =>
        files := files.push other
    index := index + (1 : Int)
  if ((¬ (help = true)) ∧ (¬ (version = true))) ∧ (parts.isEmpty = true) then
    throw "missing +proj definition"
  let wanted := ((4 : Int) - (if z.isSome then (1 : Int) else 0)) - (if t.isSome then (1 : Int) else 0)
  let mut t'27 : ((Array Int) × Int) := default
  match columns with
  | none =>
    t'27 := (#[(1 : Int), (2 : Int), (3 : Int), (4 : Int)], wanted + (1 : Int))
  | some text =>
    let parsed := (Rs.split text (Rs.pChar ',')).map (fun (column : String) => (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim column)).toOption)
    let given' := (Rs.takeWhileA (fun (column : (Option Int)) => column.isSome) parsed).filterMap (fun (column : (Option Int)) => column)
    if (Int.ofNat given'.size) ≠ wanted then
      throw ("Too few input columns given: '" ++ text ++ "'")
    let mut columns'30 := Array.replicate (Int.toNat (4 : Int)) (0 : Int)
    for t'32 in Rs.rangeI 0 (Rs.imin (Int.ofNat columns'30.size) (Int.ofNat given'.size)) do
      let t'35 := t'32
      let column := Rs.idx given' t'32
      columns'30 := Rs.setIdx columns'30 t'35 column
    t'27 := (columns'30, (Option.map (fun (last : Int) => Rs.imax (-(2 ^ 31)) (Rs.imin (2 ^ 31 - 1) (last + (1 : Int)))) (Rs.maxBy Rs.cmpI columns'30)).getD (1 : Int))
  let (columns'36, comment) := t'27
  return ({ help := help, version := version, inverse := inverse, decimals := decimals, z := z, t := t, columns := columns'36, comment := comment, skip_lines := skip_lines, output := output, definition := Rs.join parts " ", files := files } : (Gen.bin.cct.Options α))

structure Gen.bin.cct.Progress where
  skip_lines : Int
  file : String
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.bin.cct.RELEASE {α : Type} [Num α] : String :=
  "Rel. 9.9.1, December 15th, 2026"

inductive Gen.bin.cct.Columns where
  | Angle
  | Distance
deriving Inhabited, Repr, DecidableEq
def Gen.bin.cct.Columns.toIdx : Gen.bin.cct.Columns → Int
  | .Angle => 0
  | .Distance => 1

@[nospecialize] def Gen.bin.cct.DEFAULT_ANGLE_DECIMALS {α : Type} [Num α] : Int :=
  (10 : Int)

@[nospecialize] def Gen.bin.cct.DEFAULT_DISTANCE_DECIMALS {α : Type} [Num α] : Int :=
  (4 : Int)

@[nospecialize] def Gen.bin.cct.column {α : Type} [Num α] (line : String) (number : Int) : String := Id.run do
  let mut rest := line
  for passed in Rs.rangeI (0 : Int) number do
    if rest.isEmpty = true then
      break
    rest := Rs.trimStart rest
    if (passed + (1 : Int)) < number then
      rest := Rs.trimStartMatches rest (Rs.pFn (fun (letter : Char) => !(Rs.isWs letter)))
  return rest

@[nospecialize] def Gen.bin.cct.emit {α : Type} [Num α] (output : Gen.outside.Sink) (line : String) (err_stream : Gen.outside.Sink) : (Except (Gen.outside.IoError × Gen.outside.Sink × Gen.outside.Sink) (Gen.outside.Sink × Gen.outside.Sink)) := do
  let mut output := output
  let mut err_stream := err_stream
  let t'3 := Gen.outside.Sink.write_all (α := α) output (Rs.bytes (line ++ "\n"))
  match t'3 with
  | .ok t'2 =>
    output := t'2
  | .error _ => pure ()
  let written := Except.map (fun _ => ()) t'3
  if written.toOption.isNone = true then
    let t'5 := Gen.outside.Sink.print (α := α) err_stream "cct: write error\n"
    err_stream := t'5
  Except.mapError (fun e => (e, output, err_stream)) written
  return (output, err_stream)

@[nospecialize] def Gen.bin.cct.format_point {α : Type} [Num α] (point : (Gen.engine.Coord α)) (columns : Gen.bin.cct.Columns) (decimals_angles : Int) (decimals_distances : Int) : String :=
  (let (xy_width, xy_prec) := match columns with | Gen.bin.cct.Columns.Angle => ((14 : Int), decimals_angles) | Gen.bin.cct.Columns.Distance => ((13 : Int), decimals_distances); let z_prec := decimals_distances; let z_width := (12 : Int); let t_width := (12 : Int); let t_prec := (4 : Int); let { x := x, y := y, z := z, t := t } := point; Rs.replace ((Rs.padLeft (Int.toNat xy_width) ' ' (Num.fixed (Int.toNat xy_prec) x)) ++ "  " ++ (Rs.padLeft (Int.toNat xy_width) ' ' (Num.fixed (Int.toNat xy_prec) y)) ++ "  " ++ (Rs.padLeft (Int.toNat z_width) ' ' (Num.fixed (Int.toNat z_prec) z)) ++ "  " ++ (Rs.padLeft (Int.toNat t_width) ' ' (Num.fixed (Int.toNat t_prec) t))) (Rs.pStr "NaN") "nan")

@[nospecialize] def Gen.bin.cct.parse_coord {α : Type} [Num α] (line : String) (options : (Gen.bin.cct.Options α)) : (Option (Gen.engine.Coord α)) := do
  let read : (Int → (Option α)) := fun (index : Int) => (let t'1 := (Gen.bin.cct.leading_number (α := α)) ((Gen.bin.cct.column (α := α)) line (Rs.idx options.columns index)); match t'1 with | some value => (if ((Num.isInfinite value) = true) then none else (match t'1 with | some value => some value | none => some (Num.infinity : α) | _ => default)) | _ => (match t'1 with | some value => some value | none => some (Num.infinity : α) | _ => default))
  let t'2 ← read (0 : Int)
  let t'3 ← read (1 : Int)
  let t'4 ← (Option.map some options.z).getD ((fun (_ : Unit) => read (2 : Int)) ())
  let t'5 ← (Option.map some options.t).getD ((fun (_ : Unit) => read (3 : Int)) ())
  let coord := ({ x := t'2, y := t'3, z := t'4, t := t'5 } : (Gen.engine.Coord α))
  if (decide (¬ Num.eq coord.x (Num.infinity : α))) then some coord else none

@[nospecialize] def Gen.bin.cct.transcribe {α : Type} [Num α] (options : (Gen.bin.cct.Options α)) (operation : (Gen.engine.Operation α)) (progress : Gen.bin.cct.Progress) (input : Gen.outside.File) (output : Gen.outside.Sink) (err_stream : Gen.outside.Sink) : (Int × Gen.bin.cct.Progress × Gen.outside.File × Gen.outside.Sink × Gen.outside.Sink) := Id.run do
  let mut progress := progress
  let mut input := input
  let mut output := output
  let mut err_stream := err_stream
  let decimals_angles := options.decimals.getD (Gen.bin.cct.DEFAULT_ANGLE_DECIMALS (α := α) : Int)
  let decimals_distances := options.decimals.getD (Gen.bin.cct.DEFAULT_DISTANCE_DECIMALS (α := α) : Int)
  let columns := if ((Gen.engine.Operation.angular_output (α := α) operation options.inverse) = true) ∨ ((Gen.engine.Operation.degree_output (α := α) operation options.inverse) = true) then Gen.bin.cct.Columns.Angle else Gen.bin.cct.Columns.Distance
  let mut buffer := #[]
  let mut record := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    buffer := #[]
    let t'4 := Gen.outside.File.read_until (α := α) input (10 : Int) buffer
    match t'4 with
    | .ok (t'1, t'2, t'3) =>
      input := t'2
      buffer := t'3
    | .error _ => pure ()
    match Except.map (fun x => x.1) t'4 with
    | .ok read =>
      if read = (0 : Int) then
        break
    | .error _ =>
      let t'6 := Gen.outside.Sink.print (α := α) err_stream "cct: could not read input\n"
      err_stream := t'6
      return ((1 : Int), progress, input, output, err_stream)
    let text := Rs.fromUtf8Lossy buffer
    let line := (let t'7 := Rs.stripPrefix text (Rs.pChar '﻿'); match t'7 with | some rest => (if (record = (0 : Int)) then rest else (match t'7 with | _ => text)) | _ => (match t'7 with | _ => text))
    let index := record
    record := record + (1 : Int)
    if progress.skip_lines > (0 : Int) then
      progress := ({ progress with skip_lines := progress.skip_lines - (1 : Int) } : Gen.bin.cct.Progress)
      continue
    let bare := (Rs.stripSuffix line (Rs.pChar '\n')).getD line
    let first := (Gen.bin.cct.column (α := α)) bare (1 : Int)
    if (first.isEmpty = true) ∨ ((Rs.startsWith first (Rs.pChar '#')) = true) then
      let t'11 := Gen.bin.cct.emit (α := α) output bare err_stream
      match t'11 with
      | .ok (t'9, t'10) =>
        output := t'9
        err_stream := t'10
      | .error (_, t'9, t'10) =>
        output := t'9
        err_stream := t'10
      if (Except.map (fun _ => ()) (Except.mapError (fun e => e.1) t'11)).toOption.isNone = true then
        return ((1 : Int), progress, input, output, err_stream)
      continue
    let some coord := (Gen.bin.cct.parse_coord (α := α)) bare options
      | let t'13 := Gen.outside.Sink.print (α := α) err_stream ("cct: Could not parse file '" ++ progress.file ++ "' line " ++ (toString record) ++ "\n")
        err_stream := t'13
        let text'14 := "# Record " ++ (toString index) ++ " UNREADABLE: " ++ bare ++ "\n"
        let t'18 := Gen.bin.cct.emit (α := α) output text'14 err_stream
        match t'18 with
        | .ok (t'16, t'17) =>
          output := t'16
          err_stream := t'17
        | .error (_, t'16, t'17) =>
          output := t'16
          err_stream := t'17
        if (Except.map (fun _ => ()) (Except.mapError (fun e => e.1) t'18)).toOption.isNone = true then
          return ((1 : Int), progress, input, output, err_stream)
        continue
    let mut coord := coord
    if (Gen.engine.Operation.angular_input (α := α) operation options.inverse) = true then
      coord := ({ coord with x := Rs.toRadians coord.x } : (Gen.engine.Coord α))
      coord := ({ coord with y := Rs.toRadians coord.y } : (Gen.engine.Coord α))
    let transformed := if (#[coord.x, coord.y, coord.z, coord.t].any (fun (value : α) => Num.isNan value)) = true then (.ok ({ x := (Num.nan : α), y := (Num.nan : α), z := (Num.nan : α), t := (Num.nan : α) } : (Gen.engine.Coord α))) else (if options.inverse = true then (Gen.engine.Operation.inverse (α := α) operation coord) else (Gen.engine.Operation.forward (α := α) operation coord))
    let mut t'19 : (Gen.engine.Coord α) := default
    let t'20 := transformed
    match t'20 with
    | .ok got =>
      if (¬ Num.eq got.x (Num.infinity : α)) then
        t'19 := got
      else
        match t'20 with
        | other =>
          let code := (Option.map (fun (error : Gen.engine.TransformError) => Gen.api.error.Error.code (α := α) (Gen.api.error.Error.from_TransformError (α := α) error)) (Rs.errOf other)).getD (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int)
          let why : String := ((Gen.errno.error_string (α := α)) code).getD default
          let text'23 := "# Record " ++ (toString index) ++ " TRANSFORMATION ERROR: " ++ bare ++ "\n (" ++ why ++ ")"
          let t'27 := Gen.bin.cct.emit (α := α) output text'23 err_stream
          match t'27 with
          | .ok (t'25, t'26) =>
            output := t'25
            err_stream := t'26
          | .error (_, t'25, t'26) =>
            output := t'25
            err_stream := t'26
          if (Except.map (fun _ => ()) (Except.mapError (fun e => e.1) t'27)).toOption.isNone = true then
            return ((1 : Int), progress, input, output, err_stream)
          continue
    | _ =>
      match t'20 with
      | other =>
        let code := (Option.map (fun (error : Gen.engine.TransformError) => Gen.api.error.Error.code (α := α) (Gen.api.error.Error.from_TransformError (α := α) error)) (Rs.errOf other)).getD (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α) : Int)
        let why : String := ((Gen.errno.error_string (α := α)) code).getD default
        let text'29 := "# Record " ++ (toString index) ++ " TRANSFORMATION ERROR: " ++ bare ++ "\n (" ++ why ++ ")"
        let t'33 := Gen.bin.cct.emit (α := α) output text'29 err_stream
        match t'33 with
        | .ok (t'31, t'32) =>
          output := t'31
          err_stream := t'32
        | .error (_, t'31, t'32) =>
          output := t'31
          err_stream := t'32
        if (Except.map (fun _ => ()) (Except.mapError (fun e => e.1) t'33)).toOption.isNone = true then
          return ((1 : Int), progress, input, output, err_stream)
        continue
    let mut got := t'19
    if (Gen.engine.Operation.angular_output (α := α) operation options.inverse) = true then
      got := ({ got with x := Rs.toDegrees got.x } : (Gen.engine.Coord α))
      got := ({ got with y := Rs.toDegrees got.y } : (Gen.engine.Coord α))
    let comment := (Gen.bin.cct.column (α := α)) bare options.comment
    let mut text'34 := (Gen.bin.cct.format_point (α := α)) got columns decimals_angles decimals_distances
    if ¬ (comment.isEmpty = true) then
      text'34 := text'34.push ' '
      text'34 := text'34 ++ comment
    let t'38 := Gen.bin.cct.emit (α := α) output text'34 err_stream
    match t'38 with
    | .ok (t'36, t'37) =>
      output := t'36
      err_stream := t'37
    | .error (_, t'36, t'37) =>
      output := t'36
      err_stream := t'37
    if (Except.map (fun _ => ()) (Except.mapError (fun e => e.1) t'38)).toOption.isNone = true then
      return ((1 : Int), progress, input, output, err_stream)
  let t'41 := Gen.outside.Sink.flush (α := α) output
  match t'41 with
  | .ok t'40 =>
    output := t'40
  | .error _ => pure ()
  if (Except.map (fun _ => ()) t'41).toOption.isNone = true then
    let t'43 := Gen.outside.Sink.print (α := α) err_stream "cct: write error\n"
    err_stream := t'43
    return ((1 : Int), progress, input, output, err_stream)
  return ((0 : Int), progress, input, output, err_stream)

@[nospecialize] def Gen.bin.cct.drive {α : Type} [Num α] (options : (Gen.bin.cct.Options α)) (operation : (Gen.engine.Operation α)) (progress : Gen.bin.cct.Progress) (output : Gen.outside.Sink) (err_stream : Gen.outside.Sink) (in_stream : Gen.outside.File) : (Int × Gen.bin.cct.Progress × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File) := Id.run do
  let mut progress := progress
  let mut output := output
  let mut err_stream := err_stream
  let mut in_stream := in_stream
  if options.files.isEmpty = true then
    let (t'1, t'2, t'3, t'4, t'5) := Gen.bin.cct.transcribe (α := α) options operation progress in_stream output err_stream
    progress := t'2
    in_stream := t'3
    output := t'4
    err_stream := t'5
    return (t'1, progress, output, err_stream, in_stream)
  for path in options.files do
    let mut t'6 : Gen.outside.File := default
    match (Gen.outside.File.open' (α := α)) path with
    | .ok file =>
      t'6 := file
    | .error _ =>
      let t'8 := Gen.outside.Sink.print (α := α) err_stream ("Cannot open file " ++ path ++ "\n")
      err_stream := t'8
      return ((1 : Int), progress, output, err_stream, in_stream)
    let mut reader := t'6
    progress := ({ progress with file := path } : Gen.bin.cct.Progress)
    let (t'9, t'10, t'11, t'12, t'13) := Gen.bin.cct.transcribe (α := α) options operation progress reader output err_stream
    progress := t'10
    reader := t'11
    output := t'12
    err_stream := t'13
    let code := t'9
    if code ≠ (0 : Int) then
      return (code, progress, output, err_stream, in_stream)
  return ((0 : Int), progress, output, err_stream, in_stream)

@[nospecialize] def Gen.bin.cct.coordinate_operation_proj {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except String String) :=
  Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (match operation with | Gen.iso19111.model.CoordinateOperation.Conversion conversion => Gen.iso19111.model.Conversion.export_to_proj_string (α := α) conversion | other => Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database (α := α) other db Gen.iso19111.pipeline.ProjLines.Single)

@[nospecialize] def Gen.bin.cct.names_an_init_crs {α : Type} [Num α] (definition : String) : Bool :=
  (Rs.words definition).any (fun (word : String) => (let word'1 := Rs.lower (Rs.trimStartMatches word (Rs.pChar '+')); (Rs.startsWith word'1 (Rs.pStr "init=epsg:")) || (Rs.startsWith word'1 (Rs.pStr "init=ignf:"))))

@[nospecialize] def Gen.bin.cct.resolve_operation {α : Type} [Num α] (definition : String) : (Except String (Gen.engine.Operation α)) := do
  let mut t'1 : String := default
  match Rs.stripPrefix definition (Rs.pChar '@') with
  | some path =>
    let t'2 ← Except.mapError (fun (_ : Gen.outside.IoError) => "cannot open " ++ path) ((Gen.outside.read_to_string (α := α)) path)
    t'1 := t'2
  | _ =>
    t'1 := definition
  let text := t'1
  let trimmed := Rs.trim text
  if ((Gen.bin.cct.names_an_init_crs (α := α)) trimmed) = true then
    throw "init=epsg:/init=IGNF: syntax not supported in non-PROJ4 emulation mode"
  if ((Rs.contains trimmed (Rs.pStr "proj=")) = true) ∨ ((Rs.contains trimmed (Rs.pStr "init=")) = true) then
    return (← Except.mapError (fun (error : Gen.engine.CreateError) => (Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "") ((Gen.engine.Operation.create (α := α)) trimmed))
  let t'3 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Gen.iso19111.factory.DatabaseContext.create (α := α))
  let db := t'3
  let of_code := (Rs.splitOnce trimmed (Rs.pChar ':')).bind (fun ((authority, code) : (String × String)) => (Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority) code Gen.iso19111.factory.AlternativeGridNames.Official).toOption)
  let mut t'4 : (Gen.iso19111.model.CoordinateOperation α) := default
  match of_code with
  | some operation =>
    t'4 := operation
  | none =>
    match (Gen.iso19111.json.create_object_from_user_input (α := α)) trimmed db with
    | .ok (Gen.iso19111.json.UserObject.Operation operation) =>
      t'4 := operation
    | .ok (Gen.iso19111.json.UserObject.Crs _) =>
      throw "Input object is not a coordinate operation, but a CRS."
    | .ok _ =>
      throw "Input object is not a coordinate operation."
    | .error error =>
      throw ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")
  let operation := t'4
  let t'7 ← (Gen.bin.cct.coordinate_operation_proj (α := α)) operation db
  let definition'8 := t'7
  Except.mapError (fun (error : Gen.engine.CreateError) => (Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "") ((Gen.engine.Operation.create (α := α)) definition'8)

@[nospecialize] def Gen.bin.cct.usage {α : Type} [Num α] : String :=
  "Usage: cct [-options]... [+operator_specs]... infile...\nAngular axes are degrees. One x y [z] [t] point per line.\n-o writes the coordinate lines to a file instead of stdout."

@[nospecialize] def Gen.bin.cct.run_with {α : Type} [Num α] (argv : (Array String)) (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) (in_stream : Gen.outside.File) : (Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let mut in_stream := in_stream
  let args := Rs.slice argv (1 : Int) (Int.ofNat argv.size)
  let mut t'1 : (Gen.bin.cct.Options α) := default
  match (Gen.bin.cct.Options.parse (α := α)) args with
  | .ok options =>
    t'1 := options
  | .error message =>
    let t'3 := Gen.outside.Sink.print (α := α) err_stream ("cct: " ++ message ++ "\n")
    err_stream := t'3
    let t'5 := Gen.outside.Sink.print (α := α) err_stream ((Gen.bin.cct.usage (α := α)) ++ "\n")
    err_stream := t'5
    return ((1 : Int), out_stream, err_stream, in_stream)
  let options := t'1
  if options.help = true then
    let t'7 := Gen.outside.Sink.print (α := α) out_stream ((Gen.bin.cct.usage (α := α)) ++ "\n")
    out_stream := t'7
    return ((0 : Int), out_stream, err_stream, in_stream)
  if options.version = true then
    let t'9 := Gen.outside.Sink.print (α := α) out_stream ("cct: " ++ (Gen.bin.cct.RELEASE (α := α) : String) ++ "\n")
    out_stream := t'9
    return ((0 : Int), out_stream, err_stream, in_stream)
  let mut t'10 : (Gen.engine.Operation α) := default
  match (Gen.bin.cct.resolve_operation (α := α)) options.definition with
  | .ok operation =>
    t'10 := operation
  | .error error =>
    let t'12 := Gen.outside.Sink.print (α := α) err_stream ("cct: " ++ error ++ "\n")
    err_stream := t'12
    return ((1 : Int), out_stream, err_stream, in_stream)
  let operation := t'10
  if (options.inverse = true) ∧ (¬ ((Gen.engine.Operation.has_inverse (α := α) operation) = true)) then
    let t'14 := Gen.outside.Sink.print (α := α) err_stream "Inverse operation not available\n"
    err_stream := t'14
    return ((1 : Int), out_stream, err_stream, in_stream)
  let mut progress := ({ skip_lines := options.skip_lines, file := "<stdin>" } : Gen.bin.cct.Progress)
  match options.output with
  | some path =>
    match (Gen.outside.File.create (α := α)) path with
    | .ok file =>
      let mut output := file
      let (t'16, t'17, t'18, t'19, t'20) := Gen.bin.cct.drive (α := α) options operation progress output err_stream in_stream
      progress := t'17
      output := t'18
      err_stream := t'19
      in_stream := t'20
      return (t'16, out_stream, err_stream, in_stream)
    | .error _ =>
      let t'22 := Gen.outside.Sink.print (α := α) err_stream ("cct: Cannot open '" ++ path ++ "' for output\n")
      err_stream := t'22
      return ((1 : Int), out_stream, err_stream, in_stream)
  | none =>
    let (t'24, t'25, t'26, t'27, t'28) := Gen.bin.cct.drive (α := α) options operation progress out_stream err_stream in_stream
    progress := t'25
    out_stream := t'26
    err_stream := t'27
    in_stream := t'28
    return (t'24, out_stream, err_stream, in_stream)

@[nospecialize] def Gen.bin.cct.main {α : Type} [Num α] (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) (in_stream : Gen.outside.File) : (Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let mut in_stream := in_stream
  let (t'1, t'2, t'3, t'4) := Gen.bin.cct.run_with (α := α) (Gen.outside.arguments (α := α)) out_stream err_stream in_stream
  out_stream := t'2
  err_stream := t'3
  in_stream := t'4
  return (t'1, out_stream, err_stream, in_stream)

end ProjModel

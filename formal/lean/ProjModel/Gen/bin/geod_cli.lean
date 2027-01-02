-- Written by formal/extract from src/bin/support/geod_cli.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.dms
import ProjModel.Gen.bin.lists
import ProjModel.Gen.crs.s15
import ProjModel.Gen.dms
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.geod
import ProjModel.Gen.listing
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.bin.geod_cli.Calc (α : Type) where
  geod : (Gen.geod.Geod α)
  phi1 : α
  lam1 : α
  phi2 : α
  lam2 : α
  al12 : α
  al21 : α
  distance : α
  line : (Option (Gen.geod.Line α))
  to_meter : α
  fr_meter : α
deriving Inhabited

inductive Gen.bin.geod_cli.Mode (α : Type) where
  | Arc (steps : Int) (step : α)
  | Line (steps : Int)
deriving Inhabited

structure Gen.bin.geod_cli.Options where
  full : Bool
  inverse : Bool
  tag : (Option Int)
  pos_azi : Bool
  oform : (Option String)
  osform : (Option String)
  dms : Gen.dms.DmsFormat
  list : (Option String)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.bin.geod_cli.fail {α : Type} [Num α] (program : String) (message : String) (err_stream : Gen.outside.Sink) : (Int × Gen.outside.Sink) := Id.run do
  let mut err_stream := err_stream
  let t'3 := Gen.outside.Sink.write_all (α := α) err_stream (Rs.bytes ("<" ++ program ++ ">: " ++ message ++ "\n"))
  match t'3 with
  | .ok t'2 =>
    err_stream := t'2
  | .error _ => pure ()
  let t'6 := Gen.outside.Sink.write_all (α := α) err_stream (Rs.bytes "program abnormally terminated\n")
  match t'6 with
  | .ok t'5 =>
    err_stream := t'5
  | .error _ => pure ()
  return ((1 : Int), err_stream)

@[nospecialize] def Gen.bin.geod_cli.list_out {α : Type} [Num α] (text : String) (out_stream : Gen.outside.Sink) : (Int × Gen.outside.Sink) := Id.run do
  let mut out_stream := out_stream
  let t'3 := Gen.outside.Sink.write_all (α := α) out_stream (Rs.bytes text)
  match t'3 with
  | .ok t'2 =>
    out_stream := t'2
  | .error _ => pure ()
  return ((0 : Int), out_stream)

@[nospecialize] def Gen.bin.geod_cli.MAX_PARGS {α : Type} [Num α] : Int :=
  (50 : Int)

@[nospecialize] def Gen.bin.geod_cli.parse_args {α : Type} [Num α] (args : (Array String)) (options : Gen.bin.geod_cli.Options) (pargs : (Array String)) (files : (Array String)) : (Except (String × Gen.bin.geod_cli.Options × (Array String) × (Array String)) (Gen.bin.geod_cli.Options × (Array String) × (Array String))) := do
  let mut options := options
  let mut pargs := pargs
  let mut files := files
  let mut index := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (index < (Int.ofNat args.size)) then break
    let arg := Rs.bytes (Rs.idx args index)
    if (Rs.getO arg 0) = (some (45 : Int)) then
      if (Int.ofNat arg.size) = (1 : Int) then
        files := files.push "-"
      let mut j := (1 : Int)
      for _ in [0:Rs.loopFuel] do
        if ¬ (j < (Int.ofNat arg.size)) then break
        let t'1 := Rs.idx arg j
        match t'1 with
        | 97 =>
          let t'4 := j
          options := ({ options with full := true } : Gen.bin.geod_cli.Options)
        | 73 =>
          let t'7 := j
          options := ({ options with inverse := true } : Gen.bin.geod_cli.Options)
        | 112 =>
          let t'10 := j
          options := ({ options with pos_azi := true } : Gen.bin.geod_cli.Options)
        | 108 =>
          let t'13 := j
          options := ({ options with list := some (Rs.fromUtf8Lossy (Rs.slice arg (j + (1 : Int)) (Int.ofNat arg.size))) } : Gen.bin.geod_cli.Options)
          return (options, pargs, files)
        | 116 =>
          let t'16 := j
          j := j + (1 : Int)
          let t'17 ← Except.mapError (fun e => (e, options, pargs, files)) (Rs.okOr (Rs.getO arg j) "missing -t col. 1 tag")
          let tag := t'17
          options := ({ options with tag := some tag } : Gen.bin.geod_cli.Options)
        | _ =>
          let part__19 := t'1
          if ((part__19 = (87 : Int)) ∨ (part__19 = (119 : Int))) then
            let letter := part__19
            j := j + (1 : Int)
            let t'20 ← Except.mapError (fun e => (e, options, pargs, files)) (Rs.okOr ((Rs.getO arg j).filter (fun (x__ : Int) => Rs.isDigit x__)) "-W argument missing or non-digit")
            let digit := t'20
            let width := if letter = (87 : Int) then Gen.dms.DmsWidth.Fixed else Gen.dms.DmsWidth.Trimmed
            let t'22 := Gen.dms.DmsFormat.set (α := α) options.dms (digit - (48 : Int)) width
            options := ({ options with dms := t'22 } : Gen.bin.geod_cli.Options)
          else
            let part__23 := t'1
            if ((part__23 = (102 : Int)) ∨ (part__23 = (70 : Int))) then
              let letter := part__23
              index := index + (1 : Int)
              let t'24 ← Except.mapError (fun e => (e, options, pargs, files)) (Rs.okOr (Rs.getO args index) ("missing argument for -" ++ (String.singleton (Char.ofNat letter.toNat))))
              let value := t'24
              if letter = (102 : Int) then
                options := ({ options with oform := some value } : Gen.bin.geod_cli.Options)
              else
                options := ({ options with osform := some value } : Gen.bin.geod_cli.Options)
            else
              match t'1 with
              | other =>
                let t'27 := j
                throw ("invalid option: -" ++ (String.singleton (Char.ofNat other.toNat)), options, pargs, files)
        j := j + (1 : Int)
    else
      if (Rs.getO arg 0) = (some (43 : Int)) then
        if (Int.ofNat pargs.size) ≥ (Gen.bin.geod_cli.MAX_PARGS (α := α) : Int) then
          throw ("overflowed + argument table", options, pargs, files)
        pargs := pargs.push (Rs.sliceStr (Rs.idx args index) (1 : Int) (Rs.slen (Rs.idx args index)))
      else
        files := files.push (Rs.idx args index)
    index := index + (1 : Int)
  return (options, pargs, files)

@[nospecialize] def Gen.bin.geod_cli.Options.tag' {α : Type} [Num α] (self : Gen.bin.geod_cli.Options) : Int :=
  self.tag.getD (35 : Int)

@[nospecialize] def Gen.bin.geod_cli.MAX_LINE {α : Type} [Num α] : Int :=
  (200 : Int)

@[nospecialize] def Gen.bin.geod_cli.next_line {α : Type} [Num α] (input : (Array Int)) (pos : Int) : ((Option (Array Int)) × Int) := Id.run do
  let mut pos := pos
  let some t'1 := if pos ≤ (Int.ofNat input.size) ∧ (Int.ofNat input.size) ≤ Int.ofNat input.size then some (Rs.slice input pos (Int.ofNat input.size)) else none
    | return (none, pos)
  let rest := t'1
  if rest.isEmpty = true then
    return (none, pos)
  let limit := Rs.imin (Int.ofNat rest.size) ((Gen.bin.geod_cli.MAX_LINE (α := α) : Int) - (1 : Int))
  let (line, cut) := match ((Rs.slice rest (0 : Int) limit).findIdx? (fun (c : Int) => decide (c = (10 : Int)))).map Int.ofNat with | some index => (Rs.slice rest (0 : Int) (index + 1), false) | none => (Rs.slice rest (0 : Int) limit, true)
  let mut line := line
  pos := pos + (Int.ofNat line.size)
  if cut = true then
    line := line.push (10 : Int)
    for _ in [0:Rs.loopFuel] do
      let some c := Rs.getO input pos
        | break
      pos := pos + (1 : Int)
      if c = (10 : Int) then
        break
  return (some line, pos)

@[nospecialize] def Gen.bin.geod_cli.DEG_TO_RAD {α : Type} [Num α] : α :=
  (0.017453292519943296 : α)

@[nospecialize] def Gen.bin.geod_cli.Calc.forward {α : Type} [Num α] (self : (Gen.bin.geod_cli.Calc α)) : (Gen.bin.geod_cli.Calc α) := Id.run do
  let mut self := self
  let some line := self.line
    | return self
  let mut line := line
  let (lat2, lon2, azimuth2) := Gen.geod.Line.position (α := α) line self.distance
  let azimuth2'2 := azimuth2 + (if azimuth2 ≥ (0.0 : α) then (-180.0 : α) else (180.0 : α))
  self := ({ self with phi2 := lat2 * (Gen.bin.geod_cli.DEG_TO_RAD (α := α) : α) } : (Gen.bin.geod_cli.Calc α))
  self := ({ self with lam2 := lon2 * (Gen.bin.geod_cli.DEG_TO_RAD (α := α) : α) } : (Gen.bin.geod_cli.Calc α))
  self := ({ self with al21 := azimuth2'2 * (Gen.bin.geod_cli.DEG_TO_RAD (α := α) : α) } : (Gen.bin.geod_cli.Calc α))
  return self

@[nospecialize] def Gen.bin.geod_cli.Calc.inverse {α : Type} [Num α] (self : (Gen.bin.geod_cli.Calc α)) : (Gen.bin.geod_cli.Calc α) := Id.run do
  let mut self := self
  let inv := Gen.geod.Geod.inverse (α := α) self.geod (self.phi1 / (Gen.bin.geod_cli.DEG_TO_RAD (α := α) : α)) (self.lam1 / (Gen.bin.geod_cli.DEG_TO_RAD (α := α) : α)) (self.phi2 / (Gen.bin.geod_cli.DEG_TO_RAD (α := α) : α)) (self.lam2 / (Gen.bin.geod_cli.DEG_TO_RAD (α := α) : α))
  let back := inv.azimuth2 + (Num.copysign (180.0 : α) (-inv.azimuth2))
  self := ({ self with al12 := inv.azimuth1 * (Gen.bin.geod_cli.DEG_TO_RAD (α := α) : α) } : (Gen.bin.geod_cli.Calc α))
  self := ({ self with al21 := (Num.copysign back (-inv.azimuth2)) * (Gen.bin.geod_cli.DEG_TO_RAD (α := α) : α) } : (Gen.bin.geod_cli.Calc α))
  self := ({ self with distance := inv.distance } : (Gen.bin.geod_cli.Calc α))
  return self

@[nospecialize] def Gen.bin.geod_cli.Calc.pre {α : Type} [Num α] (self : (Gen.bin.geod_cli.Calc α)) : (Gen.bin.geod_cli.Calc α) := Id.run do
  let mut self := self
  self := ({ self with line := some (Gen.geod.Geod.line (α := α) self.geod (self.phi1 / (Gen.bin.geod_cli.DEG_TO_RAD (α := α) : α)) (self.lam1 / (Gen.bin.geod_cli.DEG_TO_RAD (α := α) : α)) (self.al12 / (Gen.bin.geod_cli.DEG_TO_RAD (α := α) : α))) } : (Gen.bin.geod_cli.Calc α))
  return self

@[nospecialize] def Gen.bin.geod_cli.parse_record {α : Type} [Num α] (line : (Array Int)) (options : Gen.bin.geod_cli.Options) (calc' : (Gen.bin.geod_cli.Calc α)) : (Int × (Gen.bin.geod_cli.Calc α)) := Id.run do
  let mut calc' := calc'
  let mut s := (0 : Int)
  let mut t'1 : α := default
  if True then
    if True then
      let (value, used) := (Gen.bin.dms.dmstor (α := α)) (Rs.slice line s (Int.ofNat line.size))
      s := s + used
      t'1 := value
  calc' := ({ calc' with phi1 := t'1 } : (Gen.bin.geod_cli.Calc α))
  let mut t'3 : α := default
  if True then
    if True then
      let (value, used) := (Gen.bin.dms.dmstor (α := α)) (Rs.slice line s (Int.ofNat line.size))
      s := s + used
      t'3 := value
  calc' := ({ calc' with lam1 := t'3 } : (Gen.bin.geod_cli.Calc α))
  if options.inverse = true then
    let mut t'5 : α := default
    if True then
      if True then
        let (value, used) := (Gen.bin.dms.dmstor (α := α)) (Rs.slice line s (Int.ofNat line.size))
        s := s + used
        t'5 := value
    calc' := ({ calc' with phi2 := t'5 } : (Gen.bin.geod_cli.Calc α))
    let mut t'7 : α := default
    if True then
      if True then
        let (value, used) := (Gen.bin.dms.dmstor (α := α)) (Rs.slice line s (Int.ofNat line.size))
        s := s + used
        t'7 := value
    calc' := ({ calc' with lam2 := t'7 } : (Gen.bin.geod_cli.Calc α))
    let t'10 := Gen.bin.geod_cli.Calc.inverse (α := α) calc'
    calc' := t'10
  else
    let mut t'11 : α := default
    if True then
      if True then
        let (value, used) := (Gen.bin.dms.dmstor (α := α)) (Rs.slice line s (Int.ofNat line.size))
        s := s + used
        t'11 := value
    calc' := ({ calc' with al12 := t'11 } : (Gen.bin.geod_cli.Calc α))
    let (distance, used) := (Gen.dms.strtod (α := α)) (Rs.slice line s (Int.ofNat line.size))
    s := s + used
    calc' := ({ calc' with distance := distance * calc'.to_meter } : (Gen.bin.geod_cli.Calc α))
    let t'14 := Gen.bin.geod_cli.Calc.pre (α := α) calc'
    calc' := t'14
    let t'16 := Gen.bin.geod_cli.Calc.forward (α := α) calc'
    calc' := t'16
  if options.pos_azi = true then
    if calc'.al12 < (0.0 : α) then
      calc' := ({ calc' with al12 := calc'.al12 + ((2.0 : α) * (Num.pi : α)) } : (Gen.bin.geod_cli.Calc α))
    if calc'.al21 < (0.0 : α) then
      calc' := ({ calc' with al21 := calc'.al21 + ((2.0 : α) * (Num.pi : α)) } : (Gen.bin.geod_cli.Calc α))
  return (s, calc')

@[nospecialize] def Gen.bin.geod_cli.Options.osform' {α : Type} [Num α] (self : Gen.bin.geod_cli.Options) : String :=
  self.osform.getD "%.3f"

@[nospecialize] def Gen.bin.geod_cli.number_text {α : Type} [Num α] (format : String) (value : α) : String :=
  ((Gen.bin.dms.format_number (α := α)) format value).getD default

@[nospecialize] def Gen.bin.geod_cli.azimuth_text {α : Type} [Num α] (radians : α) (options : Gen.bin.geod_cli.Options) : String :=
  match options.oform with | some format => (Gen.bin.geod_cli.number_text (α := α)) format (radians * (Gen.bin.dms.RAD_TO_DEG (α := α) : α)) | none => (Gen.bin.dms.rtodms (α := α)) radians options.dms (0 : Int) (0 : Int)

@[nospecialize] def Gen.bin.geod_cli.print_ll {α : Type} [Num α] (phi : α) (lam : α) (options : Gen.bin.geod_cli.Options) : String :=
  match options.oform with | some format => ((Gen.bin.geod_cli.number_text (α := α)) format (phi * (Gen.bin.dms.RAD_TO_DEG (α := α) : α))) ++ "\t" ++ ((Gen.bin.geod_cli.number_text (α := α)) format (lam * (Gen.bin.dms.RAD_TO_DEG (α := α) : α))) | none => ((Gen.bin.dms.rtodms (α := α)) phi options.dms (78 : Int) (83 : Int)) ++ "\t" ++ ((Gen.bin.dms.rtodms (α := α)) lam options.dms (69 : Int) (87 : Int))

@[nospecialize] def Gen.bin.geod_cli.record_text {α : Type} [Num α] (options : Gen.bin.geod_cli.Options) (calc' : (Gen.bin.geod_cli.Calc α)) : String :=
  (let distance := (Gen.bin.geod_cli.number_text (α := α)) (Gen.bin.geod_cli.Options.osform' (α := α) options) (calc'.distance * calc'.fr_meter); let az12 := (Gen.bin.geod_cli.azimuth_text (α := α)) calc'.al12 options; let az21 := (Gen.bin.geod_cli.azimuth_text (α := α)) calc'.al21 options; if options.full = true then (((Gen.bin.geod_cli.print_ll (α := α)) calc'.phi1 calc'.lam1 options) ++ "\t" ++ ((Gen.bin.geod_cli.print_ll (α := α)) calc'.phi2 calc'.lam2 options) ++ "\t" ++ az12 ++ "\t" ++ az21 ++ "\t" ++ distance) else (if options.inverse = true then (az12 ++ "\t" ++ az21 ++ "\t" ++ distance) else (((Gen.bin.geod_cli.print_ll (α := α)) calc'.phi2 calc'.lam2 options) ++ "\t" ++ az21)))

@[nospecialize] def Gen.bin.geod_cli.process {α : Type} [Num α] (input : (Array Int)) (options : Gen.bin.geod_cli.Options) (calc' : (Gen.bin.geod_cli.Calc α)) : ((Array Int) × (Gen.bin.geod_cli.Calc α)) := Id.run do
  let mut calc' := calc'
  let mut out : (Array Int) := #[]
  let mut pos := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    let (t'1, t'2) := Gen.bin.geod_cli.next_line (α := α) input pos
    pos := t'2
    let some line := t'1
      | break
    if (Rs.getO line 0) = (some (Gen.bin.geod_cli.Options.tag' (α := α) options)) then
      out := out ++ line
      continue
    let (t'3, t'4) := Gen.bin.geod_cli.parse_record (α := α) line options calc'
    calc' := t'4
    let mut rest := t'3
    if rest = (Int.ofNat line.size) then
      rest := rest - (1 : Int)
    out := out ++ (Rs.bytes ((Gen.bin.geod_cli.record_text (α := α)) options calc'))
    out := out ++ (Rs.slice line rest (Int.ofNat line.size))
  return (out, calc')

@[nospecialize] def Gen.bin.geod_cli.adjlon {α : Type} [Num α] (longitude : α) : α := Id.run do
  if (Num.abs longitude) < ((Num.pi : α) + (1.0e-12 : α)) then
    return longitude
  let two_pi := (2.0 : α) * (Num.pi : α)
  let shifted := longitude + (Num.pi : α)
  let shifted'1 := shifted - (two_pi * (Num.floor (shifted / two_pi)))
  return shifted'1 - (Num.pi : α)

@[nospecialize] def Gen.bin.geod_cli.push_line {α : Type} [Num α] (out : String) (text : String) : String := Id.run do
  let mut out := out
  out := out ++ text
  out := out.push '\n'
  return out

@[nospecialize] def Gen.bin.geod_cli.usize_as_f64 {α : Type} [Num α] (value : Int) : α :=
  (Rs.parseF (toString value) : Except Unit α).toOption.getD (0.0 : α)

@[nospecialize] def Gen.bin.geod_cli.run_mode {α : Type} [Num α] (calc' : (Gen.bin.geod_cli.Calc α)) (options : Gen.bin.geod_cli.Options) (mode : (Gen.bin.geod_cli.Mode α)) : (String × (Gen.bin.geod_cli.Calc α)) := Id.run do
  let mut calc' := calc'
  let mut out : String := ""
  match mode with
  | Gen.bin.geod_cli.Mode.Arc steps step =>
    let t'3 := Gen.bin.geod_cli.push_line (α := α) out ((Gen.bin.geod_cli.print_ll (α := α)) calc'.phi2 calc'.lam2 options)
    out := t'3
    let mut azimuth := calc'.al12
    for _ in Rs.rangeI (0 : Int) steps do
      azimuth := (Gen.bin.geod_cli.adjlon (α := α)) (azimuth + step)
      calc' := ({ calc' with al12 := azimuth } : (Gen.bin.geod_cli.Calc α))
      let t'5 := Gen.bin.geod_cli.Calc.pre (α := α) calc'
      calc' := t'5
      let t'7 := Gen.bin.geod_cli.Calc.forward (α := α) calc'
      calc' := t'7
      let t'9 := Gen.bin.geod_cli.push_line (α := α) out ((Gen.bin.geod_cli.print_ll (α := α)) calc'.phi2 calc'.lam2 options)
      out := t'9
  | Gen.bin.geod_cli.Mode.Line steps =>
    let (phi_end, lam_end) := (calc'.phi2, calc'.lam2)
    let t'12 := Gen.bin.geod_cli.push_line (α := α) out ((Gen.bin.geod_cli.print_ll (α := α)) calc'.phi1 calc'.lam1 options)
    out := t'12
    let del := calc'.distance / ((Gen.bin.geod_cli.usize_as_f64 (α := α)) (Rs.imax steps (1 : Int)))
    calc' := ({ calc' with distance := del } : (Gen.bin.geod_cli.Calc α))
    for _ in Rs.rangeI (1 : Int) steps do
      let t'14 := Gen.bin.geod_cli.Calc.forward (α := α) calc'
      calc' := t'14
      let t'16 := Gen.bin.geod_cli.push_line (α := α) out ((Gen.bin.geod_cli.print_ll (α := α)) calc'.phi2 calc'.lam2 options)
      out := t'16
      calc' := ({ calc' with distance := calc'.distance + del } : (Gen.bin.geod_cli.Calc α))
    let t'18 := Gen.bin.geod_cli.push_line (α := α) out ((Gen.bin.geod_cli.print_ll (α := α)) phi_end lam_end options)
    out := t'18
  return (out, calc')

@[nospecialize] def Gen.bin.geod_cli.Calc.new {α : Type} [Num α] (geod : (Gen.geod.Geod α)) : (Gen.bin.geod_cli.Calc α) :=
  ({ geod := geod, phi1 := (0.0 : α), lam1 := (0.0 : α), phi2 := (0.0 : α), lam2 := (0.0 : α), al12 := (0.0 : α), al21 := (0.0 : α), distance := (0.0 : α), line := none, to_meter := (1.0 : α), fr_meter := (1.0 : α) } : (Gen.bin.geod_cli.Calc α))

@[nospecialize] def Gen.bin.geod_cli.ELLIPSOID_KEYS {α : Type} [Num α] : (Array String) :=
  #["ellps", "a", "b", "rf", "f", "es",
    "e", "R", "R_A", "R_V", "R_a", "R_g",
    "R_h", "R_lat_a", "R_lat_g"]

@[nospecialize] def Gen.bin.geod_cli.angle {α : Type} [Num α] (text : (Option String)) : α :=
  (Option.map (fun (text'1 : String) => ((Gen.bin.dms.dmstor (α := α)) (Rs.bytes text'1)).1) text).getD (0.0 : α)

@[nospecialize] def Gen.bin.geod_cli.arg_value {α : Type} [Num α] (parg : String) (key : String) : (Option String) :=
  (let t'1 := Rs.splitOnce parg (Rs.pChar '='); match t'1 with | some (name, text) => (if (name = key) then (some text) else (match t'1 with | none => (if (parg = key) then (some "") else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none))) | _ => (match t'1 with | none => (if (parg = key) then (some "") else (match t'1 with | _ => none)) | _ => (match t'1 with | _ => none)))

@[nospecialize] def Gen.bin.geod_cli.integer {α : Type} [Num α] (text : (Option String)) : Int :=
  (Option.map (fun (text'1 : String) => (let trimmed := Rs.trimStart text'1; let (sign, digits) := match Rs.stripPrefix trimmed (Rs.pChar '-') with | some rest => ((-1 : Int), rest) | none => ((1 : Int), (Rs.stripPrefix trimmed (Rs.pChar '+')).getD trimmed); let end' := (Rs.find digits (Rs.pFn (fun (c : Char) => !(Rs.isDigit (Rs.cp c))))).getD (Rs.slen digits); (Option.map (fun (value : Int) => sign * value) (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) (Rs.sliceStr digits 0 end')).toOption).getD (0 : Int))) text).getD (0 : Int)

@[nospecialize] def Gen.bin.geod_cli.integer_of {α : Type} [Num α] (value : α) : Int :=
  (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Num.fixed 0 value)).toOption.getD (0 : Int)

@[nospecialize] def Gen.bin.geod_cli.key_of {α : Type} [Num α] (parg : String) : String :=
  (Option.map (fun ((key, _) : (String × String)) => key) (Rs.splitOnce parg (Rs.pChar '='))).getD parg

@[nospecialize] def Gen.bin.geod_cli.number {α : Type} [Num α] (text : (Option String)) : (Option α) :=
  Option.map (fun (text'1 : String) => ((Gen.dms.strtod (α := α)) (Rs.bytes text'1)).1) text

@[nospecialize] def Gen.bin.geod_cli.setup {α : Type} [Num α] (pargs : (Array String)) : (Except String ((Gen.bin.geod_cli.Calc α) × (Option (Gen.bin.geod_cli.Mode α)))) := do
  if pargs.isEmpty = true then
    throw "no arguments in initialization list"
  let ellipsoid := (pargs.filter (fun (parg : String) => (Gen.bin.geod_cli.ELLIPSOID_KEYS (α := α) : (Array String)).contains ((Gen.bin.geod_cli.key_of (α := α)) parg))).map (fun (parg : String) => "+" ++ parg)
  if ellipsoid.isEmpty = true then
    throw "ellipsoid setup failure"
  let definition := "+proj=longlat " ++ (Rs.join ellipsoid " ")
  let t'1 ← Except.mapError (fun (_ : Gen.engine.CreateError) => "ellipsoid setup failure") ((Gen.engine.Operation.create (α := α)) definition)
  let operation := t'1
  let (a, es) := Gen.engine.Operation.distance_ellipsoid (α := α) operation
  let flattening := es / ((1.0 : α) + (Num.sqrt ((1.0 : α) - es)))
  let mut calc' := (Gen.bin.geod_cli.Calc.new (α := α)) ((Gen.geod.Geod.new (α := α)) a flattening)
  let value := fun (key : String) => pargs.findSome? (fun (parg : String) => (Gen.bin.geod_cli.arg_value (α := α)) parg key)
  match value "units" with
  | some name =>
    let t'2 ← Rs.okOr (Option.map (fun (unit : (Gen.listing.LinearUnit α)) => unit.conv_factor) (((Gen.listing.linear_units (α := α)).getD default).find? (fun (unit : (Gen.listing.LinearUnit α)) => decide (unit.short_name = name)))) (name ++ " unknown unit conversion id")
    let factor := t'2
    calc' := ({ calc' with to_meter := factor } : (Gen.bin.geod_cli.Calc α))
    calc' := ({ calc' with fr_meter := (1.0 : α) / factor } : (Gen.bin.geod_cli.Calc α))
  | _ =>
    pure ()
  if (value "lat_1").isNone = true then
    return (calc', none)
  calc' := ({ calc' with phi1 := (Gen.bin.geod_cli.angle (α := α)) (value "lat_1") } : (Gen.bin.geod_cli.Calc α))
  calc' := ({ calc' with lam1 := (Gen.bin.geod_cli.angle (α := α)) (value "lon_1") } : (Gen.bin.geod_cli.Calc α))
  if (value "lat_2").isSome = true then
    calc' := ({ calc' with phi2 := (Gen.bin.geod_cli.angle (α := α)) (value "lat_2") } : (Gen.bin.geod_cli.Calc α))
    calc' := ({ calc' with lam2 := (Gen.bin.geod_cli.angle (α := α)) (value "lon_2") } : (Gen.bin.geod_cli.Calc α))
    let t'4 := Gen.bin.geod_cli.Calc.inverse (α := α) calc'
    calc' := t'4
    let t'6 := Gen.bin.geod_cli.Calc.pre (α := α) calc'
    calc' := t'6
  else
    calc' := ({ calc' with distance := ((Gen.bin.geod_cli.number (α := α)) (value "S")).getD (0.0 : α) } : (Gen.bin.geod_cli.Calc α))
    if Num.eq calc'.distance (0.0 : α) then
      throw "incomplete geodesic/arc info"
    calc' := ({ calc' with al12 := (Gen.bin.geod_cli.angle (α := α)) (value "A") } : (Gen.bin.geod_cli.Calc α))
    let t'8 := Gen.bin.geod_cli.Calc.pre (α := α) calc'
    calc' := t'8
    let t'10 := Gen.bin.geod_cli.Calc.forward (α := α) calc'
    calc' := t'10
  let arc_steps := (Gen.bin.geod_cli.integer (α := α)) (value "n_A")
  if arc_steps > (0 : Int) then
    let step := (Gen.bin.geod_cli.angle (α := α)) (value "del_A")
    if Num.eq step (0.0 : α) then
      throw "del azimuth == 0"
    let steps := (if 0 ≤ arc_steps ∧ arc_steps ≤ (2 ^ 64 - 1) then Except.ok arc_steps else Except.error ()).toOption.getD (0 : Int)
    return (calc', some (Gen.bin.geod_cli.Mode.Arc steps step))
  let del_s := Num.abs (((Gen.bin.geod_cli.number (α := α)) (value "del_S")).getD (0.0 : α))
  let mut t'11 : Int := default
  if ¬ Num.eq del_s (0.0 : α) then
    let count := Num.floor ((calc'.distance / del_s) + (0.5 : α))
    t'11 := (if 0 ≤ ((Gen.bin.geod_cli.integer_of (α := α)) count) ∧ ((Gen.bin.geod_cli.integer_of (α := α)) count) ≤ (2 ^ 64 - 1) then Except.ok ((Gen.bin.geod_cli.integer_of (α := α)) count) else Except.error ()).toOption.getD (0 : Int)
  else
    let count := (Gen.bin.geod_cli.integer (α := α)) (value "n_S")
    if count ≤ (0 : Int) then
      throw "no interval divisor selected"
    t'11 := (if 0 ≤ count ∧ count ≤ (2 ^ 64 - 1) then Except.ok count else Except.error ()).toOption.getD (0 : Int)
  let steps := t'11
  return (calc', some (Gen.bin.geod_cli.Mode.Line steps))

@[nospecialize] def Gen.bin.geod_cli.run {α : Type} [Num α] (argv : (Array String)) (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) (in_stream : Gen.outside.File) : (Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let mut in_stream := in_stream
  let program := (Gen.bin.dms.program_name (α := α)) argv
  let direction := (Gen.bin.dms.direction_of (α := α)) program
  let args := Rs.slice argv (1 : Int) (Int.ofNat argv.size)
  if args.isEmpty = true then
    let t'3 := Gen.outside.Sink.write_all (α := α) err_stream (Rs.bytes ("usage: " ++ program ++ " [-afFIlptwW [args]] [+opt[=arg] ...] [file ...]\n"))
    match t'3 with
    | .ok t'2 =>
      err_stream := t'2
    | .error _ => pure ()
    return ((0 : Int), out_stream, err_stream, in_stream)
  let mut options : Gen.bin.geod_cli.Options := ({ full := false, inverse := decide (direction = Gen.bin.dms.Direction.Inverse), tag := none, pos_azi := false, oform := none, osform := none, dms := Gen.dms.DmsFormat.default' (α := α), list := none } : Gen.bin.geod_cli.Options)
  let mut pargs := #[]
  let mut files : (Array String) := #[]
  let t'8 := Gen.bin.geod_cli.parse_args (α := α) args options pargs files
  match t'8 with
  | .ok (t'5, t'6, t'7) =>
    options := t'5
    pargs := t'6
    files := t'7
  | .error (_, t'5, t'6, t'7) =>
    options := t'5
    pargs := t'6
    files := t'7
  match Except.map (fun _ => ()) (Except.mapError (fun e => e.1) t'8) with
  | .error message =>
    let (t'9, t'10) := Gen.bin.geod_cli.fail (α := α) program message err_stream
    err_stream := t'10
    return (t'9, out_stream, err_stream, in_stream)
  | _ =>
    pure ()
  match options.list with
  | some list =>
    match Rs.getO (Rs.chars list) 0 with
    | none | some 'e' =>
      let (t'13, t'14) := Gen.bin.geod_cli.list_out (α := α) (Gen.bin.lists.ellipsoids (α := α)) out_stream
      out_stream := t'14
      return (t'13, out_stream, err_stream, in_stream)
    | some 'u' =>
      let (t'16, t'17) := Gen.bin.geod_cli.list_out (α := α) (Gen.bin.lists.units (α := α)) out_stream
      out_stream := t'17
      return (t'16, out_stream, err_stream, in_stream)
    | some other =>
      let (t'19, t'20) := Gen.bin.geod_cli.fail (α := α) program ("invalid list option: l" ++ (String.singleton other)) err_stream
      err_stream := t'20
      return (t'19, out_stream, err_stream, in_stream)
  | _ =>
    pure ()
  let mut t'22 : ((Gen.bin.geod_cli.Calc α) × (Option (Gen.bin.geod_cli.Mode α))) := default
  match (Gen.bin.geod_cli.setup (α := α)) pargs with
  | .ok setup =>
    t'22 := setup
  | .error message =>
    let (t'23, t'24) := Gen.bin.geod_cli.fail (α := α) program message err_stream
    err_stream := t'24
    return (t'23, out_stream, err_stream, in_stream)
  let (calc', mode) := t'22
  let mut calc' := calc'
  match mode with
  | some mode'25 =>
    if ¬ (files.isEmpty = true) then
      let (t'27, t'28) := Gen.bin.geod_cli.fail (α := α) program "files specified for arc/geodesic mode" err_stream
      err_stream := t'28
      return (t'27, out_stream, err_stream, in_stream)
    let (t'29, t'30) := Gen.bin.geod_cli.run_mode (α := α) calc' options mode'25
    calc' := t'30
    let text := t'29
    let t'33 := Gen.outside.Sink.write_all (α := α) out_stream (Rs.bytes text)
    match t'33 with
    | .ok t'32 =>
      out_stream := t'32
    | .error _ => pure ()
    return ((0 : Int), out_stream, err_stream, in_stream)
  | _ =>
    pure ()
  if files.isEmpty = true then
    files := files.push "-"
  for name in files do
    let mut t'35 : (Array Int) := default
    if name = "-" then
      let mut bytes : (Array Int) := #[]
      let t'39 := Gen.outside.File.read_to_end (α := α) in_stream bytes
      match t'39 with
      | .ok (t'36, t'37, t'38) =>
        in_stream := t'37
        bytes := t'38
      | .error _ => pure ()
      if (Except.map (fun x => x.1) t'39).toOption.isNone = true then
        let (t'40, t'41) := Gen.bin.geod_cli.fail (α := α) program "could not read <stdin>" err_stream
        err_stream := t'41
        return (t'40, out_stream, err_stream, in_stream)
      t'35 := bytes
    else
      match (Gen.outside.read (α := α)) name with
      | .ok bytes =>
        t'35 := bytes
      | .error _ =>
        let t'44 := Gen.outside.Sink.write_all (α := α) err_stream (Rs.bytes ("<" ++ program ++ ">: input file: " ++ name ++ "\n"))
        match t'44 with
        | .ok t'43 =>
          err_stream := t'43
        | .error _ => pure ()
        continue
    let input := t'35
    let (t'45, t'46) := Gen.bin.geod_cli.process (α := α) input options calc'
    calc' := t'46
    let output := t'45
    let t'49 := Gen.outside.Sink.write_all (α := α) out_stream output
    match t'49 with
    | .ok t'48 =>
      out_stream := t'48
    | .error _ => pure ()
  return ((0 : Int), out_stream, err_stream, in_stream)

end ProjModel

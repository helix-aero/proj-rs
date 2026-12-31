-- Written by formal/extract from src/bin/support/proj_cli.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.dms
import ProjModel.Gen.dms
import ProjModel.Gen.listing

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.bin.proj_cli.Slot where
  | East
  | North
deriving Inhabited, Repr, DecidableEq
def Gen.bin.proj_cli.Slot.toIdx : Gen.bin.proj_cli.Slot → Int
  | .East => 0
  | .North => 1

structure Gen.bin.proj_cli.CrsAxes (α : Type) where
  slots : (Array (Gen.bin.proj_cli.Slot × α))
  northing_first : Bool
deriving Inhabited

@[nospecialize] def Gen.bin.proj_cli.CrsAxes.EAST_NORTH {α : Type} [Num α] : (Gen.bin.proj_cli.CrsAxes α) :=
  ({ slots := #[(Gen.bin.proj_cli.Slot.East, (1.0 : α)), (Gen.bin.proj_cli.Slot.North, (1.0 : α))], northing_first := false } : (Gen.bin.proj_cli.CrsAxes α))

structure Gen.bin.proj_cli.Binary where
  input : Bool
  output : Bool
deriving Inhabited, Repr, DecidableEq

inductive Gen.bin.proj_cli.Monitor where
  | Off
  | List
  | Figure
deriving Inhabited, Repr, DecidableEq
def Gen.bin.proj_cli.Monitor.toIdx : Gen.bin.proj_cli.Monitor → Int
  | .Off => 0
  | .List => 1
  | .Figure => 2

structure Gen.bin.proj_cli.Reversal where
  input : Bool
  output : Bool
deriving Inhabited, Repr, DecidableEq

structure Gen.bin.proj_cli.Options (α : Type) where
  inverse : Bool
  echo : Bool
  factors : Bool
  oform : (Option String)
  tag : (Option Int)
  dms : Gen.dms.DmsFormat
  definition : String
  crs : (Option String)
  reversal : Gen.bin.proj_cli.Reversal
  binary : Gen.bin.proj_cli.Binary
  error_text : String
  prescale : (Option α)
  postscale : (Option α)
  list : (Option String)
  monitor : Gen.bin.proj_cli.Monitor
deriving Inhabited

@[nospecialize] def Gen.bin.proj_cli.atoi {α : Type} [Num α] (text : String) : Int :=
  (let trimmed := Rs.trimStart text; let (sign, digits) := match Rs.stripPrefix trimmed (Rs.pChar '-') with | some rest => ((-1 : Int), rest) | none => ((1 : Int), (Rs.stripPrefix trimmed (Rs.pChar '+')).getD trimmed); let end' := (Rs.find digits (Rs.pFn (fun (ch : Char) => !(Rs.isDigit (Rs.cp ch))))).getD (Rs.slen digits); (Option.map (fun (value : Int) => sign * value) (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) (Rs.sliceStr digits 0 end')).toOption).getD (0 : Int))

@[nospecialize] def Gen.bin.proj_cli.scale_argument {α : Type} [Num α] (text : String) : (Except String α) := do
  let value := match Rs.getStr text 0 (2 : Int) with | some "1/" | some "1:" => (1.0 : α) / ((Gen.dms.strtod (α := α)) (Rs.slice (Rs.bytes text) (2 : Int) (Int.ofNat (Rs.bytes text).size))).1 | _ => ((Gen.dms.strtod (α := α)) (Rs.bytes text)).1
  if (Num.eq value (0.0 : α)) ∨ (¬ ((Num.isFinite value) = true)) then
    throw "invalid scale argument"
  return value

@[nospecialize] def Gen.bin.proj_cli.Options.parse {α : Type} [Num α] (args : (Array String)) (direction : Gen.bin.dms.Direction) : (Except String (Gen.bin.proj_cli.Options α)) := do
  let mut options : (Gen.bin.proj_cli.Options α) := ({ inverse := decide (direction = Gen.bin.dms.Direction.Inverse), echo := false, factors := false, oform := none, tag := none, dms := Gen.dms.DmsFormat.default' (α := α), definition := "", crs := none, reversal := (default : Gen.bin.proj_cli.Reversal), binary := (default : Gen.bin.proj_cli.Binary), error_text := "*\t*", prescale := none, postscale := none, list := none, monitor := Gen.bin.proj_cli.Monitor.Off } : (Gen.bin.proj_cli.Options α))
  let mut scale : (Option α) := none
  let mut plus : (Array String) := #[]
  let mut index := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (index < (Int.ofNat args.size)) then break
    let arg := Rs.idx args index
    if (arg = "-h") ∨ (arg = "--help") then
      pure ()
    else
      match (Rs.stripPrefix arg (Rs.pChar '-')).filter (fun (rest : String) => !rest.isEmpty) with
      | some letters =>
        let mut chars := Rs.chars letters
        for _ in [0:Rs.loopFuel] do
          let t'1 := Rs.getO chars 0
          chars := Rs.slice chars 1 (Int.ofNat chars.size)
          let some letter := t'1
            | break
          let t'2 := letter
          match t'2 with
          | 'E' =>
            options := ({ options with echo := true } : (Gen.bin.proj_cli.Options α))
          | 'I' =>
            options := ({ options with inverse := true } : (Gen.bin.proj_cli.Options α))
          | 'S' =>
            options := ({ options with factors := true } : (Gen.bin.proj_cli.Options α))
          | 'v' =>
            if (options.monitor = Gen.bin.proj_cli.Monitor.Off) then
              options := ({ options with monitor := Gen.bin.proj_cli.Monitor.List } : (Gen.bin.proj_cli.Options α))
            else
              match t'2 with
              | 'v' =>
                pure ()
              | 'V' =>
                options := ({ options with monitor := Gen.bin.proj_cli.Monitor.Figure } : (Gen.bin.proj_cli.Options α))
              | 'b' =>
                options := ({ options with binary := ({ options.binary with input := true } : Gen.bin.proj_cli.Binary) } : (Gen.bin.proj_cli.Options α))
                options := ({ options with binary := ({ options.binary with output := true } : Gen.bin.proj_cli.Binary) } : (Gen.bin.proj_cli.Options α))
              | 'i' =>
                options := ({ options with binary := ({ options.binary with input := true } : Gen.bin.proj_cli.Binary) } : (Gen.bin.proj_cli.Options α))
              | 'o' =>
                options := ({ options with binary := ({ options.binary with output := true } : Gen.bin.proj_cli.Binary) } : (Gen.bin.proj_cli.Options α))
              | 'r' =>
                options := ({ options with reversal := ({ options.reversal with input := true } : Gen.bin.proj_cli.Reversal) } : (Gen.bin.proj_cli.Options α))
              | 's' =>
                options := ({ options with reversal := ({ options.reversal with output := true } : Gen.bin.proj_cli.Reversal) } : (Gen.bin.proj_cli.Options α))
              | 'l' =>
                options := ({ options with list := some (String.ofList chars.toList) } : (Gen.bin.proj_cli.Options α))
                return options
              | 'e' =>
                index := index + (1 : Int)
                let t'16 ← Rs.okOr (Rs.getO args index) "missing argument for -e"
                options := ({ options with error_text := t'16 } : (Gen.bin.proj_cli.Options α))
              | 'm' =>
                index := index + (1 : Int)
                let t'18 ← Rs.okOr (Rs.getO args index) "missing argument for -m"
                let value := t'18
                let t'19 ← (Gen.bin.proj_cli.scale_argument (α := α)) value
                scale := some t'19
              | 'd' =>
                index := index + (1 : Int)
                let t'21 ← Rs.okOr (Rs.getO args index) "missing argument for -d"
                let digits := t'21
                let format := "%." ++ (toString ((Gen.bin.proj_cli.atoi (α := α)) digits)) ++ "f"
                if ((Gen.bin.dms.format_number (α := α)) format (0.0 : α)).isNone = true then
                  throw ("invalid format string " ++ format)
                options := ({ options with oform := some format } : (Gen.bin.proj_cli.Options α))
                break
              | 'f' =>
                index := index + (1 : Int)
                let t'23 ← Rs.okOr (Rs.getO args index) "missing -f value"
                let value := t'23
                if ((Gen.bin.dms.format_number (α := α)) value (0.0 : α)).isNone = true then
                  throw ("invalid format string " ++ value)
                options := ({ options with oform := some value } : (Gen.bin.proj_cli.Options α))
              | 't' =>
                let t'25 := Rs.getO chars 0
                chars := Rs.slice chars 1 (Int.ofNat chars.size)
                let t'26 ← Rs.okOr t'25 "missing -t col. 1 tag"
                let tag := t'26
                if (Rs.cp tag) > (255 : Int) then
                  throw "tag must be ASCII"
                options := ({ options with tag := some (Rs.wrapU 8 (Rs.cp tag)) } : (Gen.bin.proj_cli.Options α))
              | 'w' | 'W' =>
                let t'28 := Rs.getO chars 0
                chars := Rs.slice chars 1 (Int.ofNat chars.size)
                let t'29 ← Rs.okOr (t'28.bind (fun (c : Char) => Rs.toDigit c (10 : Int))) "-W argument missing or non-digit"
                let digit := t'29
                let width := if letter = 'W' then Gen.dms.DmsWidth.Fixed else Gen.dms.DmsWidth.Trimmed
                let t'31 := Gen.dms.DmsFormat.set (α := α) options.dms ((if 0 ≤ digit ∧ digit ≤ (2 ^ 64 - 1) then Except.ok digit else Except.error ()).toOption.getD (0 : Int)) width
                options := ({ options with dms := t'31 } : (Gen.bin.proj_cli.Options α))
              | other =>
                throw ("invalid option: -" ++ (String.singleton other))
          | _ =>
            match t'2 with
            | 'v' =>
              pure ()
            | 'V' =>
              options := ({ options with monitor := Gen.bin.proj_cli.Monitor.Figure } : (Gen.bin.proj_cli.Options α))
            | 'b' =>
              options := ({ options with binary := ({ options.binary with input := true } : Gen.bin.proj_cli.Binary) } : (Gen.bin.proj_cli.Options α))
              options := ({ options with binary := ({ options.binary with output := true } : Gen.bin.proj_cli.Binary) } : (Gen.bin.proj_cli.Options α))
            | 'i' =>
              options := ({ options with binary := ({ options.binary with input := true } : Gen.bin.proj_cli.Binary) } : (Gen.bin.proj_cli.Options α))
            | 'o' =>
              options := ({ options with binary := ({ options.binary with output := true } : Gen.bin.proj_cli.Binary) } : (Gen.bin.proj_cli.Options α))
            | 'r' =>
              options := ({ options with reversal := ({ options.reversal with input := true } : Gen.bin.proj_cli.Reversal) } : (Gen.bin.proj_cli.Options α))
            | 's' =>
              options := ({ options with reversal := ({ options.reversal with output := true } : Gen.bin.proj_cli.Reversal) } : (Gen.bin.proj_cli.Options α))
            | 'l' =>
              options := ({ options with list := some (String.ofList chars.toList) } : (Gen.bin.proj_cli.Options α))
              return options
            | 'e' =>
              index := index + (1 : Int)
              let t'42 ← Rs.okOr (Rs.getO args index) "missing argument for -e"
              options := ({ options with error_text := t'42 } : (Gen.bin.proj_cli.Options α))
            | 'm' =>
              index := index + (1 : Int)
              let t'44 ← Rs.okOr (Rs.getO args index) "missing argument for -m"
              let value := t'44
              let t'45 ← (Gen.bin.proj_cli.scale_argument (α := α)) value
              scale := some t'45
            | 'd' =>
              index := index + (1 : Int)
              let t'47 ← Rs.okOr (Rs.getO args index) "missing argument for -d"
              let digits := t'47
              let format := "%." ++ (toString ((Gen.bin.proj_cli.atoi (α := α)) digits)) ++ "f"
              if ((Gen.bin.dms.format_number (α := α)) format (0.0 : α)).isNone = true then
                throw ("invalid format string " ++ format)
              options := ({ options with oform := some format } : (Gen.bin.proj_cli.Options α))
              break
            | 'f' =>
              index := index + (1 : Int)
              let t'49 ← Rs.okOr (Rs.getO args index) "missing -f value"
              let value := t'49
              if ((Gen.bin.dms.format_number (α := α)) value (0.0 : α)).isNone = true then
                throw ("invalid format string " ++ value)
              options := ({ options with oform := some value } : (Gen.bin.proj_cli.Options α))
            | 't' =>
              let t'51 := Rs.getO chars 0
              chars := Rs.slice chars 1 (Int.ofNat chars.size)
              let t'52 ← Rs.okOr t'51 "missing -t col. 1 tag"
              let tag := t'52
              if (Rs.cp tag) > (255 : Int) then
                throw "tag must be ASCII"
              options := ({ options with tag := some (Rs.wrapU 8 (Rs.cp tag)) } : (Gen.bin.proj_cli.Options α))
            | 'w' | 'W' =>
              let t'54 := Rs.getO chars 0
              chars := Rs.slice chars 1 (Int.ofNat chars.size)
              let t'55 ← Rs.okOr (t'54.bind (fun (c : Char) => Rs.toDigit c (10 : Int))) "-W argument missing or non-digit"
              let digit := t'55
              let width := if letter = 'W' then Gen.dms.DmsWidth.Fixed else Gen.dms.DmsWidth.Trimmed
              let t'57 := Gen.dms.DmsFormat.set (α := α) options.dms ((if 0 ≤ digit ∧ digit ≤ (2 ^ 64 - 1) then Except.ok digit else Except.error ()).toOption.getD (0 : Int)) width
              options := ({ options with dms := t'57 } : (Gen.bin.proj_cli.Options α))
            | other =>
              throw ("invalid option: -" ++ (String.singleton other))
      | _ =>
        if (Rs.startsWith arg (Rs.pChar '+')) = true then
          plus := plus.push arg
        else
          if (options.crs.isNone = true) ∧ (plus.isEmpty = true) then
            options := ({ options with crs := some arg } : (Gen.bin.proj_cli.Options α))
          else
            throw ("unexpected argument " ++ arg)
    index := index + (1 : Int)
  options := ({ options with definition := Rs.join plus " " } : (Gen.bin.proj_cli.Options α))
  match scale with
  | some factor =>
    if options.inverse = true then
      options := ({ options with prescale := some ((1.0 : α) / factor) } : (Gen.bin.proj_cli.Options α))
    else
      options := ({ options with postscale := some factor } : (Gen.bin.proj_cli.Options α))
  | _ =>
    pure ()
  return options

@[nospecialize] def Gen.bin.proj_cli.Options.tag' {α : Type} [Num α] (self : (Gen.bin.proj_cli.Options α)) : Int :=
  self.tag.getD (35 : Int)

structure Gen.bin.proj_cli.Measure (α : Type) where
  value : (Option (α × α))
  factors : (Option String)
deriving Inhabited

inductive Gen.bin.proj_cli.Detail where
  | Name
  | Full
deriving Inhabited, Repr, DecidableEq
def Gen.bin.proj_cli.Detail.toIdx : Gen.bin.proj_cli.Detail → Int
  | .Name => 0
  | .Full => 1

@[nospecialize] def Gen.bin.proj_cli.projection {α : Type} [Num α] (id' : String) : String :=
  match (Gen.listing.PROJECTIONS (α := α) : (Array Gen.listing.ProjectionEntry)).find? (fun (entry : Gen.listing.ProjectionEntry) => decide (entry.id' = id')) with | some entry => (Rs.padLeft 9 ' ' entry.id') ++ " : " ++ entry.description ++ "\n" | none => ""

@[nospecialize] def Gen.bin.proj_cli.projections {α : Type} [Num α] (detail : Gen.bin.proj_cli.Detail) : String := Id.run do
  let mut out : String := ""
  for entry in (Gen.listing.PROJECTIONS (α := α) : (Array Gen.listing.ProjectionEntry)) do
    if (match entry.id' with | "latlong" | "longlat" | "geocent" => true | _ => false) = true then
      continue
    out := out ++ (entry.id' ++ " : ")
    if detail = Gen.bin.proj_cli.Detail.Full then
      out := out ++ entry.description
      out := out.push '\n'
    else
      out := out ++ ((Rs.getO (Rs.split entry.description (Rs.pChar '\n')) 0).getD "")
      out := out.push '\n'
  return out

@[nospecialize] def Gen.bin.proj_cli.CrsAxes.in_crs_axes {α : Type} [Num α] (self : (Gen.bin.proj_cli.CrsAxes α)) (east : α) (north : α) : (α × α) := Id.run do
  let t'1 := self.slots.map (fun ((slot, sign) : (Gen.bin.proj_cli.Slot × α)) => match slot with | Gen.bin.proj_cli.Slot.East => sign * east | Gen.bin.proj_cli.Slot.North => sign * north)
  let first := Rs.idx t'1 0
  let second := Rs.idx t'1 1
  return (first, second)

@[nospecialize] def Gen.bin.proj_cli.CrsAxes.in_east_north {α : Type} [Num α] (self : (Gen.bin.proj_cli.CrsAxes α)) (first : α) (second : α) : (α × α) := Id.run do
  let mut point := ((0.0 : α), (0.0 : α))
  for ((slot, sign), value) in self.slots.zip #[first, second] do
    match slot with
    | Gen.bin.proj_cli.Slot.East =>
      point := ((sign * value), point.2)
    | Gen.bin.proj_cli.Slot.North =>
      point := (point.1, (sign * value))
  return point

@[nospecialize] def Gen.bin.proj_cli.MAX_LINE {α : Type} [Num α] : Int :=
  (200 : Int)

@[nospecialize] def Gen.bin.proj_cli.next_line {α : Type} [Num α] (input : (Array Int)) (pos : Int) : ((Option (Array Int)) × Int) := Id.run do
  let mut pos := pos
  let some t'1 := if pos ≤ (Int.ofNat input.size) ∧ (Int.ofNat input.size) ≤ Int.ofNat input.size then some (Rs.slice input pos (Int.ofNat input.size)) else none
    | return (none, pos)
  let rest := t'1
  if rest.isEmpty = true then
    return (none, pos)
  let limit := Rs.imin (Int.ofNat rest.size) ((Gen.bin.proj_cli.MAX_LINE (α := α) : Int) - (1 : Int))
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

@[nospecialize] def Gen.bin.proj_cli.joined {α : Type} [Num α] (first : String) (second : String) : String :=
  first ++ "\t" ++ second

@[nospecialize] def Gen.bin.proj_cli.to_array {α : Type} [Num α] (bytes : (Array Int)) : (Array Int) := Id.run do
  let mut buf := Array.replicate (Int.toNat (8 : Int)) (0 : Int)
  buf := Rs.slice bytes (0 : Int) (8 : Int)
  return buf

end ProjModel

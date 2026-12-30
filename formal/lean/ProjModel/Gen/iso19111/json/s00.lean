-- Written by formal/extract from src/iso19111/json.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs_text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.iso19111.json.InitRules where
  | Iso19111
  | Proj4
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.json.InitRules.toIdx : Gen.iso19111.json.InitRules → Int
  | .Iso19111 => 0
  | .Proj4 => 1

@[nospecialize] def Gen.iso19111.json.UNRECOGNIZED_USER_INPUT {α : Type} [Num α] : String :=
  "unrecognized format / unknown name"

@[nospecialize] def Gen.iso19111.json.rounded_epoch_in_decimal_year {α : Type} [Num α] (year : α) : α :=
  (let scaled := year * (1000.0 : α); let nearest := Num.round scaled; if (Num.abs (scaled - nearest)) ≤ (1.0e-3 : α) then (nearest / (1000.0 : α)) else year)

@[nospecialize] def Gen.iso19111.json.split_title {α : Type} [Num α] (text : String) : ((Option String) × String) := Id.run do
  let some start := Rs.find text (Rs.pStr "title=")
    | return (none, text)
  let value_start := start + (Rs.slen "title=")
  let rest := Rs.sliceStr text value_start (Rs.slen text)
  let length := match Rs.stripPrefix rest (Rs.pChar '"') with | some quoted => (Option.map (fun (end' : Int) => end' + (2 : Int)) (Rs.find quoted (Rs.pChar '"'))).getD (Rs.slen rest) | _ => (Rs.find rest (Rs.pStr " +")).getD (Rs.slen rest)
  let title := Rs.trimMatches (Rs.trim (Rs.sliceStr rest 0 length)) (Rs.pChar '"')
  let word_start := if (Rs.endsWith (Rs.sliceStr text 0 start) (Rs.pChar '+')) = true then (start - (1 : Int)) else start
  let remaining := (Rs.sliceStr text 0 word_start) ++ " " ++ (Rs.sliceStr rest length (Rs.slen rest))
  return (some title, remaining)

@[nospecialize] def Gen.iso19111.json.auto_from_urn {α : Type} [Num α] (text : String) : (Option String) := do
  let tokens := Rs.split text (Rs.pChar ':')
  let t'1 ← Rs.getO tokens (6 : Int)
  let code := t'1
  if ((((Int.ofNat tokens.size) ≤ (7 : Int)) ∨ (¬ (((Option.map (fun (token : String) => Rs.eqIgnoreCase token "urn") (Rs.getO tokens 0)).getD false) = true))) ∨ (((Option.map (fun (token : String) => decide (token ≠ "OGC")) (Rs.getO tokens (4 : Int))).getD true) = true)) ∨ (¬ (((Option.map (fun (prefix' : String) => Rs.eqIgnoreCase prefix' "AUTO") (Rs.getStr code 0 (4 : Int))).getD false) = true)) then
    return (← none)
  let t'2 ← Rs.find text (Rs.pStr ":AUTO")
  let marker := t'2
  let body := Rs.replace (Rs.sliceStr text (marker + (5 : Int)) (Rs.slen text)) (Rs.pChar ':') ","
  some ("AUTO:" ++ body)

@[nospecialize] def Gen.iso19111.json.finite_integer {α : Type} [Num α] (value : α) : (Option Int) := Id.run do
  if (¬ ((Num.isFinite value) = true)) ∨ (¬ Num.eq (value - Num.trunc value) (0.0 : α)) then
    return none
  return (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Num.fixed 0 value)).toOption

@[nospecialize] def Gen.iso19111.json.has_proj_step {α : Type} [Num α] (text : String) : Bool :=
  (Rs.words text).any (fun (word : String) => Rs.startsWith ((Rs.stripPrefix word (Rs.pChar '+')).getD word) (Rs.pStr "proj="))

@[nospecialize] def Gen.iso19111.json.optional_name {α : Type} [Num α] (object : (Gen.crs_text.Object α)) : String :=
  ((Gen.crs_text.Object.get (α := α) object "name").bind (Gen.crs_text.Value.as_str (α := α))).getD "unnamed"

@[nospecialize] def Gen.iso19111.json.same_token {α : Type} [Num α] (left : String) (right : String) : Bool :=
  (let fold := fun (text : String) => String.ofList (((Rs.chars text).filter (fun (ch : Char) => !(decide ((ch = ' ') ∨ (ch = '_') ∨ (ch = '-') ∨ (ch = '/'))))).flatMap (fun (ch : Char) => #[Rs.lowerU ch])).toList; decide ((fold left) = (fold right)))

@[nospecialize] def Gen.iso19111.json.OGC_CRS_URL_PREFIXES {α : Type} [Num α] : (Array String) :=
  #["https://www.opengis.net/def/crs", "http://www.opengis.net/def/crs", "https://opengis.net/def/crs", "http://opengis.net/def/crs", "www.opengis.net/def/crs"]

@[nospecialize] def Gen.iso19111.json.is_ogc_crs_url {α : Type} [Num α] (text : String) : Bool :=
  (Gen.iso19111.json.OGC_CRS_URL_PREFIXES (α := α) : (Array String)).any (fun (prefix' : String) => Rs.startsWith text (Rs.pStr prefix'))

@[nospecialize] def Gen.iso19111.json.is_proj_string_text {α : Type} [Num α] (text : String) : Bool :=
  (let bare := (Rs.stripPrefix text (Rs.pChar '+')).getD text; ((((((Rs.startsWith bare (Rs.pStr "proj=")) || (Rs.startsWith bare (Rs.pStr "init="))) || (Rs.startsWith bare (Rs.pStr "title="))) || (Rs.contains text (Rs.pStr " +proj="))) || (Rs.contains text (Rs.pStr " proj="))) || (Rs.contains text (Rs.pStr " +init="))) || (Rs.contains text (Rs.pStr " init=")))

@[nospecialize] def Gen.iso19111.json.opens_as_wkt {α : Type} [Num α] (text : String) : Bool :=
  (let keyword := Int.ofNat (Rs.takeWhileA (fun (byte : Int) => (Rs.isAlnum byte) || (decide (byte = (95 : Int)))) (Rs.bytes text)).size; (decide (keyword > (0 : Int))) && (Rs.startsWith (Rs.trimStart (Rs.sliceStr text keyword (Rs.slen text))) (Rs.pChar '[')))

inductive Gen.iso19111.json.JsonLines where
  | Multi
  | Single
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.json.JsonLines.toIdx : Gen.iso19111.json.JsonLines → Int
  | .Multi => 0
  | .Single => 1

structure Gen.iso19111.json.JsonFormat where
  lines : Gen.iso19111.json.JsonLines
  indent_width : Int
  schema : String
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.json.SCHEMA {α : Type} [Num α] : String :=
  "https://proj.org/schemas/v0.7/projjson.schema.json"

@[nospecialize] def Gen.iso19111.json.JsonFormat.default' {α : Type} [Num α] : Gen.iso19111.json.JsonFormat :=
  ({ lines := Gen.iso19111.json.JsonLines.Multi, indent_width := (2 : Int), schema := (Gen.iso19111.json.SCHEMA (α := α) : String) } : Gen.iso19111.json.JsonFormat)

@[nospecialize] def Gen.iso19111.json.JsonFormat.with_lines {α : Type} [Num α] (lines : Gen.iso19111.json.JsonLines) : Gen.iso19111.json.JsonFormat :=
  ({ (Gen.iso19111.json.JsonFormat.default' (α := α)) with lines := lines } : Gen.iso19111.json.JsonFormat)

inductive Gen.iso19111.json.Ident where
  | Has
  | Lacks
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.json.Ident.toIdx : Gen.iso19111.json.Ident → Int
  | .Has => 0
  | .Lacks => 1

inductive Gen.iso19111.json.Chain where
  | Clear
  | Has
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.json.Chain.toIdx : Gen.iso19111.json.Chain → Int
  | .Clear => 0
  | .Has => 1

structure Gen.iso19111.json.Place where
  top : Bool
  id_out : Bool
  chain : Gen.iso19111.json.Chain
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.json.chain_of {α : Type} [Num α] (ident : Gen.iso19111.json.Ident) : Gen.iso19111.json.Chain :=
  if ident = Gen.iso19111.json.Ident.Has then Gen.iso19111.json.Chain.Has else Gen.iso19111.json.Chain.Clear

@[nospecialize] def Gen.iso19111.json.Place.top' {α : Type} [Num α] (ident : Gen.iso19111.json.Ident) : Gen.iso19111.json.Place :=
  ({ top := true, id_out := true, chain := (Gen.iso19111.json.chain_of (α := α)) ident } : Gen.iso19111.json.Place)

structure Gen.iso19111.json.Frame where
  has_child : Bool
  expect_value : Bool
deriving Inhabited, Repr, DecidableEq

structure Gen.iso19111.json.Writer where
  out : String
  indent : Int
  indent_width : Int
  pretty : Bool
  stack : (Array Gen.iso19111.json.Frame)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.iso19111.json.Writer.newline {α : Type} [Num α] (self : Gen.iso19111.json.Writer) : Gen.iso19111.json.Writer := Id.run do
  let mut self := self
  if ¬ (self.pretty = true) then
    return self
  self := ({ self with out := self.out.push '\n' } : Gen.iso19111.json.Writer)
  self := ({ self with out := self.out ++ String.ofList (Array.replicate (Int.toNat (self.indent * self.indent_width)) ' ').toList } : Gen.iso19111.json.Writer)
  return self

@[nospecialize] def Gen.iso19111.json.Writer.end_container {α : Type} [Num α] (self : Gen.iso19111.json.Writer) : Gen.iso19111.json.Writer := Id.run do
  let mut self := self
  let t'1 := self.stack.back?
  self := ({ self with stack := self.stack.pop } : Gen.iso19111.json.Writer)
  let has_child := (Option.map (fun (frame : Gen.iso19111.json.Frame) => frame.has_child) t'1).getD false
  self := ({ self with indent := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (self.indent - (1 : Int))) } : Gen.iso19111.json.Writer)
  if has_child = true then
    let t'3 := Gen.iso19111.json.Writer.newline (α := α) self
    self := t'3
  return self

@[nospecialize] def Gen.iso19111.json.Writer.end_object {α : Type} [Num α] (self : Gen.iso19111.json.Writer) : Gen.iso19111.json.Writer := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.json.Writer.end_container (α := α) self
  self := t'2
  self := ({ self with out := self.out.push '}' } : Gen.iso19111.json.Writer)
  return self

@[nospecialize] def Gen.iso19111.json.Writer.finish {α : Type} [Num α] (self : Gen.iso19111.json.Writer) : String :=
  self.out

@[nospecialize] def Gen.iso19111.json.Writer.separator {α : Type} [Num α] (self : Gen.iso19111.json.Writer) : Gen.iso19111.json.Writer := Id.run do
  let mut self := self
  let needs_comma := (Option.map (fun (frame : Gen.iso19111.json.Frame) => frame.has_child) (self.stack.back?)).getD false
  let t'2 := Int.ofNat self.stack.size - 1
  if 0 ≤ t'2 ∧ t'2 < Int.ofNat self.stack.size then
    let t'5 := t'2
    self := ({ self with stack := Rs.setIdx self.stack t'5 ({ (Rs.idx self.stack t'5) with has_child := true } : Gen.iso19111.json.Frame) } : Gen.iso19111.json.Writer)
    self := ({ self with stack := Rs.setIdx self.stack t'5 ({ (Rs.idx self.stack t'5) with expect_value := false } : Gen.iso19111.json.Frame) } : Gen.iso19111.json.Writer)
  if needs_comma = true then
    self := ({ self with out := self.out.push ',' } : Gen.iso19111.json.Writer)
  let t'7 := Gen.iso19111.json.Writer.newline (α := α) self
  self := t'7
  return self

@[nospecialize] def Gen.iso19111.json.Writer.string_raw {α : Type} [Num α] (self : Gen.iso19111.json.Writer) (text : String) : Gen.iso19111.json.Writer := Id.run do
  let mut self := self
  self := ({ self with out := self.out.push '"' } : Gen.iso19111.json.Writer)
  for ch in Rs.chars text do
    let t'1 := ch
    match t'1 with
    | '"' =>
      self := ({ self with out := self.out ++ "\\\"" } : Gen.iso19111.json.Writer)
    | '\\' =>
      self := ({ self with out := self.out ++ "\\\\" } : Gen.iso19111.json.Writer)
    | '\x08' =>
      self := ({ self with out := self.out ++ "\\b" } : Gen.iso19111.json.Writer)
    | '\x0c' =>
      self := ({ self with out := self.out ++ "\\f" } : Gen.iso19111.json.Writer)
    | '\n' =>
      self := ({ self with out := self.out ++ "\\n" } : Gen.iso19111.json.Writer)
    | '\r' =>
      self := ({ self with out := self.out ++ "\\r" } : Gen.iso19111.json.Writer)
    | '\t' =>
      self := ({ self with out := self.out ++ "\\t" } : Gen.iso19111.json.Writer)
    | _ =>
      let control := t'1
      if (control < ' ') then
        self := ({ self with out := self.out ++ ("\\u" ++ (Rs.padLeft 4 '0' (String.ofList ((Nat.toDigits 16 (Int.toNat (Rs.cp control))).map Char.toUpper)))) } : Gen.iso19111.json.Writer)
      else
        match t'1 with
        | other =>
          self := ({ self with out := self.out.push other } : Gen.iso19111.json.Writer)
  self := ({ self with out := self.out.push '"' } : Gen.iso19111.json.Writer)
  return self

@[nospecialize] def Gen.iso19111.json.Writer.key {α : Type} [Num α] (self : Gen.iso19111.json.Writer) (name : String) : Gen.iso19111.json.Writer := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.json.Writer.separator (α := α) self
  self := t'2
  let t'4 := Gen.iso19111.json.Writer.string_raw (α := α) self name
  self := t'4
  self := ({ self with out := self.out ++ (if self.pretty = true then ": " else ":") } : Gen.iso19111.json.Writer)
  let t'6 := Int.ofNat self.stack.size - 1
  if 0 ≤ t'6 ∧ t'6 < Int.ofNat self.stack.size then
    let t'9 := t'6
    self := ({ self with stack := Rs.setIdx self.stack t'9 ({ (Rs.idx self.stack t'9) with expect_value := true } : Gen.iso19111.json.Frame) } : Gen.iso19111.json.Writer)
  return self

@[nospecialize] def Gen.iso19111.json.Writer.new {α : Type} [Num α] (format : Gen.iso19111.json.JsonFormat) : Gen.iso19111.json.Writer :=
  ({ out := "", indent := (0 : Int), indent_width := format.indent_width, pretty := decide (format.lines = Gen.iso19111.json.JsonLines.Multi), stack := #[] } : Gen.iso19111.json.Writer)

@[nospecialize] def Gen.iso19111.json.Writer.before_value {α : Type} [Num α] (self : Gen.iso19111.json.Writer) : Gen.iso19111.json.Writer := Id.run do
  let mut self := self
  if ((Option.map (fun (frame : Gen.iso19111.json.Frame) => frame.expect_value) (self.stack.back?)).getD false) = true then
    let t'2 := Int.ofNat self.stack.size - 1
    if 0 ≤ t'2 ∧ t'2 < Int.ofNat self.stack.size then
      let t'5 := t'2
      self := ({ self with stack := Rs.setIdx self.stack t'5 ({ (Rs.idx self.stack t'5) with expect_value := false } : Gen.iso19111.json.Frame) } : Gen.iso19111.json.Writer)
    return self
  if ¬ (self.stack.isEmpty = true) then
    let t'7 := Gen.iso19111.json.Writer.separator (α := α) self
    self := t'7
  return self

@[nospecialize] def Gen.iso19111.json.Writer.start_object {α : Type} [Num α] (self : Gen.iso19111.json.Writer) : Gen.iso19111.json.Writer := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.json.Writer.before_value (α := α) self
  self := t'2
  self := ({ self with out := self.out.push '{' } : Gen.iso19111.json.Writer)
  self := ({ self with indent := self.indent + (1 : Int) } : Gen.iso19111.json.Writer)
  self := ({ self with stack := self.stack.push ({ has_child := false, expect_value := false } : Gen.iso19111.json.Frame) } : Gen.iso19111.json.Writer)
  return self

@[nospecialize] def Gen.iso19111.json.Writer.string {α : Type} [Num α] (self : Gen.iso19111.json.Writer) (text : String) : Gen.iso19111.json.Writer := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.json.Writer.before_value (α := α) self
  self := t'2
  let t'4 := Gen.iso19111.json.Writer.string_raw (α := α) self text
  self := t'4
  return self

inductive Gen.iso19111.json.Allow where
  | Asked
  | Plain
deriving Inhabited, Repr, DecidableEq
def Gen.iso19111.json.Allow.toIdx : Gen.iso19111.json.Allow → Int
  | .Asked => 0
  | .Plain => 1

@[nospecialize] def Gen.iso19111.json.Place.inside {α : Type} [Num α] (parent : Gen.iso19111.json.Chain) (ident : Gen.iso19111.json.Ident) (allow : Gen.iso19111.json.Allow) : Gen.iso19111.json.Place :=
  ({ top := false, id_out := (decide (allow = Gen.iso19111.json.Allow.Asked)) || (decide (parent = Gen.iso19111.json.Chain.Clear)), chain := if parent = Gen.iso19111.json.Chain.Has then Gen.iso19111.json.Chain.Has else ((Gen.iso19111.json.chain_of (α := α)) ident) } : Gen.iso19111.json.Place)

@[nospecialize] def Gen.iso19111.json.Writer.end_array {α : Type} [Num α] (self : Gen.iso19111.json.Writer) : Gen.iso19111.json.Writer := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.json.Writer.end_container (α := α) self
  self := t'2
  self := ({ self with out := self.out.push ']' } : Gen.iso19111.json.Writer)
  return self

@[nospecialize] def Gen.iso19111.json.Writer.start_array {α : Type} [Num α] (self : Gen.iso19111.json.Writer) : Gen.iso19111.json.Writer := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.json.Writer.before_value (α := α) self
  self := t'2
  self := ({ self with out := self.out.push '[' } : Gen.iso19111.json.Writer)
  self := ({ self with indent := self.indent + (1 : Int) } : Gen.iso19111.json.Writer)
  self := ({ self with stack := self.stack.push ({ has_child := false, expect_value := false } : Gen.iso19111.json.Frame) } : Gen.iso19111.json.Writer)
  return self

@[nospecialize] def Gen.iso19111.json.Writer.raw_token {α : Type} [Num α] (self : Gen.iso19111.json.Writer) (text : String) : Gen.iso19111.json.Writer := Id.run do
  let mut self := self
  let t'2 := Gen.iso19111.json.Writer.before_value (α := α) self
  self := t'2
  self := ({ self with out := self.out ++ text } : Gen.iso19111.json.Writer)
  return self

@[nospecialize] def Gen.iso19111.json.is_integer_token {α : Type} [Num α] (text : String) : Bool :=
  ((!text.isEmpty) && ((Rs.chars text).all (fun (ch : Char) => Rs.isDigit (Rs.cp ch)))) && ((decide (text = "0")) || (!(Rs.startsWith text (Rs.pChar '0'))))

@[nospecialize] def Gen.iso19111.json.is_number_token {α : Type} [Num α] (text : String) : Bool :=
  (let text'1 := (Rs.stripPrefix text (Rs.pChar '-')).getD text; match Rs.splitOnce text'1 (Rs.pChar '.') with | some (whole, fraction) => (((Gen.iso19111.json.is_integer_token (α := α)) whole) && (!fraction.isEmpty)) && ((Rs.chars fraction).all (fun (ch : Char) => Rs.isDigit (Rs.cp ch))) | none => (Gen.iso19111.json.is_integer_token (α := α)) text'1)

@[nospecialize] def Gen.iso19111.json.write_code {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (code : String) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  if ((Gen.iso19111.json.is_integer_token (α := α)) code) = true then
    let t'2 := Gen.iso19111.json.Writer.raw_token (α := α) writer code
    writer := t'2
  else
    let t'4 := Gen.iso19111.json.Writer.string (α := α) writer code
    writer := t'4
  return writer

@[nospecialize] def Gen.iso19111.json.write_id_code {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (code_space : String) (code : String) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "id"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'4
  let t'6 := Gen.iso19111.json.Writer.key (α := α) writer "authority"
  writer := t'6
  let t'8 := Gen.iso19111.json.Writer.string (α := α) writer code_space
  writer := t'8
  let t'10 := Gen.iso19111.json.Writer.key (α := α) writer "code"
  writer := t'10
  let t'12 := Gen.iso19111.json.write_code (α := α) writer code
  writer := t'12
  let t'14 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'14
  return writer

@[nospecialize] def Gen.iso19111.json.write_name {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (name : String) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "name"
  writer := t'2
  if name.isEmpty = true then
    let t'4 := Gen.iso19111.json.Writer.string (α := α) writer "unnamed"
    writer := t'4
  else
    let t'6 := Gen.iso19111.json.Writer.string (α := α) writer name
    writer := t'6
  return writer

@[nospecialize] def Gen.iso19111.json.code_ident {α : Type} [Num α] (code_space : String) : Gen.iso19111.json.Ident :=
  if code_space.isEmpty = true then Gen.iso19111.json.Ident.Lacks else Gen.iso19111.json.Ident.Has

@[nospecialize] def Gen.iso19111.json.write_temporal_extent {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (start : (Option String)) (end' : (Option String)) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  if (start.isNone = true) ∧ (end'.isNone = true) then
    return writer
  let t'2 := Gen.iso19111.json.Writer.key (α := α) writer "temporal_extent"
  writer := t'2
  let t'4 := Gen.iso19111.json.Writer.start_object (α := α) writer
  writer := t'4
  match start with
  | some start'5 =>
    let t'8 := Gen.iso19111.json.Writer.key (α := α) writer "start"
    writer := t'8
    let t'10 := Gen.iso19111.json.Writer.string (α := α) writer start'5
    writer := t'10
  | _ =>
    pure ()
  match end' with
  | some end''12 =>
    let t'15 := Gen.iso19111.json.Writer.key (α := α) writer "end"
    writer := t'15
    let t'17 := Gen.iso19111.json.Writer.string (α := α) writer end''12
    writer := t'17
  | _ =>
    pure ()
  let t'20 := Gen.iso19111.json.Writer.end_object (α := α) writer
  writer := t'20
  return writer

@[nospecialize] def Gen.iso19111.json.write_deformation_models {α : Type} [Num α] (writer : Gen.iso19111.json.Writer) (model : (Option String)) : Gen.iso19111.json.Writer := Id.run do
  let mut writer := writer
  match model with
  | some model'1 =>
    let t'4 := Gen.iso19111.json.Writer.key (α := α) writer "deformation_models"
    writer := t'4
    let t'6 := Gen.iso19111.json.Writer.start_array (α := α) writer
    writer := t'6
    let t'8 := Gen.iso19111.json.Writer.start_object (α := α) writer
    writer := t'8
    let t'10 := Gen.iso19111.json.Writer.key (α := α) writer "name"
    writer := t'10
    let t'12 := Gen.iso19111.json.Writer.string (α := α) writer model'1
    writer := t'12
    let t'14 := Gen.iso19111.json.Writer.end_object (α := α) writer
    writer := t'14
    let t'16 := Gen.iso19111.json.Writer.end_array (α := α) writer
    writer := t'16
  | _ =>
    pure ()
  return writer

@[nospecialize] def Gen.iso19111.json.JsonFormat.with_indent_width {α : Type} [Num α] (self : Gen.iso19111.json.JsonFormat) (width : Int) : Gen.iso19111.json.JsonFormat := Id.run do
  let mut self := self
  self := ({ self with indent_width := width } : Gen.iso19111.json.JsonFormat)
  return self

@[nospecialize] def Gen.iso19111.json.JsonFormat.with_schema {α : Type} [Num α] (self : Gen.iso19111.json.JsonFormat) (schema : String) : Gen.iso19111.json.JsonFormat := Id.run do
  let mut self := self
  self := ({ self with schema := schema } : Gen.iso19111.json.JsonFormat)
  return self

end ProjModel

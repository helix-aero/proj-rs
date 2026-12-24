-- Written by formal/extract from src/iso19111/json.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.iso19111.buildop

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.json

inductive Allow where
  | Asked
  | Plain
deriving Inhabited, Repr, DecidableEq
def Allow.toIdx : Allow → Int
  | .Asked => 0
  | .Plain => 1

inductive Chain where
  | Clear
  | Has
deriving Inhabited, Repr, DecidableEq
def Chain.toIdx : Chain → Int
  | .Clear => 0
  | .Has => 1

structure Frame where
  has_child : Bool
  expect_value : Bool
deriving Inhabited, Repr, DecidableEq

inductive Ident where
  | Has
  | Lacks
deriving Inhabited, Repr, DecidableEq
def Ident.toIdx : Ident → Int
  | .Has => 0
  | .Lacks => 1

inductive InitRules where
  | Iso19111
  | Proj4
deriving Inhabited, Repr, DecidableEq
def InitRules.toIdx : InitRules → Int
  | .Iso19111 => 0
  | .Proj4 => 1

inductive JsonLines where
  | Multi
  | Single
deriving Inhabited, Repr, DecidableEq
def JsonLines.toIdx : JsonLines → Int
  | .Multi => 0
  | .Single => 1

structure JsonFormat where
  lines : Gen.iso19111.json.JsonLines
  indent_width : Int
  schema : String
deriving Inhabited, Repr, DecidableEq

def SCHEMA {α : Type} [Num α] : String :=
  "https://proj.org/schemas/v0.7/projjson.schema.json"

def JsonFormat.default' {α : Type} [Num α] : Gen.iso19111.json.JsonFormat :=
  ({ lines := Gen.iso19111.json.JsonLines.Multi, indent_width := (2 : Int), schema := (Gen.iso19111.json.SCHEMA (α := α) : String) } : Gen.iso19111.json.JsonFormat)

def JsonFormat.with_indent_width {α : Type} [Num α] (self : Gen.iso19111.json.JsonFormat) (width : Int) : Gen.iso19111.json.JsonFormat := Id.run do
  let mut self := self
  self := ({ self with indent_width := width } : Gen.iso19111.json.JsonFormat)
  return self

def JsonFormat.with_lines {α : Type} [Num α] (lines : Gen.iso19111.json.JsonLines) : Gen.iso19111.json.JsonFormat :=
  ({ (Gen.iso19111.json.JsonFormat.default' (α := α)) with lines := lines } : Gen.iso19111.json.JsonFormat)

def OGC_CRS_URL_PREFIXES {α : Type} [Num α] : (Array String) :=
  #["https://www.opengis.net/def/crs", "http://www.opengis.net/def/crs", "https://opengis.net/def/crs", "http://opengis.net/def/crs", "www.opengis.net/def/crs"]

structure Place where
  top : Bool
  id_out : Bool
  chain : Gen.iso19111.json.Chain
deriving Inhabited, Repr, DecidableEq

def chain_of {α : Type} [Num α] (ident : Gen.iso19111.json.Ident) : Gen.iso19111.json.Chain :=
  if ident = Gen.iso19111.json.Ident.Has then Gen.iso19111.json.Chain.Has else Gen.iso19111.json.Chain.Clear

def Place.inside {α : Type} [Num α] (parent : Gen.iso19111.json.Chain) (ident : Gen.iso19111.json.Ident) (allow : Gen.iso19111.json.Allow) : Gen.iso19111.json.Place :=
  ({ top := false, id_out := (decide (allow = Gen.iso19111.json.Allow.Asked)) || (decide (parent = Gen.iso19111.json.Chain.Clear)), chain := if parent = Gen.iso19111.json.Chain.Has then Gen.iso19111.json.Chain.Has else ((Gen.iso19111.json.chain_of (α := α)) ident) } : Gen.iso19111.json.Place)

def Place.top' {α : Type} [Num α] (ident : Gen.iso19111.json.Ident) : Gen.iso19111.json.Place :=
  ({ top := true, id_out := true, chain := (Gen.iso19111.json.chain_of (α := α)) ident } : Gen.iso19111.json.Place)

structure PlainDatum where
  type_name : (Option String)
  name : String
  calendar : (Option String)
  origin : (Option String)
  anchor : (Option String)
  identifiers : (Array Gen.iso19111.model.Identifier)
deriving Inhabited, Repr, DecidableEq

structure SystemParts (α : Type) where
  subtype : String
  axes : (Array (Gen.iso19111.model.Axis α))
  identifiers : (Array Gen.iso19111.model.Identifier)
deriving Inhabited

def UNRECOGNIZED_USER_INPUT {α : Type} [Num α] : String :=
  "unrecognized format / unknown name"

structure Writer where
  out : String
  indent : Int
  indent_width : Int
  pretty : Bool
  stack : (Array Gen.iso19111.json.Frame)
deriving Inhabited, Repr, DecidableEq

def Writer.finish {α : Type} [Num α] (self : Gen.iso19111.json.Writer) : String :=
  self.out

def Writer.new {α : Type} [Num α] (format : Gen.iso19111.json.JsonFormat) : Gen.iso19111.json.Writer :=
  ({ out := "", indent := (0 : Int), indent_width := format.indent_width, pretty := decide (format.lines = Gen.iso19111.json.JsonLines.Multi), stack := #[] } : Gen.iso19111.json.Writer)

def Writer.string_raw {α : Type} [Num α] (self : Gen.iso19111.json.Writer) (text : String) : Gen.iso19111.json.Writer := Id.run do
  let mut self := self
  self := ({ self with out := self.out.push '"' } : Gen.iso19111.json.Writer)
  for ch in Rs.chars text do
    match ch with
    | '"' =>
      self := ({ self with out := self.out ++ "\\\"" } : Gen.iso19111.json.Writer)
    | '\\' =>
      self := ({ self with out := self.out ++ "\\\\" } : Gen.iso19111.json.Writer)
    | '\n' =>
      self := ({ self with out := self.out ++ "\\n" } : Gen.iso19111.json.Writer)
    | other =>
      self := ({ self with out := self.out.push other } : Gen.iso19111.json.Writer)
  self := ({ self with out := self.out.push '"' } : Gen.iso19111.json.Writer)
  return self

def auto_from_urn {α : Type} [Num α] (text : String) : (Option String) := do
  let tokens := Rs.split text (Rs.pChar ':')
  let t'1 ← Rs.getO tokens (6 : Int)
  let code := t'1
  if ((((Int.ofNat tokens.size) ≤ (7 : Int)) ∨ (¬ (((Option.map (fun (token : String) => Rs.eqIgnoreCase token "urn") (Rs.getO tokens 0)).getD false) = true))) ∨ (((Option.map (fun (token : String) => decide (token ≠ "OGC")) (Rs.getO tokens (4 : Int))).getD true) = true)) ∨ (¬ (((Option.map (fun (prefix' : String) => Rs.eqIgnoreCase prefix' "AUTO") (Rs.getStr code 0 (4 : Int))).getD false) = true)) then
    return (← none)
  let t'2 ← Rs.find text (Rs.pStr ":AUTO")
  let marker := t'2
  let body := (Rs.replace (Rs.sliceStr text (marker + (5 : Int)) (Rs.slen text)) (Rs.pChar ':') ",")
  some ("AUTO:" ++ body)

def invalid {α : Type} [Num α] (text : String) : Gen.iso19111.model.FactoryError :=
  Gen.iso19111.model.FactoryError.Invalid text

def wms_invalid {α : Type} [Num α] : Gen.iso19111.model.FactoryError :=
  (Gen.iso19111.json.invalid (α := α)) "invalid WMS AUTO CRS definition"

def auto_unit {α : Type} [Num α] (code : Int) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.UnitOfMeasure α)) :=
  match code with | 9001 => .ok (Gen.iso19111.model.UnitOfMeasure.metre (α := α)) | 9002 => .ok (Gen.iso19111.model.UnitOfMeasure.foot (α := α)) | 9003 => .ok ({ name := "US survey foot", factor := (1200.0 : α) / (3937.0 : α), kind := Gen.iso19111.model.UnitKind.Linear, code_space := "EPSG", code := "9003" } : (Gen.iso19111.model.UnitOfMeasure α)) | _ => .error (Gen.iso19111.json.wms_invalid (α := α))

def code_ident {α : Type} [Num α] (code_space : String) : Gen.iso19111.json.Ident :=
  if code_space.isEmpty = true then Gen.iso19111.json.Ident.Lacks else Gen.iso19111.json.Ident.Has

def has_proj_step {α : Type} [Num α] (text : String) : Bool :=
  (Rs.words text).any (fun (word : String) => Rs.startsWith ((Rs.stripPrefix word (Rs.pChar '+')).getD word) (Rs.pStr "proj="))

def ident {α : Type} [Num α] (identifiers : (Array Gen.iso19111.model.Identifier)) : Gen.iso19111.json.Ident :=
  if identifiers.isEmpty = true then Gen.iso19111.json.Ident.Lacks else Gen.iso19111.json.Ident.Has

def is_integer_token {α : Type} [Num α] (text : String) : Bool :=
  (!text.isEmpty) && ((Rs.chars text).all (fun (ch : Char) => Rs.isDigit (Rs.cp ch)))

def is_ogc_crs_url {α : Type} [Num α] (text : String) : Bool :=
  (Gen.iso19111.json.OGC_CRS_URL_PREFIXES (α := α) : (Array String)).any (fun (prefix' : String) => Rs.startsWith text (Rs.pStr prefix'))

def is_proj_string_text {α : Type} [Num α] (text : String) : Bool :=
  (let bare := (Rs.stripPrefix text (Rs.pChar '+')).getD text; ((((((Rs.startsWith bare (Rs.pStr "proj=")) || (Rs.startsWith bare (Rs.pStr "init="))) || (Rs.startsWith bare (Rs.pStr "title="))) || (Rs.contains text (Rs.pStr " +proj="))) || (Rs.contains text (Rs.pStr " proj="))) || (Rs.contains text (Rs.pStr " +init="))) || (Rs.contains text (Rs.pStr " init=")))

def named_unit {α : Type} [Num α] (name : String) (factor : (Option α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.UnitOfMeasure α)) := do
  if (Rs.eqIgnoreCase name "degree") = true then
    return Gen.iso19111.model.UnitOfMeasure.degree (α := α)
  if ((Rs.eqIgnoreCase name "metre") = true) ∨ ((Rs.eqIgnoreCase name "meter") = true) then
    return Gen.iso19111.model.UnitOfMeasure.metre (α := α)
  if (Rs.eqIgnoreCase name "unity") = true then
    return Gen.iso19111.model.UnitOfMeasure.unity (α := α)
  return (Gen.iso19111.model.UnitOfMeasure.new (α := α)) name (factor.getD (1.0 : α)) Gen.iso19111.model.UnitKind.Unknown

def one_axis {α : Type} [Num α] (axes : (Array (Gen.iso19111.model.Axis α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Axis α)) := do
  let mut axes := axes
  if (Int.ofNat axes.size) = (1 : Int) then
    let t'1 := (0 : Int)
    let t'2 := Rs.idx axes t'1
    axes := axes.eraseIdxIfInBounds t'1.toNat
    return t'2
  throw ((Gen.iso19111.json.invalid (α := α)) "this coordinate system has one axis")

def opens_as_wkt {α : Type} [Num α] (text : String) : Bool :=
  (let keyword := Int.ofNat (Rs.takeWhileA (fun (byte : Int) => (Rs.isAlnum byte) || (decide (byte = (95 : Int)))) (Rs.bytes text)).size; (decide (keyword > (0 : Int))) && (Rs.startsWith (Rs.trimStart (Rs.sliceStr text keyword (Rs.slen text))) (Rs.pChar '[')))

def rounded_epoch_in_decimal_year {α : Type} [Num α] (year : α) : α :=
  (let scaled := year * (1000.0 : α); let nearest := Num.round scaled; if (Num.abs (scaled - nearest)) ≤ (1.0e-3 : α) then (nearest / (1000.0 : α)) else year)

def split_title {α : Type} [Num α] (text : String) : ((Option String) × String) := Id.run do
  let .some start := Rs.find text (Rs.pStr "title=")
    | return (none, text)
  let value_start := start + (Rs.slen "title=")
  let rest := Rs.sliceStr text value_start (Rs.slen text)
  let mut t'1 : Int := default
  match Rs.stripPrefix rest (Rs.pChar '"') with
  | .some quoted =>
    t'1 := (Option.map (fun (end' : Int) => end' + (2 : Int)) (Rs.find quoted (Rs.pChar '"'))).getD (Rs.slen rest)
  | _ =>
    t'1 := (Rs.find rest (Rs.pStr " +")).getD (Rs.slen rest)
  let length := t'1
  let title := Rs.trimMatches (Rs.trim (Rs.sliceStr rest 0 length)) (Rs.pChar '"')
  let word_start := if (Rs.endsWith (Rs.sliceStr text 0 start) (Rs.pChar '+')) = true then (start - (1 : Int)) else start
  let remaining := (Rs.sliceStr text 0 word_start) ++ " " ++ (Rs.sliceStr rest length (Rs.slen rest))
  return (some title, remaining)

def unit_kind_name {α : Type} [Num α] (type_name : String) : Gen.iso19111.model.UnitKind :=
  match type_name with | "LinearUnit" => Gen.iso19111.model.UnitKind.Linear | "AngularUnit" => Gen.iso19111.model.UnitKind.Angular | "ScaleUnit" => Gen.iso19111.model.UnitKind.Scale | "TimeUnit" => Gen.iso19111.model.UnitKind.Time | "ParametricUnit" => Gen.iso19111.model.UnitKind.Parametric | _ => Gen.iso19111.model.UnitKind.Unknown

def wrong_type {α : Type} [Num α] (key : String) (expected : String) : Gen.iso19111.model.FactoryError :=
  (Gen.iso19111.json.invalid (α := α)) ("The value of \"" ++ key ++ "\" should be a " ++ expected)

end Gen.iso19111.json

end ProjModel

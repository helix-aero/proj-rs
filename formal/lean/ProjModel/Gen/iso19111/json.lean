-- Written by formal/extract from src/iso19111/json.rs. Do not edit.
import ProjModel.Base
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

def code_ident {α : Type} [Num α] (code_space : String) : Gen.iso19111.json.Ident :=
  if (code_space.isEmpty) = true then Gen.iso19111.json.Ident.Lacks else Gen.iso19111.json.Ident.Has

def ident {α : Type} [Num α] (identifiers : (Array Gen.iso19111.model.Identifier)) : Gen.iso19111.json.Ident :=
  if identifiers.isEmpty = true then Gen.iso19111.json.Ident.Lacks else Gen.iso19111.json.Ident.Has

def is_ogc_crs_url {α : Type} [Num α] (text : String) : Bool :=
  (Gen.iso19111.json.OGC_CRS_URL_PREFIXES (α := α) : (Array String)).any (fun (prefix' : String) => text.startsWith prefix')

def rounded_epoch_in_decimal_year {α : Type} [Num α] (year : α) : α :=
  (let scaled := year * (1000.0 : α); let nearest := Num.round scaled; if (Num.abs (scaled - nearest)) ≤ (1.0e-3 : α) then (nearest / (1000.0 : α)) else year)

def unit_kind_name {α : Type} [Num α] (type_name : String) : Gen.iso19111.model.UnitKind :=
  match type_name with | "LinearUnit" => Gen.iso19111.model.UnitKind.Linear | "AngularUnit" => Gen.iso19111.model.UnitKind.Angular | "ScaleUnit" => Gen.iso19111.model.UnitKind.Scale | "TimeUnit" => Gen.iso19111.model.UnitKind.Time | "ParametricUnit" => Gen.iso19111.model.UnitKind.Parametric | _ => Gen.iso19111.model.UnitKind.Unknown

end Gen.iso19111.json

end ProjModel

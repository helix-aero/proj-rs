-- Written by formal/extract from src/iso19111/wkt_grammar/mod.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.iso19111.wkt_grammar.Context where
  input : (Array Int)
  next : Int
  last_success : Int
deriving Inhabited, Repr, DecidableEq

def Gen.iso19111.wkt_grammar.Context.at' {α : Type} [Num α] (self : Gen.iso19111.wkt_grammar.Context) (index : Int) : Int :=
  (Rs.getO self.input index).getD (0 : Int)

def Gen.iso19111.wkt_grammar.Context.error {α : Type} [Num α] (self : Gen.iso19111.wkt_grammar.Context) (message : String) : (Array Int) := Id.run do
  let mut text := Rs.bytes ("Parsing error : " ++ message ++ ". Error occurred around:\n")
  let n := self.last_success
  let mut start := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (n - (40 : Int)))
  let mut around : (Array Int) := #[]
  let mut index := start
  for _ in [0:Rs.loopFuel] do
    if ¬ ((index < (n + (40 : Int))) ∧ (index < (Int.ofNat self.input.size))) then break
    let byte := Rs.idx self.input index
    if (byte = (13 : Int)) ∨ (byte = (10 : Int)) then
      if index > n then
        break
      around := #[]
      start := index + (1 : Int)
    else
      around := around.push byte
    index := index + (1 : Int)
  text := text ++ around
  text := text.push (10 : Int)
  text := Rs.slice text 0 ((Int.ofNat text.size) + (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (n - start)))) ++ Array.replicate (((Int.ofNat text.size) + (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (n - start)))).toNat - text.size) (32 : Int)
  text := text.push (94 : Int)
  return text

def Gen.iso19111.wkt_grammar.Context.starts_with_ignore_case {α : Type} [Num α] (self : Gen.iso19111.wkt_grammar.Context) (start : Int) (token : String) : Bool :=
  (Option.map (fun (bytes : (Array Int)) => decide (bytes.map Rs.lowerI = (Rs.bytes token).map Rs.lowerI)) (if start ≤ (start + (Rs.slen token)) ∧ (start + (Rs.slen token)) ≤ Int.ofNat self.input.size then some (Rs.slice self.input start (start + (Rs.slen token))) else none)).getD false

def Gen.iso19111.wkt_grammar.Context.keyword {α : Type} [Num α] (self : Gen.iso19111.wkt_grammar.Context) (start : Int) (keywords : (Array (String × Int))) : ((Option Int) × Gen.iso19111.wkt_grammar.Context) := Id.run do
  let mut self := self
  if ¬ ((Rs.isAlpha (Gen.iso19111.wkt_grammar.Context.at' (α := α) self start)) = true) then
    return (none, self)
  let some t'1 := keywords.find? (fun ((name, _) : (String × Int)) => (Gen.iso19111.wkt_grammar.Context.starts_with_ignore_case (α := α) self start name) && (!(Rs.isAlpha (Gen.iso19111.wkt_grammar.Context.at' (α := α) self (start + (Rs.slen name))))))
    | return (none, self)
  let (name, code) := t'1
  self := ({ self with next := start + (Rs.slen name) } : Gen.iso19111.wkt_grammar.Context)
  return (some code, self)

def Gen.iso19111.wkt_grammar.Context.new {α : Type} [Num α] (wkt : String) : Gen.iso19111.wkt_grammar.Context :=
  (let bytes := Rs.bytes wkt; let end' := ((bytes.findIdx? (fun (byte : Int) => decide (byte = (0 : Int)))).map Int.ofNat).getD (Int.ofNat bytes.size); ({ input := Rs.slice bytes (0 : Int) end', next := (0 : Int), last_success := (0 : Int) } : Gen.iso19111.wkt_grammar.Context))

inductive Gen.iso19111.wkt_grammar.Step where
  | Shift (f0 : Int)
  | Reduce (f0 : Int)
  | Default
deriving Inhabited, Repr, DecidableEq

structure Gen.iso19111.wkt_grammar.Tables where
  yyfinal : Int
  yylast : Int
  yyntokens : Int
  yyundeftok : Int
  yymaxutok : Int
  yypact_ninf : Int
  yytname : (Array String)
  yytranslate : (Array Int)
  yypact : (Array Int)
  yydefact : (Array Int)
  yypgoto : (Array Int)
  yydefgoto : (Array Int)
  yytable : (Array Int)
  yycheck : (Array Int)
  yyr1 : (Array Int)
  yyr2 : (Array Int)
deriving Inhabited, Repr, DecidableEq

def Gen.iso19111.wkt_grammar.cell {α : Type} [Num α] (table : (Array Int)) (index : Int) : Int :=
  (Option.map (fun (value : Int) => value) ((if 0 ≤ index ∧ index ≤ (2 ^ 64 - 1) then Except.ok index else Except.error ()).toOption.bind (fun (index'1 : Int) => Rs.getO table index'1))).getD (0 : Int)

def Gen.iso19111.wkt_grammar.Tables.action {α : Type} [Num α] (self : Gen.iso19111.wkt_grammar.Tables) (state : Int) (symbol : Int) : (Option Int) := Id.run do
  let base := (Gen.iso19111.wkt_grammar.cell (α := α)) self.yypact state
  if base = self.yypact_ninf then
    return none
  let index := base + symbol
  return if ((decide ((0 : Int) ≤ index) && decide (index ≤ self.yylast)) && (decide (((Gen.iso19111.wkt_grammar.cell (α := α)) self.yycheck index) = symbol))) then some ((Gen.iso19111.wkt_grammar.cell (α := α)) self.yytable index) else none

def Gen.iso19111.wkt_grammar.Tables.translate {α : Type} [Num α] (self : Gen.iso19111.wkt_grammar.Tables) (token : Int) : Int :=
  if (decide ((0 : Int) ≤ token) && decide (token ≤ self.yymaxutok)) = true then ((Gen.iso19111.wkt_grammar.cell (α := α)) self.yytranslate token) else self.yyundeftok

def Gen.iso19111.wkt_grammar.YYEMPTY {α : Type} [Num α] : Int :=
  (-2 : Int)

def Gen.iso19111.wkt_grammar.YYEOF {α : Type} [Num α] : Int :=
  (0 : Int)

def Gen.iso19111.wkt_grammar.YYERROR_VERBOSE_ARGS_MAXIMUM {α : Type} [Num α] : Int :=
  (5 : Int)

def Gen.iso19111.wkt_grammar.YYMAXDEPTH {α : Type} [Num α] : Int :=
  (10000 : Int)

def Gen.iso19111.wkt_grammar.YYTERROR {α : Type} [Num α] : Int :=
  (1 : Int)

def Gen.iso19111.wkt_grammar.tnamerr {α : Type} [Num α] (name : String) : String := Id.run do
  let .some rest := Rs.stripPrefix name (Rs.pChar '"')
    | return name
  let mut out : String := ""
  let mut chars := Rs.chars rest
  for _ in [0:Rs.loopFuel] do
    let t'1 := Rs.getO chars 0
    chars := Rs.slice chars 1 (Int.ofNat chars.size)
    let .some ch := t'1
      | break
    match ch with
    | '\'' | ',' =>
      return name
    | '\\' =>
      let t'2 := Rs.getO chars 0
      chars := Rs.slice chars 1 (Int.ofNat chars.size)
      if t'2 ≠ (some '\\') then
        return name
      out := out.push '\\'
    | '"' =>
      return out
    | other =>
      out := out.push other
  return name

end ProjModel

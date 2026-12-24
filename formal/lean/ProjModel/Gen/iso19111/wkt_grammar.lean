-- Written by formal/extract from src/iso19111/wkt_grammar/mod.rs. Do not edit.
import ProjModel.Base

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.wkt_grammar

structure Context where
  input : (Array Int)
  next : Int
  last_success : Int
deriving Inhabited, Repr, DecidableEq

def Context.at' {α : Type} [Num α] (self : Gen.iso19111.wkt_grammar.Context) (index : Int) : Int :=
  (self.input[Int.toNat index]?).getD (0 : Int)

inductive Step where
  | Shift (f0 : Int)
  | Reduce (f0 : Int)
  | Default
deriving Inhabited, Repr, DecidableEq

structure Tables where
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

def cell {α : Type} [Num α] (table : (Array Int)) (index : Int) : Int :=
  (Option.map (fun (value : Int) => value) ((if 0 ≤ index ∧ index ≤ (2 ^ 64 - 1) then Except.ok index else Except.error ()).toOption.bind (fun (index : Int) => table[Int.toNat index]?))).getD (0 : Int)

def Tables.action {α : Type} [Num α] (self : Gen.iso19111.wkt_grammar.Tables) (state : Int) (symbol : Int) : (Option Int) := Id.run do
  let base := (Gen.iso19111.wkt_grammar.cell (α := α)) self.yypact state
  if base = self.yypact_ninf then
    return none
  let index := base + symbol
  return if (((Rs.rangeI (0 : Int) (self.yylast + 1)).contains index) && (decide (((Gen.iso19111.wkt_grammar.cell (α := α)) self.yycheck index) = symbol))) then some ((Gen.iso19111.wkt_grammar.cell (α := α)) self.yytable index) else none

def Tables.translate {α : Type} [Num α] (self : Gen.iso19111.wkt_grammar.Tables) (token : Int) : Int :=
  if ((Rs.rangeI (0 : Int) (self.yymaxutok + 1)).contains token) = true then ((Gen.iso19111.wkt_grammar.cell (α := α)) self.yytranslate token) else self.yyundeftok

def YYEMPTY {α : Type} [Num α] : Int :=
  (-2 : Int)

def YYEOF {α : Type} [Num α] : Int :=
  (0 : Int)

def YYERROR_VERBOSE_ARGS_MAXIMUM {α : Type} [Num α] : Int :=
  (5 : Int)

def YYMAXDEPTH {α : Type} [Num α] : Int :=
  (10000 : Int)

def YYTERROR {α : Type} [Num α] : Int :=
  (1 : Int)

end Gen.iso19111.wkt_grammar

end ProjModel

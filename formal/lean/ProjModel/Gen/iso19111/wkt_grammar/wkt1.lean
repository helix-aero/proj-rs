-- Written by formal/extract from src/iso19111/wkt_grammar/wkt1.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.wkt_grammar
import ProjModel.Gen.iso19111.wkt_grammar.wkt1_tables

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.wkt_grammar.wkt1.EOF {α : Type} [Num α] : Int :=
  (-1 : Int)

def Gen.iso19111.wkt_grammar.wkt1.lex {α : Type} [Num α] (context : Gen.iso19111.wkt_grammar.Context) : (Int × Gen.iso19111.wkt_grammar.Context) := Id.run do
  let mut context := context
  let mut start := context.next
  for _ in [0:Rs.loopFuel] do
    if ¬ ((decide (((Gen.iso19111.wkt_grammar.Context.at' (α := α) context start) = (32 : Int)) ∨ ((Gen.iso19111.wkt_grammar.Context.at' (α := α) context start) = (9 : Int)) ∨ ((Gen.iso19111.wkt_grammar.Context.at' (α := α) context start) = (10 : Int)) ∨ ((Gen.iso19111.wkt_grammar.Context.at' (α := α) context start) = (13 : Int)))) = true) then break
    start := start + (1 : Int)
  context := ({ context with last_success := start } : Gen.iso19111.wkt_grammar.Context)
  let first := Gen.iso19111.wkt_grammar.Context.at' (α := α) context start
  if first = (0 : Int) then
    context := ({ context with next := start } : Gen.iso19111.wkt_grammar.Context)
    return ((Gen.iso19111.wkt_grammar.wkt1.EOF (α := α) : Int), context)
  let (t'1, t'2) := Gen.iso19111.wkt_grammar.Context.keyword (α := α) context start (Gen.iso19111.wkt_grammar.wkt1_tables.KEYWORDS (α := α) : (Array (String × Int)))
  context := t'2
  match t'1 with
  | some code =>
    return (code, context)
  | _ =>
    pure ()
  if first = (34 : Int) then
    let mut end' := start + (1 : Int)
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Gen.iso19111.wkt_grammar.Context.at' (α := α) context end') ≠ (0 : Int)) ∧ ((Gen.iso19111.wkt_grammar.Context.at' (α := α) context end') ≠ (34 : Int))) then break
      end' := end' + (1 : Int)
    if (Gen.iso19111.wkt_grammar.Context.at' (α := α) context end') = (0 : Int) then
      context := ({ context with next := end' } : Gen.iso19111.wkt_grammar.Context)
      return ((Gen.iso19111.wkt_grammar.wkt1.EOF (α := α) : Int), context)
    context := ({ context with next := end' + (1 : Int) } : Gen.iso19111.wkt_grammar.Context)
    return ((Gen.iso19111.wkt_grammar.wkt1_tables.T_STRING (α := α) : Int), context)
  if (((first = (45 : Int)) ∨ (first = (43 : Int))) ∧ ((Rs.isDigit (Gen.iso19111.wkt_grammar.Context.at' (α := α) context (start + (1 : Int)))) = true)) ∨ ((Rs.isDigit first) = true) then
    let mut end' := start
    if (first = (45 : Int)) ∨ (first = (43 : Int)) then
      end' := end' + (1 : Int)
    for _ in [0:Rs.loopFuel] do
      if ¬ ((Rs.isDigit (Gen.iso19111.wkt_grammar.Context.at' (α := α) context end')) = true) then break
      end' := end' + (1 : Int)
    if (Gen.iso19111.wkt_grammar.Context.at' (α := α) context end') = (46 : Int) then
      end' := end' + (1 : Int)
      for _ in [0:Rs.loopFuel] do
        if ¬ ((Rs.isDigit (Gen.iso19111.wkt_grammar.Context.at' (α := α) context end')) = true) then break
        end' := end' + (1 : Int)
    if (decide (((Gen.iso19111.wkt_grammar.Context.at' (α := α) context end') = (101 : Int)) ∨ ((Gen.iso19111.wkt_grammar.Context.at' (α := α) context end') = (69 : Int)))) = true then
      end' := end' + (1 : Int)
      if (decide (((Gen.iso19111.wkt_grammar.Context.at' (α := α) context end') = (45 : Int)) ∨ ((Gen.iso19111.wkt_grammar.Context.at' (α := α) context end') = (43 : Int)))) = true then
        end' := end' + (1 : Int)
      for _ in [0:Rs.loopFuel] do
        if ¬ ((Rs.isDigit (Gen.iso19111.wkt_grammar.Context.at' (α := α) context end')) = true) then break
        end' := end' + (1 : Int)
    context := ({ context with next := end' } : Gen.iso19111.wkt_grammar.Context)
    return ((Gen.iso19111.wkt_grammar.wkt1_tables.T_NUMBER (α := α) : Int), context)
  if (Rs.isAlpha first) = true then
    let mut end' := start + (1 : Int)
    for _ in [0:Rs.loopFuel] do
      if ¬ ((Rs.isAlpha (Gen.iso19111.wkt_grammar.Context.at' (α := α) context end')) = true) then break
      end' := end' + (1 : Int)
    context := ({ context with next := end' } : Gen.iso19111.wkt_grammar.Context)
    return ((Gen.iso19111.wkt_grammar.wkt1_tables.T_IDENTIFIER (α := α) : Int), context)
  let (t'3, t'4) := Gen.iso19111.wkt_grammar.Context.single_char (α := α) context start
  context := t'4
  return (t'3, context)

end ProjModel

-- Written by formal/extract from src/iso19111/wkt_grammar/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.wkt_grammar.s00
import ProjModel.Gen.iso19111.wkt_grammar.wkt1.s01
import ProjModel.Gen.iso19111.wkt_grammar.wkt1_tables.s01
import ProjModel.Gen.iso19111.wkt_grammar.wkt2.s01
import ProjModel.Gen.iso19111.wkt_grammar.wkt2_tables.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt_grammar.yyparse {α : Type} [Num α] (t : Gen.iso19111.wkt_grammar.Tables) (context : Gen.iso19111.wkt_grammar.Context) (second : Bool) : ((Option (Array Int)) × Gen.iso19111.wkt_grammar.Context) := Id.run do
  let mut context := context
  let mut stack := #[(0 : Int)]
  let mut yystate := (0 : Int)
  let mut yychar := (Gen.iso19111.wkt_grammar.YYEMPTY (α := α) : Int)
  let mut yyerrstatus := (0 : Int)
  let mut message : (Option (Array Int)) := none
  for _ in [0:Rs.loopFuel] do
    if (Int.ofNat stack.size) ≥ (Gen.iso19111.wkt_grammar.YYMAXDEPTH (α := α) : Int) then
      return (some (Gen.iso19111.wkt_grammar.Context.error (α := α) context "memory exhausted"), context)
    if yystate = t.yyfinal then
      return (none, context)
    let mut t'1 : Gen.iso19111.wkt_grammar.Step := default
    if ((Gen.iso19111.wkt_grammar.cell (α := α)) t.yypact yystate) = t.yypact_ninf then
      t'1 := Gen.iso19111.wkt_grammar.Step.Default
    else
      if yychar = (Gen.iso19111.wkt_grammar.YYEMPTY (α := α) : Int) then
        if second = true then
          let (t'2, t'3) := Gen.iso19111.wkt_grammar.wkt2.lex (α := α) context
          context := t'3
          yychar := t'2
        else
          let (t'4, t'5) := Gen.iso19111.wkt_grammar.wkt1.lex (α := α) context
          context := t'5
          yychar := t'4
      let mut t'6 : Int := default
      if yychar ≤ (Gen.iso19111.wkt_grammar.YYEOF (α := α) : Int) then
        yychar := (Gen.iso19111.wkt_grammar.YYEOF (α := α) : Int)
        t'6 := (Gen.iso19111.wkt_grammar.YYEOF (α := α) : Int)
      else
        t'6 := Gen.iso19111.wkt_grammar.Tables.translate (α := α) t yychar
      let yytoken := t'6
      let t'7 := Gen.iso19111.wkt_grammar.Tables.action (α := α) t yystate yytoken
      match t'7 with
      | none =>
        t'1 := Gen.iso19111.wkt_grammar.Step.Default
      | some yyn =>
        if (yyn ≤ (0 : Int)) then
          t'1 := Gen.iso19111.wkt_grammar.Step.Reduce (-yyn)
        else
          match t'7 with
          | some yyn =>
            t'1 := Gen.iso19111.wkt_grammar.Step.Shift yyn
          | _ =>
            return default
      | _ =>
        match t'7 with
        | some yyn =>
          t'1 := Gen.iso19111.wkt_grammar.Step.Shift yyn
        | _ =>
          return default
    let step := t'1
    let mut t'8 : Int := default
    match step with
    | Gen.iso19111.wkt_grammar.Step.Shift next =>
      if yyerrstatus > (0 : Int) then
        yyerrstatus := yyerrstatus - (1 : Int)
      yystate := next
      stack := stack.push yystate
      yychar := (Gen.iso19111.wkt_grammar.YYEMPTY (α := α) : Int)
      continue
    | Gen.iso19111.wkt_grammar.Step.Reduce rule =>
      t'8 := rule
    | Gen.iso19111.wkt_grammar.Step.Default =>
      t'8 := (Gen.iso19111.wkt_grammar.cell (α := α)) t.yydefact yystate
    let rule := t'8
    if rule ≠ (0 : Int) then
      let length := (if 0 ≤ ((Gen.iso19111.wkt_grammar.cell (α := α)) t.yyr2 rule) ∧ ((Gen.iso19111.wkt_grammar.cell (α := α)) t.yyr2 rule) ≤ (2 ^ 64 - 1) then Except.ok ((Gen.iso19111.wkt_grammar.cell (α := α)) t.yyr2 rule) else Except.error ()).toOption.getD (0 : Int)
      stack := Rs.slice stack 0 (Rs.imax (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Int.ofNat stack.size) - length))) (1 : Int))
      let top := (stack.back?).getD (0 : Int)
      let lhs := ((Gen.iso19111.wkt_grammar.cell (α := α)) t.yyr1 rule) - t.yyntokens
      let index := ((Gen.iso19111.wkt_grammar.cell (α := α)) t.yypgoto lhs) + top
      yystate := if ((decide ((0 : Int) ≤ index) && decide (index ≤ t.yylast)) = true) ∧ (((Gen.iso19111.wkt_grammar.cell (α := α)) t.yycheck index) = top) then ((Gen.iso19111.wkt_grammar.cell (α := α)) t.yytable index) else ((Gen.iso19111.wkt_grammar.cell (α := α)) t.yydefgoto lhs)
      stack := stack.push yystate
      continue
    let yytoken := if yychar = (Gen.iso19111.wkt_grammar.YYEMPTY (α := α) : Int) then (Gen.iso19111.wkt_grammar.YYEMPTY (α := α) : Int) else (Gen.iso19111.wkt_grammar.Tables.translate (α := α) t yychar)
    if yyerrstatus = (0 : Int) then
      message := some (Gen.iso19111.wkt_grammar.Context.error (α := α) context (Gen.iso19111.wkt_grammar.Tables.syntax_error (α := α) t yystate yytoken))
    if yyerrstatus = (3 : Int) then
      if yychar = (Gen.iso19111.wkt_grammar.YYEOF (α := α) : Int) then
        return (message, context)
      if yychar > (Gen.iso19111.wkt_grammar.YYEOF (α := α) : Int) then
        yychar := (Gen.iso19111.wkt_grammar.YYEMPTY (α := α) : Int)
    yyerrstatus := (3 : Int)
    let mut t'12 : Int := default
    for _ in [0:Rs.loopFuel] do
      match (Gen.iso19111.wkt_grammar.Tables.action (α := α) t yystate (Gen.iso19111.wkt_grammar.YYTERROR (α := α) : Int)).filter (fun (next : Int) => decide (next > (0 : Int))) with
      | some next =>
        t'12 := next
        break
      | _ =>
        pure ()
      if (Int.ofNat stack.size) = (1 : Int) then
        return (message, context)
      let t'13 := stack.back?
      stack := stack.pop
      yystate := (stack.back?).getD (0 : Int)
    let shift := t'12
    yystate := shift
    stack := stack.push yystate
  return default

@[nospecialize] def Gen.iso19111.wkt_grammar.wkt1_parse {α : Type} [Num α] (wkt : String) : (Option (Array Int)) := Id.run do
  let mut context := (Gen.iso19111.wkt_grammar.Context.new (α := α)) wkt
  let (t'1, t'2) := Gen.iso19111.wkt_grammar.yyparse (α := α) (Gen.iso19111.wkt_grammar.wkt1_tables.TABLES (α := α) : Gen.iso19111.wkt_grammar.Tables) context false
  context := t'2
  return t'1

@[nospecialize] def Gen.iso19111.wkt_grammar.wkt2_parse {α : Type} [Num α] (wkt : String) : (Option (Array Int)) := Id.run do
  let mut context := (Gen.iso19111.wkt_grammar.Context.new (α := α)) wkt
  let (t'1, t'2) := Gen.iso19111.wkt_grammar.yyparse (α := α) (Gen.iso19111.wkt_grammar.wkt2_tables.TABLES (α := α) : Gen.iso19111.wkt_grammar.Tables) context true
  context := t'2
  return t'1

end ProjModel

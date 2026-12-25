-- Written by formal/extract from src/iso19111/wkt_grammar/wkt2_tables.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.wkt_grammar.s00
import ProjModel.Gen.iso19111.wkt_grammar.wkt2_tables.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.wkt_grammar.wkt2_tables.TABLES {α : Type} [Num α] : Gen.iso19111.wkt_grammar.Tables :=
  ({ yyfinal := (106 : Int), yylast := (3517 : Int), yyntokens := (171 : Int), yyundeftok := (2 : Int), yymaxutok := (410 : Int), yypact_ninf := (-1291 : Int), yytname := (Gen.iso19111.wkt_grammar.wkt2_tables.YYTNAME (α := α) : (Array String)), yytranslate := (Gen.iso19111.wkt_grammar.wkt2_tables.YYTRANSLATE (α := α) : (Array Int)), yypact := (Gen.iso19111.wkt_grammar.wkt2_tables.YYPACT (α := α) : (Array Int)), yydefact := (Gen.iso19111.wkt_grammar.wkt2_tables.YYDEFACT (α := α) : (Array Int)), yypgoto := (Gen.iso19111.wkt_grammar.wkt2_tables.YYPGOTO (α := α) : (Array Int)), yydefgoto := (Gen.iso19111.wkt_grammar.wkt2_tables.YYDEFGOTO (α := α) : (Array Int)), yytable := (Gen.iso19111.wkt_grammar.wkt2_tables.YYTABLE (α := α) : (Array Int)), yycheck := (Gen.iso19111.wkt_grammar.wkt2_tables.YYCHECK (α := α) : (Array Int)), yyr1 := (Gen.iso19111.wkt_grammar.wkt2_tables.YYR1 (α := α) : (Array Int)), yyr2 := (Gen.iso19111.wkt_grammar.wkt2_tables.YYR2 (α := α) : (Array Int)) } : Gen.iso19111.wkt_grammar.Tables)

end ProjModel

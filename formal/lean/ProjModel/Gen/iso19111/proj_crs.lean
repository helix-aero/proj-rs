-- Written by formal/extract from src/iso19111/proj_crs.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.iso19111.projstring

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.iso19111.proj_crs

inductive PseudoMercator where
  | Web
  | Other
deriving Inhabited, Repr, DecidableEq
def PseudoMercator.toIdx : PseudoMercator → Int
  | .Web => 0
  | .Other => 1

def title {α : Type} [Num α] (tokens : (Array (String × String))) : (Option String) :=
  (let text := (Gen.iso19111.projstring.token (α := α)) tokens "title"; if (!(text.isEmpty)) then some text else none)

def title_or_unknown {α : Type} [Num α] (tokens : (Array (String × String))) : String :=
  ((Gen.iso19111.proj_crs.title (α := α)) tokens).getD "unknown"

end Gen.iso19111.proj_crs

end ProjModel

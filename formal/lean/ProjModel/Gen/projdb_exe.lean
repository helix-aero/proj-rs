-- Written by formal/extract from src/projdb_exe.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projdb_exe

def CACHE_KIB {α : Type} [Num α] : Int :=
  (500 : Int)

end Gen.projdb_exe

end ProjModel

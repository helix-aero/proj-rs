-- Written by formal/extract from src/projdb_exe.rs. Do not edit.
import ProjModel.Text

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projdb_exe.CACHE_KIB {α : Type} [Num α] : Int :=
  (500 : Int)

def Gen.projdb_exe.REGISTERED {α : Type} [Num α] : (Option Bool) :=
  none

end ProjModel

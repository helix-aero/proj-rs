-- Written by formal/extract from src/projdb_exe.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projdb_exe.CACHE_KIB {α : Type} [Num α] : Int :=
  (500 : Int)

def Gen.projdb_exe.REGISTERED {α : Type} [Num α] : (Option Bool) :=
  none

opaque Gen.projdb_exe.open' {α : Type} [Num α] (a0 : (Array Int)) : (Option (Gen.outside.Connection α))

opaque Gen.projdb_exe.register {α : Type} [Num α] : Bool

end ProjModel

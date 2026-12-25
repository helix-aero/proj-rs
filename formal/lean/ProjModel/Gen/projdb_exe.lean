-- Written by formal/extract from src/projdb_exe.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projdb_exe.CACHE_KIB {α : Type} [Num α] : Int :=
  (500 : Int)

@[nospecialize] def Gen.projdb_exe.REGISTERED {α : Type} [Num α] : (Option Bool) :=
  none

@[noinline, nospecialize] def Gen.projdb_exe.open'.hit {α : Type} [Num α] (a0 : (Array Int)) : (Option (Gen.outside.Connection α)) :=
  dbgTrace "opaque projdb_exe::open" fun _ => default
@[implemented_by Gen.projdb_exe.open'.hit] opaque Gen.projdb_exe.open' {α : Type} [Num α] (a0 : (Array Int)) : (Option (Gen.outside.Connection α))

@[noinline, nospecialize] def Gen.projdb_exe.register.hit {α : Type} [Num α] : Bool :=
  dbgTrace "opaque projdb_exe::register" fun _ => default
@[implemented_by Gen.projdb_exe.register.hit] opaque Gen.projdb_exe.register {α : Type} [Num α] : Bool

end ProjModel

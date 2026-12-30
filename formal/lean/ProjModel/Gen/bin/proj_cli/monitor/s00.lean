-- Written by formal/extract from src/bin/support/proj_monitor.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.dms

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.proj_cli.monitor.fmt {α : Type} [Num α] (spec : String) (value : α) : String :=
  ((Gen.bin.dms.format_number (α := α)) spec value).getD default

@[nospecialize] def Gen.bin.proj_cli.monitor.read_pair {α : Type} [Num α] (text : (Array Int)) (read : ((Array Int) → (α × Int))) : (α × α × (Array Int)) :=
  (let (first, used) := read text; let (second, more) := read (Rs.slice text used (Int.ofNat text.size)); (first, second, Rs.slice text (used + more) (Int.ofNat text.size)))

end ProjModel

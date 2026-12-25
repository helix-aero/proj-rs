-- Written by formal/extract from src/proj_meta.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[noinline, nospecialize] def Gen.proj_meta.has_point_motion.hit {α : Type} [Num α] (a0 : String) : Bool :=
  dbgTrace "opaque proj_meta::has_point_motion" fun _ => default
@[implemented_by Gen.proj_meta.has_point_motion.hit] opaque Gen.proj_meta.has_point_motion {α : Type} [Num α] (a0 : String) : Bool

@[nospecialize] def Gen.proj_meta.changes_epoch {α : Type} [Num α] (from' : String) (to : String) (epochs : ((Option α) × (Option α))) : Bool := Id.run do
  let (some source, some target) := epochs
    | return false
  return (decide (¬ Num.eq source target)) && (((Gen.proj_meta.has_point_motion (α := α)) from') || ((Gen.proj_meta.has_point_motion (α := α)) to))

end ProjModel

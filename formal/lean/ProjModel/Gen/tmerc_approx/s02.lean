-- Written by formal/extract from src/tmerc_approx.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s01
import ProjModel.Gen.tmerc_approx.s00
import ProjModel.Gen.tmerc_approx.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.tmerc_approx.ApproxTmerc.toKernel {α : Type} [Num α] (self : (Gen.tmerc_approx.ApproxTmerc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.tmerc_approx.ApproxTmerc.Kernel_forward (α := α) self, inverse := Gen.tmerc_approx.ApproxTmerc.Kernel_inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

end ProjModel

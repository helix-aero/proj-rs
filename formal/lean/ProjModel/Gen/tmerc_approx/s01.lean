-- Written by formal/extract from src/tmerc_approx.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.tmerc_approx.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.tmerc_approx.ApproxTmerc.Kernel_forward {α : Type} [Num α] (self : (Gen.tmerc_approx.ApproxTmerc α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  Except.mapError (Gen.engine.TransformError.from_ProjectionError (α := α)) (Gen.tmerc_approx.ApproxTmerc.fwd_unit (α := α) self lam phi)

@[nospecialize] def Gen.tmerc_approx.ApproxTmerc.Kernel_inverse {α : Type} [Num α] (self : (Gen.tmerc_approx.ApproxTmerc α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok (Gen.tmerc_approx.ApproxTmerc.inv_unit (α := α) self x y)

@[nospecialize] def Gen.tmerc_approx.ApproxTmerc.toKernel {α : Type} [Num α] (self : (Gen.tmerc_approx.ApproxTmerc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.tmerc_approx.ApproxTmerc.Kernel_forward (α := α) self, inverse := Gen.tmerc_approx.ApproxTmerc.Kernel_inverse (α := α) self }
  base

end ProjModel

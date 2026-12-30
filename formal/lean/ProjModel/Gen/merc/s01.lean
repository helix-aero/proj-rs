-- Written by formal/extract from src/merc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.gpu.program
import ProjModel.Gen.merc.s00
import ProjModel.Gen.proj.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.merc.Mercator.Kernel_forward {α : Type} [Num α] (self : (Gen.merc.Mercator α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  .ok (Gen.merc.Mercator.fwd_unit (α := α) self lam phi)

@[nospecialize] def Gen.merc.Mercator.Kernel_inverse {α : Type} [Num α] (self : (Gen.merc.Mercator α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  Except.mapError (Gen.engine.TransformError.from_ProjectionError (α := α)) (Gen.merc.Mercator.inv_unit (α := α) self x y)

@[nospecialize] def Gen.merc.Mercator.toKernel {α : Type} [Num α] (self : (Gen.merc.Mercator α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.merc.Mercator.Kernel_forward (α := α) self, inverse := Gen.merc.Mercator.Kernel_inverse (α := α) self }
  base

@[nospecialize] def Gen.merc.Mercator.gpu_op {α : Type} [Num α] (self : (Gen.merc.Mercator α)) (way : Gen.proj.Direction) : (Option (Gen.gpu.program.GpuOp α)) := Id.run do
  if ¬ ((match self.model with | Gen.merc.Model.Sphere => true | _ => false) = true) then
    return none
  let code := if way = Gen.proj.Direction.Inverse then Gen.gpu.program.Opcode.MercInv else Gen.gpu.program.Opcode.MercFwd
  return some ((Gen.gpu.program.GpuOp.new (α := α)) code #[self.k0])

@[nospecialize] def Gen.merc.Mercator.gpu_kernel {α : Type} [Num α] (self : (Gen.merc.Mercator α)) (way : Gen.proj.Direction) : (Option (Gen.gpu.program.GpuOp α)) :=
  Gen.merc.Mercator.gpu_op (α := α) self way

end ProjModel

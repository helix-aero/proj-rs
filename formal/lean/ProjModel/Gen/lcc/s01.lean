-- Written by formal/extract from src/lcc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.gpu.program
import ProjModel.Gen.lcc.s00
import ProjModel.Gen.proj.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.lcc.Lcc.Kernel_forward {α : Type} [Num α] (self : (Gen.lcc.Lcc α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  Except.mapError (Gen.engine.TransformError.from_ProjectionError (α := α)) (Gen.lcc.Lcc.fwd_unit (α := α) self lam phi)

@[nospecialize] def Gen.lcc.Lcc.Kernel_inverse {α : Type} [Num α] (self : (Gen.lcc.Lcc α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  Except.mapError (Gen.engine.TransformError.from_ProjectionError (α := α)) (Gen.lcc.Lcc.inv_unit (α := α) self x y)

@[nospecialize] def Gen.lcc.Lcc.toKernel {α : Type} [Num α] (self : (Gen.lcc.Lcc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.lcc.Lcc.Kernel_forward (α := α) self, inverse := Gen.lcc.Lcc.Kernel_inverse (α := α) self }
  base

@[nospecialize] def Gen.lcc.Lcc.gpu_op {α : Type} [Num α] (self : (Gen.lcc.Lcc α)) (way : Gen.proj.Direction) : (Gen.gpu.program.GpuOp α) :=
  (let code := if way = Gen.proj.Direction.Inverse then Gen.gpu.program.Opcode.LccInv else Gen.gpu.program.Opcode.LccFwd; (Gen.gpu.program.GpuOp.new (α := α)) code #[self.e, self.n, self.c, self.rho0, self.k0])

@[nospecialize] def Gen.lcc.Lcc.gpu_kernel {α : Type} [Num α] (self : (Gen.lcc.Lcc α)) (way : Gen.proj.Direction) : (Option (Gen.gpu.program.GpuOp α)) :=
  some (Gen.lcc.Lcc.gpu_op (α := α) self way)

end ProjModel

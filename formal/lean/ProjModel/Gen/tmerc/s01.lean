-- Written by formal/extract from src/tmerc.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.gpu.program
import ProjModel.Gen.proj.s00
import ProjModel.Gen.tmerc.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.tmerc.Tmerc.Kernel_forward {α : Type} [Num α] (self : (Gen.tmerc.Tmerc α)) (lam : α) (phi : α) : (Except Gen.engine.TransformError (α × α)) :=
  Except.mapError (Gen.engine.TransformError.from_ProjectionError (α := α)) (Gen.tmerc.Tmerc.fwd_unit (α := α) self lam phi)

@[nospecialize] def Gen.tmerc.Tmerc.Kernel_inverse {α : Type} [Num α] (self : (Gen.tmerc.Tmerc α)) (x : α) (y : α) : (Except Gen.engine.TransformError (α × α)) :=
  Except.mapError (Gen.engine.TransformError.from_ProjectionError (α := α)) (Gen.tmerc.Tmerc.inv_unit (α := α) self x y)

@[nospecialize] def Gen.tmerc.Tmerc.toKernel {α : Type} [Num α] (self : (Gen.tmerc.Tmerc α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.tmerc.Tmerc.Kernel_forward (α := α) self, inverse := Gen.tmerc.Tmerc.Kernel_inverse (α := α) self }
  base

@[nospecialize] def Gen.tmerc.Tmerc.gpu_op {α : Type} [Num α] (self : (Gen.tmerc.Tmerc α)) (way : Gen.proj.Direction) : (Gen.gpu.program.GpuOp α) := Id.run do
  let mut constants := #[self.qn, self.zb]
  for table in #[self.cbg, self.cgb, self.gtu, self.utg] do
    constants := constants ++ table
  let code := if way = Gen.proj.Direction.Inverse then Gen.gpu.program.Opcode.TmercInv else Gen.gpu.program.Opcode.TmercFwd
  return (Gen.gpu.program.GpuOp.new (α := α)) code constants

@[nospecialize] def Gen.tmerc.Tmerc.gpu_kernel {α : Type} [Num α] (self : (Gen.tmerc.Tmerc α)) (way : Gen.proj.Direction) : (Option (Gen.gpu.program.GpuOp α)) :=
  some (Gen.tmerc.Tmerc.gpu_op (α := α) self way)

end ProjModel

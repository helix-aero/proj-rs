-- Written by formal/extract from src/gpu/program.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.gpu.program.Opcode where
  | Affine
  | PrepFwd
  | FinishFwd
  | PrepInv
  | FinishInv
  | MercFwd
  | MercInv
  | TmercFwd
  | TmercInv
  | LccFwd
  | LccInv
deriving Inhabited, Repr, DecidableEq
def Gen.gpu.program.Opcode.toIdx : Gen.gpu.program.Opcode → Int
  | .Affine => 0
  | .PrepFwd => 1
  | .FinishFwd => 2
  | .PrepInv => 3
  | .FinishInv => 4
  | .MercFwd => 5
  | .MercInv => 6
  | .TmercFwd => 7
  | .TmercInv => 8
  | .LccFwd => 9
  | .LccInv => 10

inductive Gen.gpu.program.Swap where
  | No
  | Yes
deriving Inhabited, Repr, DecidableEq
def Gen.gpu.program.Swap.toIdx : Gen.gpu.program.Swap → Int
  | .No => 0
  | .Yes => 1

structure Gen.gpu.program.GpuOp (α : Type) where
  code : Gen.gpu.program.Opcode
  swap : Gen.gpu.program.Swap
  constants : (Array α)
deriving Inhabited

@[nospecialize] def Gen.gpu.program.GpuOp.new {α : Type} [Num α] (code : Gen.gpu.program.Opcode) (constants : (Array α)) : (Gen.gpu.program.GpuOp α) :=
  ({ code := code, swap := Gen.gpu.program.Swap.No, constants := constants } : (Gen.gpu.program.GpuOp α))

@[nospecialize] def Gen.gpu.program.GpuOp.affine {α : Type} [Num α] (swap : Gen.gpu.program.Swap) (mx : α) (my : α) : (Gen.gpu.program.GpuOp α) :=
  ({ code := Gen.gpu.program.Opcode.Affine, swap := swap, constants := #[mx, my] } : (Gen.gpu.program.GpuOp α))

structure Gen.gpu.program.GpuProgram (α : Type) where
  ops : (Array (Gen.gpu.program.GpuOp α))
deriving Inhabited

@[nospecialize] def Gen.gpu.program.GpuProgram.push {α : Type} [Num α] (self : (Gen.gpu.program.GpuProgram α)) (op : (Gen.gpu.program.GpuOp α)) : (Gen.gpu.program.GpuProgram α) := Id.run do
  let mut self := self
  self := ({ self with ops := self.ops.push op } : (Gen.gpu.program.GpuProgram α))
  return self

structure Gen.gpu.program.Encoded (α : Type) where
  instructions : (Array (Array Int))
  constants : (Array α)
deriving Inhabited

@[nospecialize] def Gen.gpu.program.GpuOp.beq {α : Type} [Num α] (a b : (Gen.gpu.program.GpuOp α)) : Bool :=
  (decide (a.code = b.code)) && (decide (a.swap = b.swap)) && (a.constants.size == b.constants.size && (a.constants.zip b.constants).all fun x => (decide (Num.eq x.1 x.2)))

@[nospecialize] def Gen.gpu.program.GpuProgram.beq {α : Type} [Num α] (a b : (Gen.gpu.program.GpuProgram α)) : Bool :=
  (a.ops.size == b.ops.size && (a.ops.zip b.ops).all fun x => (Gen.gpu.program.GpuOp.beq (α := α) x.1 x.2))

@[nospecialize] def Gen.gpu.program.Opcode.code {α : Type} [Num α] (self : Gen.gpu.program.Opcode) : Int :=
  match self with | Gen.gpu.program.Opcode.Affine => (0 : Int) | Gen.gpu.program.Opcode.PrepFwd => (1 : Int) | Gen.gpu.program.Opcode.FinishFwd => (2 : Int) | Gen.gpu.program.Opcode.PrepInv => (3 : Int) | Gen.gpu.program.Opcode.FinishInv => (4 : Int) | Gen.gpu.program.Opcode.MercFwd => (5 : Int) | Gen.gpu.program.Opcode.MercInv => (6 : Int) | Gen.gpu.program.Opcode.TmercFwd => (7 : Int) | Gen.gpu.program.Opcode.TmercInv => (8 : Int) | Gen.gpu.program.Opcode.LccFwd => (9 : Int) | Gen.gpu.program.Opcode.LccInv => (10 : Int)

@[nospecialize] def Gen.gpu.program.GpuProgram.encode {α : Type} [Num α] (self : (Gen.gpu.program.GpuProgram α)) : (Gen.gpu.program.Encoded α) := Id.run do
  let mut instructions : (Array (Array Int)) := #[]
  let mut constants := #[]
  for op in self.ops do
    let base : Int := (if 0 ≤ (Int.ofNat constants.size) ∧ (Int.ofNat constants.size) ≤ (2 ^ 32 - 1) then Except.ok (Int.ofNat constants.size) else Except.error ()).toOption.getD default
    let flags := if (decide (op.swap = Gen.gpu.program.Swap.Yes)) then (1 : Int) else 0
    instructions := instructions.push #[Gen.gpu.program.Opcode.code (α := α) op.code, base, flags, (0 : Int)]
    constants := constants ++ op.constants
  return ({ instructions := instructions, constants := constants } : (Gen.gpu.program.Encoded α))

@[nospecialize] def Gen.gpu.program.GpuProgram.has_projection {α : Type} [Num α] (self : (Gen.gpu.program.GpuProgram α)) : Bool :=
  self.ops.any (fun (op : (Gen.gpu.program.GpuOp α)) => decide (op.code ≠ Gen.gpu.program.Opcode.Affine))

@[nospecialize] def Gen.gpu.program.Opcode.ALL {α : Type} [Num α] : (Array (Gen.gpu.program.Opcode × String)) :=
  #[(Gen.gpu.program.Opcode.Affine, "OP_AFFINE"), (Gen.gpu.program.Opcode.PrepFwd, "OP_PREP_FWD"), (Gen.gpu.program.Opcode.FinishFwd, "OP_FINISH_FWD"), (Gen.gpu.program.Opcode.PrepInv, "OP_PREP_INV"), (Gen.gpu.program.Opcode.FinishInv, "OP_FINISH_INV"), (Gen.gpu.program.Opcode.MercFwd, "OP_MERC_FWD"),
    (Gen.gpu.program.Opcode.MercInv, "OP_MERC_INV"), (Gen.gpu.program.Opcode.TmercFwd, "OP_TMERC_FWD"), (Gen.gpu.program.Opcode.TmercInv, "OP_TMERC_INV"), (Gen.gpu.program.Opcode.LccFwd, "OP_LCC_FWD"), (Gen.gpu.program.Opcode.LccInv, "OP_LCC_INV")]

end ProjModel

-- Written by formal/extract from src/gpu/device.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.gpu.program

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.gpu.device.Power where
  | HighPerformance
  | LowPower
deriving Inhabited, Repr, DecidableEq
def Gen.gpu.device.Power.toIdx : Gen.gpu.device.Power → Int
  | .HighPerformance => 0
  | .LowPower => 1

inductive Gen.gpu.device.Precision where
  | Float64
  | DoubleFloat
deriving Inhabited, Repr, DecidableEq
def Gen.gpu.device.Precision.toIdx : Gen.gpu.device.Precision → Int
  | .Float64 => 0
  | .DoubleFloat => 1

inductive Gen.gpu.device.Transfer where
  | Mapped
  | Staged
deriving Inhabited, Repr, DecidableEq
def Gen.gpu.device.Transfer.toIdx : Gen.gpu.device.Transfer → Int
  | .Mapped => 0
  | .Staged => 1

structure Gen.gpu.device.GpuOptions where
  precision : (Option Gen.gpu.device.Precision)
  power : Gen.gpu.device.Power
  min_points : Int
  chunk_points : Int
  transfer : (Option Gen.gpu.device.Transfer)
  threads : Int
deriving Inhabited, Repr, DecidableEq

structure Gen.gpu.device.Link where
  precision : Gen.gpu.device.Precision
  transfer : Gen.gpu.device.Transfer
  threads : Int
deriving Inhabited, Repr, DecidableEq

structure Gen.gpu.device.Loaded where
  constants : (Array Int)
  instructions : (Array (Array Int))
  header : (Array Int)
deriving Inhabited, Repr, DecidableEq

structure Gen.gpu.device.Room where
  points : Int
  params : Int
  program : Int
deriving Inhabited, Repr, DecidableEq

inductive Gen.gpu.device.GpuError where
  | NoAdapter (f0 : String)
  | Device (f0 : String)
  | Float64Unavailable
  | Unusable (f0 : String)
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.gpu.device.mapped {α : Type} [Num α] (answer : (Option String)) : (Except String Unit) :=
  match answer with | some error => .error error | none => .ok ()

@[nospecialize] def Gen.gpu.device.POINT {α : Type} [Num α] : Int :=
  (16 : Int)

@[nospecialize] def Gen.gpu.device.PARAMS_BYTES {α : Type} [Num α] : Int :=
  (4096 : Int)

@[nospecialize] def Gen.gpu.device.PROGRAM_BYTES {α : Type} [Num α] : Int :=
  (1024 : Int)

@[nospecialize] def Gen.gpu.device.Room.of {α : Type} [Num α] (program : (Gen.gpu.program.Encoded α)) (points : Int) : Gen.gpu.device.Room :=
  ({ points := points, params := Rs.imax ((Int.ofNat program.constants.size) * (8 : Int)) (Gen.gpu.device.PARAMS_BYTES (α := α) : Int), program := Rs.imax ((Int.ofNat program.instructions.size) * (16 : Int)) (Gen.gpu.device.PROGRAM_BYTES (α := α) : Int) } : Gen.gpu.device.Room)

@[nospecialize] def Gen.gpu.device.buffer {α : Type} [Num α] (size : Int) : (Array Int) :=
  Array.replicate (Int.toNat size) (0 : Int)

@[nospecialize] def Gen.gpu.device.GROUP {α : Type} [Num α] : Int :=
  (64 : Int)

@[nospecialize] def Gen.gpu.device.decode {α : Type} [Num α] (precision : Gen.gpu.device.Precision) (bytes : (Array Int)) : (Array α) :=
  match precision with | Gen.gpu.device.Precision.Float64 => #[(Num.ofBits (Rs.leInt (Rs.slice bytes (0 : Int) (8 : Int))) : α), (Num.ofBits (Rs.leInt (Rs.slice bytes (8 : Int) (16 : Int))) : α)] | Gen.gpu.device.Precision.DoubleFloat => (let part := fun (at' : Int) => (Num.ofBits32 (Rs.leInt (Rs.slice bytes ((4 : Int) * at') (((4 : Int) * at') + (4 : Int)))) : α); #[(part (0 : Int)) + (part (1 : Int)), (part (2 : Int)) + (part (3 : Int))])

@[nospecialize] def Gen.gpu.device.fitting_points {α : Type} [Num α] (asked : Int) (binding_size : Int) (workgroups : Int) : Int :=
  (let bytes := (if 0 ≤ binding_size ∧ binding_size ≤ (2 ^ 64 - 1) then Except.ok binding_size else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int); let groups := (if 0 ≤ workgroups ∧ workgroups ≤ (2 ^ 64 - 1) then Except.ok workgroups else Except.error ()).toOption.getD ((2 ^ 64 - 1) : Int); Rs.imin (Rs.imin (Rs.imax asked (Gen.gpu.device.GROUP (α := α) : Int)) (Int.tdiv bytes (Gen.gpu.device.POINT (α := α) : Int))) (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (groups * (Gen.gpu.device.GROUP (α := α) : Int)))))

@[nospecialize] def Gen.gpu.device.GpuError.fmt {α : Type} [Num α] (self : Gen.gpu.device.GpuError) (f : String) : (Except Unit String) := do
  let mut f := f
  match self with
  | Gen.gpu.device.GpuError.NoAdapter why =>
    let t'2 := f
    f := f ++ ("no GPU adapter: " ++ why)
    .ok ()
    return f
  | Gen.gpu.device.GpuError.Device why =>
    let t'4 := f
    f := f ++ ("the GPU device was refused: " ++ why)
    .ok ()
    return f
  | Gen.gpu.device.GpuError.Float64Unavailable =>
    let t'6 := f
    f := f ++ "the adapter has no 64-bit float in shaders"
    .ok ()
    return f
  | Gen.gpu.device.GpuError.Unusable why =>
    let t'8 := f
    f := f ++ ("no usable GPU precision: " ++ why)
    .ok ()
    return f

@[nospecialize] def Gen.gpu.device.GpuOptions.default' {α : Type} [Num α] : Gen.gpu.device.GpuOptions :=
  ({ precision := none, power := (default : Gen.gpu.device.Power), min_points := Rs.shl (1 : Int) (16 : Int), chunk_points := Rs.shl (1 : Int) (19 : Int), transfer := none, threads := (0 : Int) } : Gen.gpu.device.GpuOptions)

@[nospecialize] def Gen.gpu.device.GpuOptions.with_min_points {α : Type} [Num α] (self : Gen.gpu.device.GpuOptions) (min_points : Int) : Gen.gpu.device.GpuOptions := Id.run do
  let mut self := self
  self := ({ self with min_points := min_points } : Gen.gpu.device.GpuOptions)
  return self

inductive Gen.gpu.device.Block where
  | Done
  | Flagged
deriving Inhabited, Repr, DecidableEq
def Gen.gpu.device.Block.toIdx : Gen.gpu.device.Block → Int
  | .Done => 0
  | .Flagged => 1

@[nospecialize] def Gen.gpu.device.Room.holds {α : Type} [Num α] (self : Gen.gpu.device.Room) (need : Gen.gpu.device.Room) : Bool :=
  ((decide (self.points ≥ need.points)) && (decide (self.params ≥ need.params))) && (decide (self.program ≥ need.program))

@[nospecialize] def Gen.gpu.device.IN_FLIGHT {α : Type} [Num α] : Int :=
  (2 : Int)

@[nospecialize] def Gen.gpu.device.THREAD_POINTS {α : Type} [Num α] : Int :=
  Rs.shl (1 : Int) (15 : Int)

@[nospecialize] def Gen.gpu.device.share {α : Type} [Num α] (threads : Int) (count : Int) : Int :=
  Rs.imax (Int.tdiv (count + (Rs.imax (Rs.imin threads (Int.tdiv count (Gen.gpu.device.THREAD_POINTS (α := α) : Int))) (1 : Int)) - 1) (Rs.imax (Rs.imin threads (Int.tdiv count (Gen.gpu.device.THREAD_POINTS (α := α) : Int))) (1 : Int))) (1 : Int)

@[nospecialize] def Gen.gpu.device.GpuOptions.with_precision {α : Type} [Num α] (self : Gen.gpu.device.GpuOptions) (precision : Gen.gpu.device.Precision) : Gen.gpu.device.GpuOptions := Id.run do
  let mut self := self
  self := ({ self with precision := some precision } : Gen.gpu.device.GpuOptions)
  return self

structure Gen.gpu.device.Failures where
  count : Int
  last : String
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.gpu.device.GpuOptions.with_chunk_points {α : Type} [Num α] (self : Gen.gpu.device.GpuOptions) (chunk_points : Int) : Gen.gpu.device.GpuOptions := Id.run do
  let mut self := self
  self := ({ self with chunk_points := chunk_points } : Gen.gpu.device.GpuOptions)
  return self

@[nospecialize] def Gen.gpu.device.GpuOptions.with_power {α : Type} [Num α] (self : Gen.gpu.device.GpuOptions) (power : Gen.gpu.device.Power) : Gen.gpu.device.GpuOptions := Id.run do
  let mut self := self
  self := ({ self with power := power } : Gen.gpu.device.GpuOptions)
  return self

@[nospecialize] def Gen.gpu.device.GpuOptions.with_threads {α : Type} [Num α] (self : Gen.gpu.device.GpuOptions) (threads : Int) : Gen.gpu.device.GpuOptions := Id.run do
  let mut self := self
  self := ({ self with threads := threads } : Gen.gpu.device.GpuOptions)
  return self

@[nospecialize] def Gen.gpu.device.GpuOptions.with_transfer {α : Type} [Num α] (self : Gen.gpu.device.GpuOptions) (transfer : Gen.gpu.device.Transfer) : Gen.gpu.device.GpuOptions := Id.run do
  let mut self := self
  self := ({ self with transfer := some transfer } : Gen.gpu.device.GpuOptions)
  return self

@[nospecialize] def Gen.gpu.device.entry {α : Type} [Num α] (binding : Int) (buffer : (Array Int)) : (Int × (Array Int)) :=
  (binding, buffer)

end ProjModel

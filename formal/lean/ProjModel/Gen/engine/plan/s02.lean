-- Written by formal/extract from src/projections/plan.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.plan.s00
import ProjModel.Gen.engine.plan.s01
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.gpu.program
import ProjModel.Gen.proj.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.engine.plan.Exec (α : Type) where
  | Forward (f0 : (Gen.engine.Step α))
  | Inverse (f0 : (Gen.engine.Step α))
  | Affine (f0 : (Gen.engine.plan.Affine α))
deriving Inhabited

@[nospecialize] def Gen.engine.plan.run {α : Type} [Num α] (plan : (Array (Gen.engine.plan.Exec α))) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let mut coord := coord
  for exec in plan do
    let mut t'1 : (Gen.engine.Coord α) := default
    match exec with
    | Gen.engine.plan.Exec.Forward step =>
      let t'3 ← step.forward coord
      t'1 := t'3
    | Gen.engine.plan.Exec.Inverse step =>
      let t'5 ← step.inverse coord
      t'1 := t'5
    | Gen.engine.plan.Exec.Affine affine =>
      t'1 := Gen.engine.plan.Affine.apply (α := α) affine coord
    coord := t'1
  return coord

@[nospecialize] def Gen.engine.plan.run_in_pipeline {α : Type} [Num α] (plan : (Array (Gen.engine.plan.Exec α))) (coord : (Gen.engine.Coord α)) (stack : (Gen.engine.PipelineStack α)) : (Except Gen.engine.TransformError ((Gen.engine.Coord α) × (Gen.engine.PipelineStack α))) := do
  let mut coord := coord
  let mut stack := stack
  for exec in plan do
    let mut t'1 : (Gen.engine.Coord α) := default
    match exec with
    | Gen.engine.plan.Exec.Forward step =>
      let (t'3, t'4) ← step.forward_in_pipeline coord stack
      stack := t'4
      t'1 := t'3
    | Gen.engine.plan.Exec.Inverse step =>
      let (t'6, t'7) ← step.inverse_in_pipeline coord stack
      stack := t'7
      t'1 := t'6
    | Gen.engine.plan.Exec.Affine affine =>
      t'1 := Gen.engine.plan.Affine.apply (α := α) affine coord
    coord := t'1
  return (coord, stack)

@[nospecialize] def Gen.engine.plan.lower_gpu {α : Type} [Num α] (plan : (Array (Gen.engine.plan.Exec α))) (program : (Gen.gpu.program.GpuProgram α)) : (Bool × (Gen.gpu.program.GpuProgram α)) := Id.run do
  let mut program := program
  for exec in plan do
    let mut t'1 : Bool := default
    match exec with
    | Gen.engine.plan.Exec.Forward step =>
      let (t'3, t'4) := step.lower_gpu Gen.proj.Direction.Forward program
      program := t'4
      t'1 := t'3
    | Gen.engine.plan.Exec.Inverse step =>
      let (t'6, t'7) := step.lower_gpu Gen.proj.Direction.Inverse program
      program := t'7
      t'1 := t'6
    | Gen.engine.plan.Exec.Affine affine =>
      let (t'9, t'10) := Gen.engine.plan.Affine.lower_gpu (α := α) affine program
      program := t'10
      t'1 := t'9
    let lowered := t'1
    if ¬ (lowered = true) then
      return (false, program)
  return (true, program)

@[nospecialize] def Gen.engine.plan.flush {α : Type} [Num α] (out : (Array (Gen.engine.plan.Exec α))) (pending : (Option (Gen.engine.plan.Affine α))) : (Array (Gen.engine.plan.Exec α)) := Id.run do
  let mut out := out
  match pending.filter (fun (affine : (Gen.engine.plan.Affine α)) => decide ((Gen.engine.plan.Affine.beq (α := α) affine (Gen.engine.plan.Affine.IDENTITY (α := α) : (Gen.engine.plan.Affine α))) = false)) with
  | some affine =>
    out := out.push (Gen.engine.plan.Exec.Affine affine)
  | _ =>
    pure ()
  return out

@[nospecialize] def Gen.engine.plan.plan {α : Type} [Num α] (steps : (Array (Gen.engine.PipeStep α))) (inverse_chain : Bool) : (Array (Gen.engine.plan.Exec α)) := Id.run do
  let ordered := if inverse_chain = true then (steps.reverse.filter (fun (step : (Gen.engine.PipeStep α)) => !step.omit_inv)) else (steps.filter (fun (step : (Gen.engine.PipeStep α)) => !step.omit_fwd))
  let mut out : (Array (Gen.engine.plan.Exec α)) := #[]
  let mut pending : (Option (Gen.engine.plan.Affine α)) := none
  for step in ordered do
    let inverse := decide (step.inverted ≠ inverse_chain)
    match step.inner.affine inverse with
    | some affine =>
      pending := some ((Option.map (fun (earlier : (Gen.engine.plan.Affine α)) => Gen.engine.plan.Affine.then' (α := α) earlier affine) pending).getD affine)
      continue
    | _ =>
      pure ()
    let t'1 := pending
    pending := none
    let t'3 := Gen.engine.plan.flush (α := α) out t'1
    out := t'3
    out := out.push (if inverse = true then (Gen.engine.plan.Exec.Inverse step.inner) else (Gen.engine.plan.Exec.Forward step.inner))
  let t'5 := Gen.engine.plan.flush (α := α) out pending
  out := t'5
  return out

@[nospecialize] def Gen.engine.plan.stack_balanced {α : Type} [Num α] (plan : (Array (Gen.engine.plan.Exec α))) : Bool := Id.run do
  let mut depth := Array.replicate (Int.toNat (4 : Int)) (0 : Int)
  for exec in plan do
    let mut t'1 : ((Gen.engine.Step α) × Bool) := default
    match exec with
    | Gen.engine.plan.Exec.Forward step =>
      t'1 := (step, false)
    | Gen.engine.plan.Exec.Inverse step =>
      t'1 := (step, true)
    | Gen.engine.plan.Exec.Affine _ =>
      continue
    let (step, inverse) := t'1
    if ¬ (step.needs_pipeline_stack = true) then
      continue
    let some op := step.stack_op inverse
      | return false
    for (axis, selected) in op.axes.mapIdx fun k x => ((k : Int), x) do
      if selected = true then
        depth := Rs.setIdx depth axis ((Rs.idx depth axis) + (if op.push = true then (1 : Int) else (-1 : Int)))
        if (Rs.idx depth axis) < (0 : Int) then
          return false
  return decide (depth = (Array.replicate (Int.toNat (4 : Int)) (0 : Int)))

@[nospecialize] def Gen.engine.plan.run_batch {α : Type} [Num α] (plan : (Array (Gen.engine.plan.Exec α))) (coords : (Array (Gen.engine.Coord α))) (failed : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) := Id.run do
  let mut coords := coords
  let mut failed := failed
  let mut stack : (Gen.engine.plan.BatchStack α) := ({ (default : (Gen.engine.plan.BatchStack α)) with axes := Array.replicate 4 default } : (Gen.engine.plan.BatchStack α))
  for exec in plan do
    let (step, inverse) := match exec with | Gen.engine.plan.Exec.Forward step => (some step, false) | Gen.engine.plan.Exec.Inverse step => (some step, true) | Gen.engine.plan.Exec.Affine _ => (none, false)
    match step.bind (fun (step'1 : (Gen.engine.Step α)) => step'1.stack_op inverse) with
    | some op =>
      let (t'3, t'4) := Gen.engine.plan.BatchStack.apply (α := α) stack op coords failed
      stack := t'3
      coords := t'4
      continue
    | _ =>
      pure ()
    match exec with
    | Gen.engine.plan.Exec.Forward step'5 =>
      let (t'8, t'9) := step'5.forward_batch coords failed
      coords := t'8
      failed := t'9
    | Gen.engine.plan.Exec.Inverse step'10 =>
      let (t'13, t'14) := step'10.inverse_batch coords failed
      coords := t'13
      failed := t'14
    | Gen.engine.plan.Exec.Affine affine =>
      for t'17 in Rs.rangeI 0 (Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size)) do
        let t'20 := t'17
        let failed'21 := Rs.idx failed t'17
        if failed'21.isNone = true then
          coords := Rs.setIdx coords t'20 (Gen.engine.plan.Affine.apply (α := α) affine (Rs.idx coords t'20))
  return (coords, failed)

end ProjModel

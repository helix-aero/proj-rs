-- Written by formal/extract from src/projections/failure_log.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.failure_log.s00
import ProjModel.Gen.engine.failure_log.s01
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.engine.failure_log.resolved_lefts {α : Type} [Num α] (steps : (Array (Gen.engine.PipeStep α))) : (Array Gen.engine.IoKind) := Id.run do
  let mut units := steps.map (fun (step : (Gen.engine.PipeStep α)) => (step.inner.input_kind, step.inner.output_kind))
  let left := fun (unit : (Gen.engine.IoKind × Gen.engine.IoKind)) (inverted : Bool) => if inverted = true then unit.2 else unit.1
  let right := fun (unit : (Gen.engine.IoKind × Gen.engine.IoKind)) (inverted : Bool) => if inverted = true then unit.1 else unit.2
  let whatever := fun (unit : (Gen.engine.IoKind × Gen.engine.IoKind)) => (decide (unit.1 = Gen.engine.IoKind.Any)) && (decide (unit.2 = Gen.engine.IoKind.Any))
  for index in (Rs.rangeI (0 : Int) (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Int.ofNat steps.size) - (1 : Int))))).reverse do
    if (whatever (Rs.idx units index)) = true then
      let next := Rs.idx units (index + (1 : Int))
      let (next_left, next_right) := (left next (Rs.idx steps (index + (1 : Int))).inverted, right next (Rs.idx steps (index + (1 : Int))).inverted)
      if (next_left ≠ next_right) ∨ (next_left ≠ Gen.engine.IoKind.Any) then
        units := Rs.setIdx units index (next_left, next_left)
  for index in Rs.rangeI (1 : Int) (Int.ofNat steps.size) do
    if (whatever (Rs.idx units index)) = true then
      let previous := Rs.idx units (index - (1 : Int))
      let (previous_left, previous_right) := (left previous (Rs.idx steps (index - (1 : Int))).inverted, right previous (Rs.idx steps (index - (1 : Int))).inverted)
      if (previous_left ≠ previous_right) ∨ (previous_right ≠ Gen.engine.IoKind.Any) then
        units := Rs.setIdx units index (previous_right, previous_right)
  return units.map (fun (unit : (Gen.engine.IoKind × Gen.engine.IoKind)) => unit.1)

@[nospecialize] def Gen.engine.failure_log.pipeline_failure {α : Type} [Num α] (steps : (Array (Gen.engine.PipeStep α))) (coord : (Gen.engine.Coord α)) (inverse_chain : Bool) : (Option String) := do
  let lefts := (Gen.engine.failure_log.resolved_lefts (α := α)) steps
  let order := if inverse_chain = true then ((Rs.rangeI (0 : Int) (Int.ofNat steps.size)).reverse.filter (fun (index : Int) => !(Rs.idx steps index).omit_inv)) else ((Rs.rangeI (0 : Int) (Int.ofNat steps.size)).filter (fun (index : Int) => !(Rs.idx steps index).omit_fwd))
  let mut stack := Gen.engine.PipelineStack.new (α := α)
  let mut coord'1 := coord
  for index in order do
    let step := Rs.idx steps index
    let inverse := decide (step.inverted ≠ inverse_chain)
    if ((¬ (inverse = true)) ∧ (¬ (((Gen.engine.failure_log.skips_prepare (α := α)) step.name) = true))) ∧ ((Rs.idx lefts index) = Gen.engine.IoKind.Angular) then
      match (Gen.engine.failure_log.gate (α := α)) coord'1 with
      | Gen.engine.failure_log.Gate.Pass =>
        pure ()
      | Gen.engine.failure_log.Gate.Logged text =>
        return (← some (step.name ++ ": " ++ text))
      | Gen.engine.failure_log.Gate.Silent =>
        return (← none)
    let mut t'2 : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := default
    if inverse = true then
      let t'5 := step.inner.inverse_in_pipeline coord'1 stack
      match t'5 with
      | .ok (t'3, t'4) =>
        stack := t'4
      | .error _ => pure ()
      t'2 := Except.map (fun x => x.1) t'5
    else
      let t'8 := step.inner.forward_in_pipeline coord'1 stack
      match t'8 with
      | .ok (t'6, t'7) =>
        stack := t'7
      | .error _ => pure ()
      t'2 := Except.map (fun x => x.1) t'8
    let mut t'9 : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := default
    if inverse = true then
      let t'12 := step.inner.inverse_in_pipeline coord'1 stack
      match t'12 with
      | .ok (t'10, t'11) =>
        stack := t'11
      | .error _ => pure ()
      t'9 := Except.map (fun x => x.1) t'12
    else
      let t'15 := step.inner.forward_in_pipeline coord'1 stack
      match t'15 with
      | .ok (t'13, t'14) =>
        stack := t'14
      | .error _ => pure ()
      t'9 := Except.map (fun x => x.1) t'15
    let t'16 ← t'9.toOption
    coord'1 := t'16
  none

@[nospecialize] def Gen.engine.failure_log.operation_failure {α : Type} [Num α] (name : String) (step : (Gen.engine.Step α)) (coord : (Gen.engine.Coord α)) : (Option String) := Id.run do
  if (((Gen.engine.failure_log.skips_prepare (α := α)) name) = true) ∨ (step.input_kind ≠ Gen.engine.IoKind.Angular) then
    return none
  match (Gen.engine.failure_log.gate (α := α)) coord with
  | Gen.engine.failure_log.Gate.Logged text =>
    return some (name ++ ": " ++ text)
  | Gen.engine.failure_log.Gate.Pass | Gen.engine.failure_log.Gate.Silent =>
    return none

end ProjModel

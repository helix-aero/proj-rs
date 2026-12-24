-- Written by formal/extract from src/projections/failure_log.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

inductive Gen.engine.failure_log.Gate where
  | Pass
  | Logged (f0 : String)
  | Silent
deriving Inhabited, Repr, DecidableEq

def Gen.engine.failure_log.gate {α : Type} [Num α] (coord : (Gen.engine.Coord α)) : Gen.engine.failure_log.Gate := Id.run do
  if (Num.abs coord.y) > (Rs.fracPi2 : α) then
    if (Num.eq coord.x (Num.infinity : α)) ∨ (Num.eq coord.y (Num.infinity : α)) then
      return Gen.engine.failure_log.Gate.Silent
    let beyond := if coord.y > (0.0 : α) then (decide ((coord.y - (Rs.fracPi2 : α)) > (Gen.engine.EPS_LAT (α := α) : α))) else (decide ((coord.y - (Rs.fracPi2 : α)) < (-(Gen.engine.EPS_LAT (α := α) : α))))
    if beyond = true then
      return Gen.engine.failure_log.Gate.Logged "Invalid latitude"
  if ((Num.abs coord.x) > (Num.pi : α)) ∧ ((Num.abs coord.x) > (10.0 : α)) then
    return Gen.engine.failure_log.Gate.Logged "Invalid longitude"
  if Num.eq coord.z (Num.infinity : α) then
    return Gen.engine.failure_log.Gate.Silent
  return Gen.engine.failure_log.Gate.Pass

def Gen.engine.failure_log.skips_prepare {α : Type} [Num α] (name : String) : Bool :=
  match name with | "unitconvert" | "axisswap" | "pipeline" => true | _ => false

def Gen.engine.failure_log.operation_failure {α : Type} [Num α] (name : String) (step : (Gen.engine.Step α)) (coord : (Gen.engine.Coord α)) : (Option String) := Id.run do
  if (((Gen.engine.failure_log.skips_prepare (α := α)) name) = true) ∨ (step.input_kind ≠ Gen.engine.IoKind.Angular) then
    return none
  match (Gen.engine.failure_log.gate (α := α)) coord with
  | Gen.engine.failure_log.Gate.Logged text =>
    return some (name ++ ": " ++ text)
  | Gen.engine.failure_log.Gate.Pass | Gen.engine.failure_log.Gate.Silent =>
    return none

def Gen.engine.failure_log.resolved_lefts {α : Type} [Num α] (steps : (Array (Gen.engine.PipeStep α))) : (Array Gen.engine.IoKind) := Id.run do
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

end ProjModel

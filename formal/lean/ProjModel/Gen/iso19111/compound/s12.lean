-- Written by formal/extract from src/iso19111/compound.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.bound_ops.s02
import ProjModel.Gen.iso19111.buildop.s11
import ProjModel.Gen.iso19111.compound.s00
import ProjModel.Gen.iso19111.compound.s02
import ProjModel.Gen.iso19111.compound.s05
import ProjModel.Gen.iso19111.compound.s06
import ProjModel.Gen.iso19111.derived.s03
import ProjModel.Gen.iso19111.derived.s11
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.iso19111.compound.chain {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) (extent : (Option (Gen.iso19111.model.ObjectDomain α))) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let t'1 := steps
  let part__2 := t'1
  if ((part__2.size = 1)) then
    let only := Rs.idx part__2 0
    return only
  else
    match t'1 with
    | _ =>
      pure ()
  let accuracy := (Gen.iso19111.compound.get_accuracy_of_steps (α := α)) steps
  let name := Rs.join (steps.map (Gen.iso19111.model.CoordinateOperation.name (α := α))) " + "
  let source := Option.map (fun x => x) ((Rs.getO steps 0).bind (Gen.iso19111.bound_ops.operation_source (α := α)))
  let target := Option.map (fun x => x) ((steps.back?).bind (Gen.iso19111.bound_ops.operation_target (α := α)))
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) name
  identified := ({ identified with domains := extent.toArray } : (Gen.iso19111.model.Identified α))
  let interpolation := Option.map (fun x => x) ((Gen.iso19111.buildop.concatenation_interpolation (α := α)) steps)
  return Gen.iso19111.model.CoordinateOperation.Concatenated ({ identified := identified, steps := steps.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => ({ operation := operation, reverse := false } : (Gen.iso19111.model.ConcatenatedStep α))), source := source, target := target, accuracy := if (decide (accuracy ≥ (0.0 : α))) then some ((Gen.iso19111.compound.stored_accuracy (α := α)) accuracy) else none, accuracy_text := none, version := none, computed_name := true, source_epoch := none, target_epoch := none, proj_based := none, interpolation := interpolation } : (Gen.iso19111.model.ConcatenatedOperation α))

def Gen.iso19111.compound.kept_steps {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  if (Int.ofNat operations.size) = (1 : Int) then
    return operations
  return (Gen.iso19111.derived.remove_consecutive_inverse (α := α)) ((Gen.iso19111.compound.flatten_steps (α := α)) operations)

def Gen.iso19111.compound.compute_metadata {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  let steps := (Gen.iso19111.compound.kept_steps (α := α)) operations
  let extent := (Gen.iso19111.derived.joint_extent (α := α)) steps
  if (extent.isNone = true) ∧ ((Gen.iso19111.factory.CoordinateOperationContext.disallows_empty_intersection (α := α) context) = true) then
    return none
  return some ((Gen.iso19111.compound.chain (α := α)) steps extent.join)

def Gen.iso19111.compound.compute_metadata_unchecked {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Gen.iso19111.model.CoordinateOperation α) :=
  (let steps := (Gen.iso19111.compound.kept_steps (α := α)) operations; let extent := ((Gen.iso19111.derived.joint_extent (α := α)) steps).join; (Gen.iso19111.compound.chain (α := α)) steps extent)

def Gen.iso19111.compound.concatenate_vertical_steps {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) (vertical : (Gen.iso19111.model.Crs α)) (geog : (Gen.iso19111.model.GeographicCRS α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let mut operation := (Gen.iso19111.compound.compute_metadata_unchecked (α := α)) steps
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut concatenated := concatenated
    concatenated := ({ concatenated with source := some vertical } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
    concatenated := ({ concatenated with target := some (Gen.iso19111.model.Crs.Geographic geog) } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  | _ =>
    pure ()
  return operation

def Gen.iso19111.compound.two_steps {α : Type} [Num α] (ops1 : (Array (Gen.iso19111.model.CoordinateOperation α))) (ops2 : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (res : (Array (Gen.iso19111.model.CoordinateOperation α))) (best : (α × Int)) : ((Array (Gen.iso19111.model.CoordinateOperation α)) × (α × Int)) := Id.run do
  let mut res := res
  let mut best := best
  let mut res2 : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let mut best2 := ((-1.0 : α), (0 : Int))
  for pass in Rs.rangeI (0 : Int) ((1 : Int) + 1) do
    if ¬ (res2.isEmpty = true) then
      break
    for op1 in ops1 do
      if ((pass = (0 : Int)) ∧ ((Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op1) = true)) ∨ (((Gen.iso19111.compound.is_ballpark_vertical (α := α)) op1) = true) then
        continue
      for op2 in ops2 do
        if ((pass = (0 : Int)) ∧ ((Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op2) = true)) ∨ (((Gen.iso19111.compound.is_ballpark_vertical (α := α)) op2) = true) then
          continue
        match (Gen.iso19111.compound.compute_metadata (α := α)) #[op1, op2] context with
        | some operation =>
          let accuracy := (Gen.iso19111.compound.get_accuracy (α := α)) operation
          let steps := (Gen.iso19111.compound.get_step_count (α := α)) operation
          if ((Gen.iso19111.compound.improves (α := α)) accuracy steps best2) = true then
            best2 := (accuracy, steps)
          res2 := res2.push operation
        | _ =>
          pure ()
  if ((Gen.iso19111.compound.improves (α := α)) best2.1 best2.2 best) = true then
    best := best2
    res := res2
  return (res, best)

end ProjModel

-- Written by formal/extract from src/iso19111/alternatives.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.alternatives.s01
import ProjModel.Gen.iso19111.alternatives.s03
import ProjModel.Gen.iso19111.alternatives.s04
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s02
import ProjModel.Gen.proj.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.alternatives.Item.pipeline {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Item α)) (grids : (Option (Gen.network.GridContext α))) : (Option (Gen.engine.Operation α)) :=
  self.operation.getD ((fun (_ : Unit) => self.definition.bind (fun (text : String) => (let create := fun (_ : Unit) => ((Gen.network.with_candidate_grids (α := α)) (fun (_ : Unit) => (Gen.engine.Operation.create (α := α)) text) : (Except Gen.engine.CreateError (Gen.engine.Operation α))); (match grids with | some grids'1 => ((Gen.network.with_context (α := α)) grids'1 create : (Except Gen.engine.CreateError (Gen.engine.Operation α))) | none => create ()).toOption))) ())

@[nospecialize] def Gen.iso19111.alternatives.Alternatives.transform {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) (coord : (Gen.engine.Coord α)) (way : Gen.proj.Direction) (log : (Array Gen.iso19111.alternatives.LogLine)) : (Except Gen.iso19111.alternatives.AlternativeError ((Gen.engine.Coord α) × (Array Gen.iso19111.alternatives.LogLine))) := do
  let mut log := log
  let point := Gen.iso19111.alternatives.Alternatives.box_point (α := α) self coord way
  let mut instantiability := if (self.policy = Gen.iso19111.alternatives.BestPolicy.Warn) ∧ (¬ (self.warn = true)) then Gen.iso19111.alternatives.Instantiability.InstantiableOnly else Gen.iso19111.alternatives.Instantiability.Any
  let mut excluded := #[none, none]
  for retry in Rs.rangeI (0 : Int) ((2 : Int) + 1) do
    let some best := Gen.iso19111.alternatives.Alternatives.suggest (α := α) self point excluded instantiability way
      | break
    if retry > (0 : Int) then
      let t'1 := Gen.iso19111.alternatives.Alternatives.lock_last_failure (α := α) self
      let failure := t'1
      match failure with
      | some text =>
        log := log.push ((Gen.iso19111.alternatives.LogLine.debug (α := α)) text)
      | _ =>
        pure ()
      log := log.push ((Gen.iso19111.alternatives.LogLine.debug (α := α)) "Did not result in valid result. Attempting a retry with another operation.")
    let item := Rs.idx self.items best
    if (Gen.iso19111.alternatives.Alternatives.current_index (α := α) self) ≠ (some best) then
      log := log.push ((Gen.iso19111.alternatives.LogLine.debug (α := α)) ("Using coordinate operation " ++ item.name))
    match Gen.iso19111.alternatives.Item.pipeline (α := α) item self.grids with
    | some operation =>
      match (Gen.iso19111.alternatives.apply (α := α)) operation coord way with
      | .ok result =>
        return (result, log)
      | .error Gen.engine.TransformError.NetworkUnavailable =>
        throw Gen.iso19111.alternatives.AlternativeError.Network
      | .error _ =>
        let t'5 := Gen.iso19111.alternatives.log_failure (α := α) operation coord way log
        log := t'5
    | _ =>
      pure ()
    match self.policy with
    | Gen.iso19111.alternatives.BestPolicy.Error =>
      throw (Gen.iso19111.alternatives.AlternativeError.MissingGrid item.grid_message)
    | Gen.iso19111.alternatives.BestPolicy.Warn =>
      let warned := self.warn
      if warned = true then
        log := log.push ((Gen.iso19111.alternatives.LogLine.debug (α := α)) (item.grid_message ++ (Gen.iso19111.alternatives.WARN_SUFFIX (α := α) : String)))
      instantiability := Gen.iso19111.alternatives.Instantiability.InstantiableOnly
    | Gen.iso19111.alternatives.BestPolicy.Discard =>
      pure ()
    if retry = (2 : Int) then
      break
    excluded := Rs.setIdx excluded retry (some best)
  let some (index, item) := (self.items.mapIdx fun k x => ((k : Int), x)).find? (fun ((_, item) : (Int × (Gen.iso19111.alternatives.Item α))) => item.grid_free)
    | throw Gen.iso19111.alternatives.AlternativeError.NoOperation
  if (Gen.iso19111.alternatives.Alternatives.current_index (α := α) self) ≠ (some index) then
    log := log.push ((Gen.iso19111.alternatives.LogLine.debug (α := α)) ("Using coordinate operation " ++ item.name ++ " as a fallback due to lack of more appropriate operations"))
  let some operation := Gen.iso19111.alternatives.Item.pipeline (α := α) item self.grids
    | throw Gen.iso19111.alternatives.AlternativeError.NoOperation
  let done := (Gen.iso19111.alternatives.apply (α := α)) operation coord way
  if done.toOption.isNone = true then
    let t'10 := Gen.iso19111.alternatives.log_failure (α := α) operation coord way log
    log := t'10
  let t'11 ← Except.mapError (fun (error : Gen.engine.TransformError) => if error = Gen.engine.TransformError.NonFinite then Gen.iso19111.alternatives.AlternativeError.NoOperation else (Gen.iso19111.alternatives.AlternativeError.Fallback error)) done
  return (t'11, log)

@[nospecialize] def Gen.iso19111.alternatives.Alternatives.forward_logged {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) (coord : (Gen.engine.Coord α)) (log : (Array Gen.iso19111.alternatives.LogLine)) : (Except Gen.iso19111.alternatives.AlternativeError ((Gen.engine.Coord α) × (Array Gen.iso19111.alternatives.LogLine))) := do
  let mut log := log
  let t'3 := Gen.iso19111.alternatives.Alternatives.transform (α := α) self coord Gen.proj.Direction.Forward log
  match t'3 with
  | .ok (t'1, t'2) =>
    log := t'2
  | .error _ => pure ()
  let t'4 ← Except.map (fun x => x.1) t'3
  return (t'4, log)

@[nospecialize] def Gen.iso19111.alternatives.Alternatives.forward {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) (coord : (Gen.engine.Coord α)) : (Except Gen.iso19111.alternatives.AlternativeError (Gen.engine.Coord α)) := do
  let t'3 := Gen.iso19111.alternatives.Alternatives.forward_logged (α := α) self coord #[]
  match t'3 with
  | .ok (t'1, t'2) =>
    pure ()
  | .error _ => pure ()
  Except.map (fun x => x.1) t'3

@[nospecialize] def Gen.iso19111.alternatives.Alternatives.inverse {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) (coord : (Gen.engine.Coord α)) : (Except Gen.iso19111.alternatives.AlternativeError (Gen.engine.Coord α)) := do
  let t'3 := Gen.iso19111.alternatives.Alternatives.transform (α := α) self coord Gen.proj.Direction.Inverse #[]
  match t'3 with
  | .ok (t'1, t'2) =>
    pure ()
  | .error _ => pure ()
  Except.map (fun x => x.1) t'3

@[nospecialize] def Gen.iso19111.alternatives.Alternatives.transform_logged {α : Type} [Num α] (self : (Gen.iso19111.alternatives.Alternatives α)) (coord : (Gen.engine.Coord α)) (way : Gen.proj.Direction) (log : (Array Gen.iso19111.alternatives.LogLine)) : (Except Gen.iso19111.alternatives.AlternativeError ((Gen.engine.Coord α) × (Array Gen.iso19111.alternatives.LogLine))) := do
  let mut log := log
  let t'3 := Gen.iso19111.alternatives.Alternatives.transform (α := α) self coord way log
  match t'3 with
  | .ok (t'1, t'2) =>
    log := t'2
  | .error _ => pure ()
  let t'4 ← Except.map (fun x => x.1) t'3
  return (t'4, log)

end ProjModel

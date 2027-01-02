-- Written by formal/extract from src/projections/gridshift/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.gridpath.s05
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s04
import ProjModel.Gen.network.s06
import ProjModel.Gen.projections.gridshift.s01
import ProjModel.Gen.projections.gridshift.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.missing_downloadable {α : Type} [Num α] (grids : String) : Bool :=
  (Rs.split grids (Rs.pChar ',')).any (fun (raw : String) => (let name := (Rs.stripPrefix raw (Rs.pChar '@')).getD raw; let bare := (!name.isEmpty) && (!(Rs.contains name (Rs.pAny #['/', '\\', ':']))); (bare && ((Gen.gridpath.resolve (α := α)) name).isNone) && ((Gen.network.decide_download (α := α)) name).isSome))

@[nospecialize] def Gen.projections.gridshift.deferred {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) (make : (Gen.engine.Params → (Gen.engine.Frame α) → String → (Except Gen.engine.CreateError (Gen.engine.Step α)))) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let t'1 ← (Gen.projections.gridshift.required_grids (α := α)) params
  let grids := t'1
  let defer_now := (Gen.network.grids_defer_at_creation (α := α)) && ((Gen.projections.gridshift.missing_downloadable (α := α)) grids)
  if ¬ (defer_now = true) then
    let t'2 := make params frame grids
    match t'2 with
    | .ok step =>
      return some step
    | .error error =>
      if ((((((Gen.projections.gridshift.is_grid_not_found (α := α)) error) = true) ∧ ((Gen.network.grids_may_be_deferred (α := α)) = true)) ∧ (((Gen.projections.gridshift.missing_downloadable (α := α)) grids) = true)) ∧ (¬ ((Gen.network.last_fetch_not_found (α := α)) = true))) then
        pure ()
      else
        match t'2 with
        | .error error =>
          throw error
        | _ =>
          throw default
    | _ =>
      match t'2 with
      | .error error =>
        throw error
      | _ =>
        throw default
  let t'3 ← make params frame "null"
  let placeholder := t'3
  return some (Gen.projections.gridshift.Deferred.toStep (α := α) ({ placeholder := placeholder, params := params, frame := frame, grids := grids, make := make, network := Gen.network.context (α := α), loaded := none, once := defer_now, failed := false } : (Gen.projections.gridshift.Deferred α)))

end ProjModel

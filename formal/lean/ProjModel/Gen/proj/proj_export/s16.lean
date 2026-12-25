-- Written by formal/extract from src/proj_export.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.normalize.s12
import ProjModel.Gen.proj.proj_export.s00
import ProjModel.Gen.proj.proj_export.s02
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj_iso.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.proj.proj_export.exportable_of {α : Type} [Num α] (proj : (Gen.proj.Proj α)) : (Option ((Gen.proj.proj_export.Exportable α) × (Gen.iso19111.factory.DatabaseContext α))) := do
  let t'1 ← (Gen.iso19111.factory.DatabaseContext.create (α := α)).toOption
  let db := t'1
  let t'2 := proj.body
  match t'2 with
  | Gen.proj.Body.Single =>
    pure ()
  | Gen.proj.Body.Native _ =>
    if (((Gen.proj.proj_export.has_crs_token (α := α)) proj.definition) = true) then
      pure ()
    else
      match t'2 with
      | Gen.proj.Body.Iso pipeline =>
        let t'6 ← (Gen.iso19111.normalize.normalize_for_visualization (α := α)) (Gen.proj_iso.IsoPipeline.chosen' (α := α) pipeline)
        let normalized := t'6
        return (← some (Gen.proj.proj_export.Exportable.Operation normalized, db))
      | Gen.proj.Body.Native _ =>
        return (← none)
      | _ =>
        return default
  | _ =>
    match t'2 with
    | Gen.proj.Body.Iso pipeline =>
      let t'9 ← (Gen.iso19111.normalize.normalize_for_visualization (α := α)) (Gen.proj_iso.IsoPipeline.chosen' (α := α) pipeline)
      let normalized := t'9
      return (← some (Gen.proj.proj_export.Exportable.Operation normalized, db))
    | Gen.proj.Body.Native _ =>
      return (← none)
    | _ =>
      return default
  let t'11 ← ((Gen.iso19111.json.create_from_user_input (α := α)) proj.definition db).toOption
  let crs := t'11
  some (Gen.proj.proj_export.Exportable.Crs crs, db)

end ProjModel

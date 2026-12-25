-- Written by formal/extract from src/api/crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.api.crs.s00
import ProjModel.Gen.api.crs.s01
import ProjModel.Gen.api.crs.s04
import ProjModel.Gen.api.crs.s05
import ProjModel.Gen.api.error
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s21
import ProjModel.Gen.iso19111.wkt.s04

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.api.crs.Crs.to_wkt {α : Type} [Num α] (self : (Gen.api.crs.Crs α)) (version : Gen.api.crs.WktVersion) : (Except Gen.api.error.Error String) := do
  let t'1 ← Gen.api.crs.Crs.database (α := α) self
  let db := t'1
  let mut formatter := Gen.iso19111.wkt.WktFormatter.with_database (α := α) ((Gen.iso19111.wkt.WktFormatter.create (α := α)) (Gen.api.crs.WktVersion.convention (α := α) version)) db
  let t'4 := Gen.iso19111.model.Crs.export_to_wkt (α := α) self.object formatter
  match t'4 with
  | .ok (t'2, t'3) =>
    formatter := t'3
  | .error _ => pure ()
  Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.api.error.Error.Export ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Except.map (fun x => x.1) t'4)

end ProjModel

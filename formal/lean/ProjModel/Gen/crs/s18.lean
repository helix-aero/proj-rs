-- Written by formal/extract from src/crs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s00
import ProjModel.Gen.engine.s00
import ProjModel.Gen.iso19111.alternatives.s00
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.select.s00
import ProjModel.Gen.iso19111.select.s01
import ProjModel.Gen.iso19111.select.s04
import ProjModel.Gen.iso19111.select.s17

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.crs.epsg_selection {α : Type} [Num α] (source : String) (target : String) : (Except Gen.engine.CreateError (Gen.iso19111.select.Selection α)) := do
  let code := fun (text : String) => Rs.okOr (Option.map (fun (code : Int) => "EPSG:" ++ (toString code)) ((Gen.crs.authority_code (α := α)) (Rs.trim text))) (Gen.engine.CreateError.Unsupported "authority string")
  let t'1 ← code source
  let t'2 ← code target
  Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.engine.CreateError.Unsupported "crs") ((Gen.iso19111.select.select_alternatives (α := α)) t'1 t'2 Gen.iso19111.alternatives.BestPolicy.Warn (Gen.iso19111.select.CandidateFilter.NONE (α := α) : (Gen.iso19111.select.CandidateFilter α)))

@[nospecialize] def Gen.crs.epsg_pipeline {α : Type} [Num α] (source : String) (target : String) : (Except Gen.engine.CreateError (String × Bool)) := do
  let t'1 ← (Gen.crs.epsg_selection (α := α)) source target
  match t'1 with
  | Gen.iso19111.select.Selection.Single (Gen.iso19111.select.BestOperation.Pipeline definition lat_or_northing_first _ _ false) =>
    return (definition, lat_or_northing_first)
  | Gen.iso19111.select.Selection.Single (Gen.iso19111.select.BestOperation.Pipeline _ _ _ _ _) =>
    throw (Gen.engine.CreateError.Unsupported "crs")
  | Gen.iso19111.select.Selection.Single (Gen.iso19111.select.BestOperation.MissingGrid _) | Gen.iso19111.select.Selection.Single (Gen.iso19111.select.BestOperation.Refused _) =>
    throw (Gen.engine.CreateError.Unsupported "grid")
  | Gen.iso19111.select.Selection.Several _ =>
    throw (Gen.engine.CreateError.Unsupported "area of use")

end ProjModel

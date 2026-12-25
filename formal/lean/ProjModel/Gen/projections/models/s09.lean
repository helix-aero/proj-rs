-- Written by formal/extract from src/projections/models/mod.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.network.s04
import ProjModel.Gen.network.s08
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projections.models.s06

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.read_resource {α : Type} [Num α] (name : String) : (Except Gen.engine.CreateError (Array Int)) := do
  let mut t'1 : (Array Int) := default
  match (Gen.projections.models.resolve (α := α)) name with
  | .ok path =>
    let t'2 ← Except.mapError (fun (_ : Gen.outside.IoError) => Gen.engine.CreateError.IllegalValue "file") ((Gen.network.read_file (α := α)) path)
    t'1 := t'2
  | _ =>
    let t'3 ← Rs.okOr ((Gen.network.fetch_missing (α := α)) name) (Gen.engine.CreateError.IllegalValue "file")
    t'1 := t'3
  let bytes := t'1
  if (Int.ofNat bytes.size) > (((100 : Int) * (1024 : Int)) * (1024 : Int)) then
    throw (Gen.engine.CreateError.IllegalValue "file")
  return bytes

end ProjModel

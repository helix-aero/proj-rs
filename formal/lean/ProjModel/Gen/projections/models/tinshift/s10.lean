-- Written by formal/extract from src/projections/models/tinshift.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.projections.models.s09
import ProjModel.Gen.projections.models.tinshift.s00
import ProjModel.Gen.projections.models.tinshift.s01
import ProjModel.Gen.projections.models.tinshift.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.tinshift.build {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let some file := (Gen.engine.Params.text (α := α) params "file").filter (fun (file : String) => !file.isEmpty)
    | throw ((Gen.engine.CreateError.missing (α := α)) "+file= should be specified.")
  let mut t'1 : (Gen.projections.models.tinshift.Tin α) := default
  if ((Gen.projections.models.tinshift.has_suffix (α := α)) file ".gpkg") = true then
    let t'2 ← Except.mapError (fun (_ : Gen.engine.CreateError) => if ((Rs.startsWith file (Rs.pStr "http://")) = true) ∨ ((Rs.startsWith file (Rs.pStr "https://")) = true) then ((Gen.engine.CreateError.file (α := α)) ("invalid file: Open of " ++ file ++ " failed")) else ((Gen.engine.CreateError.file (α := α)) "non existing file")) ((Gen.projections.models.read_resource (α := α)) file)
    let bytes := t'2
    let t'3 ← (Gen.projections.models.tinshift.load_gpkg (α := α)) bytes
    t'1 := t'3
  else
    let t'4 ← Except.mapError (fun (_ : Gen.engine.CreateError) => (Gen.engine.CreateError.file (α := α)) ("Cannot open " ++ file)) ((Gen.projections.models.read_resource (α := α)) file)
    let bytes := t'4
    if (Int.ofNat bytes.size) > (((100 : Int) * (1024 : Int)) * (1024 : Int)) then
      throw ((Gen.engine.CreateError.file (α := α)) ("File " ++ file ++ " too large"))
    let t'5 ← Except.mapError (fun (_ : Unit) => (Gen.engine.CreateError.file (α := α)) ("Cannot read " ++ file)) (Rs.fromUtf8 bytes)
    let text := t'5
    let t'6 ← Rs.okOr ((Gen.projections.models.tinshift.parse_json (α := α)) text) ((Gen.engine.CreateError.file (α := α)) "invalid model: not a TIN shift file")
    t'1 := t'6
  let tin := t'1
  return Gen.projections.models.tinshift.TinShift.toStep (α := α) ({ tin := tin, a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth } : (Gen.projections.models.tinshift.TinShift α))

end ProjModel

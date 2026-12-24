-- Written by formal/extract from src/projections/models/tinshift.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00
import ProjModel.Gen.projections.models.tinshift.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.models.tinshift.TinShift.forward {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Rs.okOr (Gen.projections.models.tinshift.Tin.apply (α := α) self.tin coord.x coord.y coord.z true) Gen.engine.TransformError.OutsideDomain
  let (x, y, z) := t'1
  return ({ x := x, y := y, z := z, t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.models.tinshift.TinShift.input_kind {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

def Gen.projections.models.tinshift.TinShift.inverse {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) := do
  let t'1 ← Rs.okOr (Gen.projections.models.tinshift.Tin.apply (α := α) self.tin coord.x coord.y coord.z false) Gen.engine.TransformError.OutsideDomain
  let (x, y, z) := t'1
  return ({ x := x, y := y, z := z, t := coord.t } : (Gen.engine.Coord α))

def Gen.projections.models.tinshift.TinShift.output_kind {α : Type} [Num α] (self : (Gen.projections.models.tinshift.TinShift α)) : Gen.engine.IoKind :=
  Gen.engine.IoKind.Any

opaque Gen.projections.models.tinshift.load_gpkg {α : Type} [Num α] (a0 : (Array Int)) : (Except Gen.engine.CreateError (Gen.projections.models.tinshift.Tin α))

def Gen.projections.models.tinshift.lookup_fid {α : Type} [Num α] (map : (Array (Int × Int))) (fid : Int) : (Except Gen.engine.CreateError Int) :=
  Rs.okOr (Option.map (fun ((_, index) : (Int × Int)) => index) (map.find? (fun ((key, _) : (Int × Int)) => decide (key = fid)))) (Gen.engine.CreateError.IllegalValue "file")

end ProjModel

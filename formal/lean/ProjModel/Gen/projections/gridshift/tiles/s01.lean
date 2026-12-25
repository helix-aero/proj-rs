-- Written by formal/extract from src/projections/gridshift/tiles.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.gridshift.tiles.with_tiles_watch {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → (Except Gen.engine.TransformError T'))) : ((Except Gen.engine.TransformError T') × Bool) :=
  (body (), false)

@[nospecialize] def Gen.projections.gridshift.tiles.with_tiles {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → (Except Gen.engine.TransformError T'))) : (Except Gen.engine.TransformError T') :=
  body ()

@[nospecialize] def Gen.projections.gridshift.tiles.read_samples {α : Type} [Num α] {T' : Type} [Inhabited T'] (body : (Unit → (Option T'))) : (Option T') :=
  ((Gen.projections.gridshift.tiles.with_tiles (α := α)) (fun (_ : Unit) => .ok (body ())) : (Except Gen.engine.TransformError (Option T'))).toOption.join

end ProjModel

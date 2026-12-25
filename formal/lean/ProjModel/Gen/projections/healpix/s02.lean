-- Written by formal/extract from src/projections/healpix.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.error
import ProjModel.Gen.projections.healpix.s00
import ProjModel.Gen.projections.healpix.s01
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.healpix.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let earth := frame.earth
  let ellipsoidal := decide (¬ Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) earth) (0.0 : α))
  let qp := if ellipsoidal = true then ((Gen.projmath.authalic_q (α := α)) (1.0 : α) (Gen.ellipsoid.Ellipsoid.e' (α := α) earth) (Gen.ellipsoid.Ellipsoid.one_es (α := α) earth)) else (2.0 : α)
  let mut frame'1 := frame
  if ellipsoidal = true then
    let t'2 ← Except.mapError (fun (_ : Gen.error.EllipsoidError) => Gen.engine.CreateError.IllegalValue "a") ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) ((Gen.ellipsoid.Ellipsoid.a' (α := α) earth) * (Num.sqrt ((0.5 : α) * qp))) (Gen.ellipsoid.Ellipsoid.es' (α := α) earth))
    frame'1 := ({ frame'1 with earth := t'2 } : (Gen.engine.Frame α))
  let mut t'3 : (Gen.projections.healpix.Healpix α) := default
  match name with
  | "healpix" =>
    let t'5 ← Gen.engine.Params.radians (α := α) params "rot_xy"
    t'3 := ({ rhealpix := false, north_square := (0 : Int), south_square := (0 : Int), rot := t'5.getD (0.0 : α), ellipsoidal := ellipsoidal, n := Gen.ellipsoid.Ellipsoid.n' (α := α) earth, e := Gen.ellipsoid.Ellipsoid.e' (α := α) earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth, one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) earth, qp := qp } : (Gen.projections.healpix.Healpix α))
  | "rhealpix" =>
    let t'7 ← (Gen.projections.healpix.square (α := α)) params "north_square"
    let t'8 ← (Gen.projections.healpix.square (α := α)) params "south_square"
    t'3 := ({ rhealpix := true, north_square := t'7, south_square := t'8, rot := (0.0 : α), ellipsoidal := ellipsoidal, n := Gen.ellipsoid.Ellipsoid.n' (α := α) earth, e := Gen.ellipsoid.Ellipsoid.e' (α := α) earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth, one_es := Gen.ellipsoid.Ellipsoid.one_es (α := α) earth, qp := qp } : (Gen.projections.healpix.Healpix α))
  | _ =>
    return none
  let kernel := t'3
  return some ((Gen.engine.classic_step (α := α)) frame'1 (Gen.projections.healpix.Healpix.toKernel (α := α) kernel))

end ProjModel

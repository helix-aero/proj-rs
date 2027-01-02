-- Written by formal/extract from src/projections/peirce.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.error
import ProjModel.Gen.projections.peirce.s00
import ProjModel.Gen.projections.peirce.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.peirce.PeirceQ.toKernel {α : Type} [Num α] (self : (Gen.projections.peirce.PeirceQ α)) : (Gen.engine.Kernel α) :=
  let base : (Gen.engine.Kernel α) := { (default : (Gen.engine.Kernel α)) with forward := Gen.projections.peirce.PeirceQ.forward (α := α) self, inverse := Gen.projections.peirce.PeirceQ.inverse (α := α) self }
  { base with gpu_kernel := Gen.engine.Kernel.gpu_kernel' (α := α) base }

@[nospecialize] def Gen.projections.peirce.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "peirce_q" then
    return none
  if ((Gen.engine.Params.flag (α := α) params "shape") = true) ∧ ((Gen.engine.Params.text (α := α) params "shape").isNone = true) then
    throw (Gen.engine.CreateError.IllegalValue "shape")
  let mut t'1 : Gen.projections.peirce.Shape := default
  match Gen.engine.Params.text (α := α) params "shape" with
  | none =>
    t'1 := Gen.projections.peirce.Shape.Diamond
  | some "square" =>
    t'1 := Gen.projections.peirce.Shape.Square
  | some "diamond" =>
    t'1 := Gen.projections.peirce.Shape.Diamond
  | some "nhemisphere" =>
    t'1 := Gen.projections.peirce.Shape.North
  | some "shemisphere" =>
    t'1 := Gen.projections.peirce.Shape.South
  | some "horizontal" =>
    t'1 := Gen.projections.peirce.Shape.Horizontal
  | some "vertical" =>
    t'1 := Gen.projections.peirce.Shape.Vertical
  | some _ =>
    throw (Gen.engine.CreateError.IllegalValue "shape")
  let shape := t'1
  let mut t'2 : α := default
  if shape = Gen.projections.peirce.Shape.Horizontal then
    let t'3 ← (Gen.projections.peirce.scroll_shift (α := α)) params "scrollx"
    t'2 := t'3
  else
    t'2 := (0.0 : α)
  let scrollx := t'2
  let mut t'4 : α := default
  if shape = Gen.projections.peirce.Shape.Vertical then
    let t'5 ← (Gen.projections.peirce.scroll_shift (α := α)) params "scrolly"
    t'4 := t'5
  else
    t'4 := (0.0 : α)
  let scrolly := t'4
  let mut frame'6 := frame
  let t'7 ← Except.mapError (fun (_ : Gen.error.EllipsoidError) => Gen.engine.CreateError.IllegalValue "a") ((Gen.ellipsoid.Ellipsoid.try_from_a_es (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) frame'6.earth) (0.0 : α))
  frame'6 := ({ frame'6 with earth := t'7 } : (Gen.engine.Frame α))
  frame'6 := ({ frame'6 with factor_es := (0.0 : α) } : (Gen.engine.Frame α))
  return some ((Gen.engine.classic_step (α := α)) frame'6 (Gen.projections.peirce.PeirceQ.toKernel (α := α) ({ shape := shape, scrollx := scrollx, scrolly := scrolly } : (Gen.projections.peirce.PeirceQ α))))

end ProjModel

-- Written by formal/extract from src/projections/webmerc_batch.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.context
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.error
import ProjModel.Gen.merc

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

def Gen.projections.webmerc_batch.CHUNK {α : Type} [Num α] : Int :=
  (256 : Int)

structure Gen.projections.webmerc_batch.WebMercStep (α : Type) where
  scalar : (Gen.engine.Step α)
  frame : (Gen.engine.Frame α)
  merc : (Gen.merc.Mercator α)
deriving Inhabited

def Gen.projections.webmerc_batch.WebMercStep.computes_height {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Bool :=
  self.scalar.computes_height

def Gen.projections.webmerc_batch.WebMercStep.forward {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  self.scalar.forward coord

def Gen.projections.webmerc_batch.WebMercStep.input_kind {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Gen.engine.IoKind :=
  self.scalar.input_kind

def Gen.projections.webmerc_batch.WebMercStep.inverse {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) (coord : (Gen.engine.Coord α)) : (Except Gen.engine.TransformError (Gen.engine.Coord α)) :=
  self.scalar.inverse coord

def Gen.projections.webmerc_batch.WebMercStep.output_kind {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : Gen.engine.IoKind :=
  self.scalar.output_kind

def Gen.projections.webmerc_batch.WebMercStep.toStep {α : Type} [Num α] (self : (Gen.projections.webmerc_batch.WebMercStep α)) : (Gen.engine.Step α) where
  forward := Gen.projections.webmerc_batch.WebMercStep.forward (α := α) self
  inverse := Gen.projections.webmerc_batch.WebMercStep.inverse (α := α) self
  input_kind := Gen.projections.webmerc_batch.WebMercStep.input_kind (α := α) self
  output_kind := Gen.projections.webmerc_batch.WebMercStep.output_kind (α := α) self
  computes_height := Gen.projections.webmerc_batch.WebMercStep.computes_height (α := α) self

def Gen.projections.webmerc_batch.wrap {α : Type} [Num α] (frame : (Gen.engine.Frame α)) (scalar : (Gen.engine.Step α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  if frame.over = true then
    return scalar
  let t'1 ← Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.CreateError.IllegalValue "a") ((Gen.merc.Mercator.try_sphere (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth) (0.0 : α) (1.0 : α) (0.0 : α) (0.0 : α))
  let merc := t'1
  return Gen.projections.webmerc_batch.WebMercStep.toStep (α := α) ({ scalar := scalar, frame := frame, merc := merc } : (Gen.projections.webmerc_batch.WebMercStep α))

end ProjModel

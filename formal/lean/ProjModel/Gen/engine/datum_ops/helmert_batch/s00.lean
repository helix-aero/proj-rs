-- Written by formal/extract from src/projections/helmert_batch.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.engine.datum_ops.helmert_batch.Fixed (α : Type) where
  matrix : (Array (Array α))
  factor : α
  translation : (Array α)
  reference : (Array α)
deriving Inhabited

@[nospecialize] def Gen.engine.datum_ops.helmert_batch.CHUNK {α : Type} [Num α] : Int :=
  (256 : Int)

@[nospecialize] def Gen.engine.datum_ops.helmert_batch.Fixed.forward {α : Type} [Num α] (self : (Gen.engine.datum_ops.helmert_batch.Fixed α)) (x : α) (y : α) (z : α) : (α × α × α) :=
  (let m := self.matrix; let (u, v, w) := (x - (Rs.idx self.reference (0 : Int)), y - (Rs.idx self.reference (1 : Int)), z - (Rs.idx self.reference (2 : Int))); let rotated := ((((Rs.idx (Rs.idx m (0 : Int)) (0 : Int)) * u) + ((Rs.idx (Rs.idx m (0 : Int)) (1 : Int)) * v)) + ((Rs.idx (Rs.idx m (0 : Int)) (2 : Int)) * w), (((Rs.idx (Rs.idx m (1 : Int)) (0 : Int)) * u) + ((Rs.idx (Rs.idx m (1 : Int)) (1 : Int)) * v)) + ((Rs.idx (Rs.idx m (1 : Int)) (2 : Int)) * w), (((Rs.idx (Rs.idx m (2 : Int)) (0 : Int)) * u) + ((Rs.idx (Rs.idx m (2 : Int)) (1 : Int)) * v)) + ((Rs.idx (Rs.idx m (2 : Int)) (2 : Int)) * w)); ((self.factor * rotated.1) + (Rs.idx self.translation (0 : Int)), (self.factor * rotated.2.1) + (Rs.idx self.translation (1 : Int)), (self.factor * rotated.2.2) + (Rs.idx self.translation (2 : Int))))

@[nospecialize] def Gen.engine.datum_ops.helmert_batch.Fixed.inverse {α : Type} [Num α] (self : (Gen.engine.datum_ops.helmert_batch.Fixed α)) (x : α) (y : α) (z : α) : (α × α × α) :=
  (let m := self.matrix; let u := (x - (Rs.idx self.translation (0 : Int))) / self.factor; let v := (y - (Rs.idx self.translation (1 : Int))) / self.factor; let w := (z - (Rs.idx self.translation (2 : Int))) / self.factor; (((((Rs.idx (Rs.idx m (0 : Int)) (0 : Int)) * u) + ((Rs.idx (Rs.idx m (1 : Int)) (0 : Int)) * v)) + ((Rs.idx (Rs.idx m (2 : Int)) (0 : Int)) * w)) + (Rs.idx self.reference (0 : Int)), ((((Rs.idx (Rs.idx m (0 : Int)) (1 : Int)) * u) + ((Rs.idx (Rs.idx m (1 : Int)) (1 : Int)) * v)) + ((Rs.idx (Rs.idx m (2 : Int)) (1 : Int)) * w)) + (Rs.idx self.reference (1 : Int)), ((((Rs.idx (Rs.idx m (0 : Int)) (2 : Int)) * u) + ((Rs.idx (Rs.idx m (1 : Int)) (2 : Int)) * v)) + ((Rs.idx (Rs.idx m (2 : Int)) (2 : Int)) * w)) + (Rs.idx self.reference (2 : Int))))

structure Gen.engine.datum_ops.helmert_batch.Forward (α : Type) where
  f0 : (Gen.engine.datum_ops.helmert_batch.Fixed α)
deriving Inhabited

@[nospecialize] def Gen.engine.datum_ops.helmert_batch.Forward.point {α : Type} [Num α] (self : (Gen.engine.datum_ops.helmert_batch.Forward α)) (x : α) (y : α) (z : α) : (α × α × α) :=
  Gen.engine.datum_ops.helmert_batch.Fixed.forward (α := α) self.f0 x y z

structure Gen.engine.datum_ops.helmert_batch.Inverse (α : Type) where
  f0 : (Gen.engine.datum_ops.helmert_batch.Fixed α)
deriving Inhabited

@[nospecialize] def Gen.engine.datum_ops.helmert_batch.Inverse.point {α : Type} [Num α] (self : (Gen.engine.datum_ops.helmert_batch.Inverse α)) (x : α) (y : α) (z : α) : (α × α × α) :=
  Gen.engine.datum_ops.helmert_batch.Fixed.inverse (α := α) self.f0 x y z

end ProjModel

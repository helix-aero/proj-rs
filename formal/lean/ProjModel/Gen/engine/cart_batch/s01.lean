-- Written by formal/extract from src/projections/cart_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.engine.cart_batch.s00
import ProjModel.Gen.engine.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[noinline, nospecialize] def Gen.engine.cart_batch.forward.hit {α : Type} [Num α] (a0 : (Gen.engine.CartStep α)) (a1 : (Array (Gen.engine.Coord α))) (a2 : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) :=
  dbgTrace "opaque engine::cart_batch::forward" fun _ => default
@[implemented_by Gen.engine.cart_batch.forward.hit] opaque Gen.engine.cart_batch.forward {α : Type} [Num α] (a0 : (Gen.engine.CartStep α)) (a1 : (Array (Gen.engine.Coord α))) (a2 : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError)))

@[noinline, nospecialize] def Gen.engine.cart_batch.inverse.hit {α : Type} [Num α] (a0 : (Gen.engine.CartStep α)) (a1 : (Array (Gen.engine.Coord α))) (a2 : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError))) :=
  dbgTrace "opaque engine::cart_batch::inverse" fun _ => default
@[implemented_by Gen.engine.cart_batch.inverse.hit] opaque Gen.engine.cart_batch.inverse {α : Type} [Num α] (a0 : (Gen.engine.CartStep α)) (a1 : (Array (Gen.engine.Coord α))) (a2 : (Array (Option Gen.engine.TransformError))) : ((Array (Gen.engine.Coord α)) × (Array (Option Gen.engine.TransformError)))

@[nospecialize] def Gen.engine.cart_batch.Forward.point {α : Type} [Num α] (self : (Gen.engine.cart_batch.Forward α)) (lam : α) (phi : α) (height : α) : (α × α × α) :=
  (Gen.engine.geodetic_to_cartesian (α := α)) self.f0 lam phi height

@[nospecialize] def Gen.engine.cart_batch.Inverse.point {α : Type} [Num α] (self : (Gen.engine.cart_batch.Inverse α)) (x : α) (y : α) (z : α) : (α × α × α) :=
  (Gen.engine.cartesian_to_geodetic (α := α)) self.f0 x y z

end ProjModel

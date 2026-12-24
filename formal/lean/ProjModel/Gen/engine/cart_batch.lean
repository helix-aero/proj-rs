-- Written by formal/extract from src/projections/cart_batch.rs. Do not edit.
import ProjModel.Text
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.engine.cart_batch

structure Forward (α : Type) where
  f0 : (Gen.ellipsoid.Ellipsoid α)
deriving Inhabited

def Forward.point {α : Type} [Num α] (self : (Gen.engine.cart_batch.Forward α)) (lam : α) (phi : α) (height : α) : (α × α × α) :=
  (Gen.engine.geodetic_to_cartesian (α := α)) self.f0 lam phi height

structure Inverse (α : Type) where
  f0 : (Gen.ellipsoid.Ellipsoid α)
deriving Inhabited

def Inverse.point {α : Type} [Num α] (self : (Gen.engine.cart_batch.Inverse α)) (x : α) (y : α) (z : α) : (α × α × α) :=
  (Gen.engine.cartesian_to_geodetic (α := α)) self.f0 x y z

end Gen.engine.cart_batch

end ProjModel

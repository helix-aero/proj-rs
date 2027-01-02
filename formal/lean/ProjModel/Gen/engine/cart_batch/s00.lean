-- Written by formal/extract from src/projections/cart_batch.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.ellipsoid

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.engine.cart_batch.Forward (α : Type) where
  f0 : (Gen.ellipsoid.Ellipsoid α)
deriving Inhabited

structure Gen.engine.cart_batch.Inverse (α : Type) where
  f0 : (Gen.ellipsoid.Ellipsoid α)
deriving Inhabited

end ProjModel

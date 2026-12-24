-- Written by formal/extract from src/projections/gnom.rs. Do not edit.
import ProjModel.Base
import ProjModel.Gen.geodesic

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace ProjModel

namespace Gen.projections.gnom

def extra_keys {α : Type} [Num α] (name : String) : (Option (Array String)) :=
  if name = "gnom" then (some #[]) else none

def EPS10 {α : Type} [Num α] : α :=
  (1.0e-10 : α)

inductive Mode where
  | North
  | South
  | Equator
  | Oblique
deriving Inhabited, Repr, DecidableEq
def Mode.toIdx : Mode → Int
  | .North => 0
  | .South => 1
  | .Equator => 2
  | .Oblique => 3

structure Gnom (α : Type) where
  mode : Gen.projections.gnom.Mode
  sinph0 : α
  cosph0 : α
  phi0 : α
  geodesic : (Option (Gen.geodesic.Geodesic α))
deriving Inhabited

end Gen.projections.gnom

end ProjModel

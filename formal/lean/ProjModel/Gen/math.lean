-- Written by formal/extract from src/math.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projmath

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

structure Gen.math.Phi2Error where
deriving Inhabited, Repr, DecidableEq

@[nospecialize] def Gen.math.Phi2Error.fmt {α : Type} [Num α] (self : Gen.math.Phi2Error) (f : String) : (Except Unit String) := do
  let mut f := f
  let t'1 := f
  f := f ++ "inverse isometric latitude did not converge"
  .ok ()
  return f

@[nospecialize] def Gen.math.phi2 {α : Type} [Num α] (ts : α) (e : α) : (Except Gen.math.Phi2Error α) :=
  Except.mapError (fun (() : Unit) => Gen.math.Phi2Error.mk) ((Gen.projmath.phi2 (α := α)) ts e)

end ProjModel

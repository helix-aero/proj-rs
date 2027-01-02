-- Written by formal/extract from src/simd/math.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.outside.s00
import ProjModel.Gen.outside.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.simd.math.sinh_exponential {α : Type} [Num α] (a : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  (let k := fun value => Gen.outside.Packet.splat_like (α := α) a value; let e := Gen.outside.Packet.exp (α := α) a; Gen.outside.Packet.mul (α := α) (k (0.5 : α)) (Gen.outside.Packet.sub (α := α) e (Gen.outside.Packet.div (α := α) (k (1.0 : α)) e)))

end ProjModel

-- Written by formal/extract from src/gpu/shader.rs. Do not edit.
import ProjModel.World

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.gpu.shader.split {α : Type} [Num α] (value : α) : (α × α) :=
  (let hi := Num.toF32 value; let lo := Num.toF32 (value - hi); (hi, lo))

inductive Gen.gpu.shader.Product where
  | Fma
  | Dekker
deriving Inhabited, Repr, DecidableEq
def Gen.gpu.shader.Product.toIdx : Gen.gpu.shader.Product → Int
  | .Fma => 0
  | .Dekker => 1

@[nospecialize] def Gen.gpu.shader.factorial {α : Type} [Num α] (n : Int) : α :=
  ((Rs.rangeI (1 : Int) (n + 1)).map (fun x => (Num.ofInt x : α))).foldl (fun p x => p * x) (1.0 : α)

@[nospecialize] def Gen.gpu.shader.split3 {α : Type} [Num α] (high : α) (low : α) : (α × α × α) :=
  (let first := Num.toF32 high; let rest := high - first; let second := Num.toF32 rest; let third := Num.toF32 ((rest - second) + low); (first, second, third))

end ProjModel

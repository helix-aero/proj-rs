import ProjProofs.Reals
import ProjModel.Gen.engine.s01

/-! `refuse_infinite` over the reals: no real number is infinite, so the steps go on. What the code does with an
infinite coordinate is proved on the bits by Kani (`formal/kani`). -/

namespace ProjModel

open Gen.engine

theorem num_refuse_infinite (c : Coord ℝ) : refuse_infinite c = .ok () := by
  simp [refuse_infinite, pure, Except.pure]

theorem num_refuse_infinite_then {β : Type} (c : Coord ℝ) (g : Unit → Except TransformError β) :
    (refuse_infinite c >>= g) = g () := by
  rw [num_refuse_infinite]; rfl

end ProjModel

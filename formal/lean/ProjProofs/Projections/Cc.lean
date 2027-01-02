import ProjProofs.Reals
import ProjModel.Gen.projections.simple.s01
import ProjModel.Gen.projections.simple.s02

/-! # `cc`: the central cylindrical projection -/

namespace ProjModel.Gen.projections.simple

/-- Wherever `cc` answers, its inverse gives the point back. -/
theorem Cc.round_trip (self : Cc) (lam phi x y : ℝ) (h : |phi| < Real.pi / 2)
    (ok : Cc.forward self lam phi = .ok (x, y)) : Cc.inverse self x y = .ok (lam, phi) := by
  unfold Cc.forward at ok
  split at ok
  · cases ok
  · cases ok
    have := abs_lt.mp h
    simp only [Cc.inverse, num_atan, num_tan]
    rw [Real.arctan_tan (by linarith) (by linarith)]

end ProjModel.Gen.projections.simple

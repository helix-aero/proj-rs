import ProjProofs.Projections.Globe
import ProjProofs.LemmasB
import ProjModel.Gen.projections.rouss.s01
import ProjModel.Gen.projections.rouss.s02

/-! # `rouss`: the symmetry of the inverse -/

namespace ProjModel.Gen.projections.rouss

open Real LemmasB

/-- The inverse is symmetric about the central meridian: changing the sign of `x` changes the sign of the longitude and
keeps the latitude, errors included. -/
theorem Rouss.inverse_neg (self : Rouss ℝ) (x y : ℝ) :
    Rouss.inverse self (-x) y = (Rouss.inverse self x y).map fun p => (-p.1, p.2) := by
  unfold Rouss.inverse
  simp only [bind, Except.bind, pure, Except.pure]
  num_goal
  generalize (1.0 : ℝ) = one
  simp only [neg_div, neg_mul_neg]
  simp only [neg_mul]
  generalize Mdist.inverse (α := ℝ) _ _ = m
  cases m with
  | error e => rfl
  | ok phi => simp only [neg_mul, neg_div]; exact globe.on_globe_neg _ _

end ProjModel.Gen.projections.rouss

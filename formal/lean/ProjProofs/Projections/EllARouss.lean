import ProjProofs.LemmasB
import ProjModel.Gen.projections.rouss.s02

/-! # `rouss`: the origin and the symmetry about the central meridian -/

namespace ProjModel.Gen.projections.rouss

open Real LemmasB

/-- `+proj=rouss`: the point `(0, lat_0)` goes exactly to `(0, 0)`, since `build` takes `s0` from the same meridian
distance as the forward. -/
theorem build_origin (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) :
    ∃ o : Rouss ℝ, build "rouss" params frame =
        .ok (some (Gen.engine.classic_step frame (Rouss.toKernel o))) ∧ o.k0 = frame.k0 ∧ o.es = frame.earth.es ∧
      Rouss.forward o 0 frame.phi0 = .ok (0, 0) := by
  unfold build
  simp only [ne_eq, not_true_eq_false, ite_false, pure_bind]
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  unfold Rouss.forward
  num_goal
  simp only [sub_self, mul_zero, zero_mul, zero_div, add_zero]

/-- The forward is symmetric about the central meridian: the easting changes sign with the longitude, the northing does
not. -/
theorem Rouss.forward_neg (self : Rouss ℝ) (lam phi x y : ℝ) (ok : Rouss.forward self lam phi = .ok (x, y)) :
    Rouss.forward self (-lam) phi = .ok (-x, y) := by
  unfold Rouss.forward at ok ⊢
  num_at ok
  num_goal
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok ⊢
  obtain ⟨hx, hy⟩ := ok
  constructor
  · rw [← hx]; ring
  · rw [← hy]; ring

end ProjModel.Gen.projections.rouss

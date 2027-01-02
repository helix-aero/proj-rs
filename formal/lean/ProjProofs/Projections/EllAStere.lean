import ProjProofs.LemmasB
import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.stere.s02

/-! # `stere`: what `build` stores -/

namespace ProjModel.Gen.projections.stere

open Real LemmasB

/-- The polar constant of the sphere, for a latitude of true scale in `[0, π/2]`, is positive. -/
theorem akm1_polar_sphere_pos {t k0 : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π / 2) (hk : 0 < k0) :
    0 < if 1e-10 ≤ |t - π / 2| then cos t / tan (π / 4 - 1 / 2 * t) else 2 * k0 := by
  split
  · rename_i h
    have : t < π / 2 := lt_of_le_of_ne h1 fun e => by rw [e, sub_self, abs_zero] at h; norm_num at h
    exact div_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], this⟩)
      (tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith [pi_pos]))
  · linarith

/-- `+proj=stere` on the sphere: all four modes hold the constants that the round trip assumes. -/
theorem build_sphere (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (ts : Option ℝ)
    (hr : Gen.engine.Params.radians params "lat_ts" = .ok ts) (hes : frame.earth.es = 0) (hp : |frame.phi0| ≤ π / 2)
    (hk : 0 < frame.k0) (ht : |ts.getD (π / 2)| ≤ π / 2) :
    ∃ o : Stere ℝ, build "stere" params frame = .ok (some (Gen.engine.classic_step frame (Stere.toKernel o))) ∧
      o.ellips = false ∧ 0 < o.akm1 ∧ o.phi0 = frame.phi0 ∧
      (o.mode = .Oblique → |o.phi0| < π / 2 ∧ o.sinph0 = sin o.phi0 ∧ o.cosph0 = cos o.phi0) := by
  unfold build origin_stere
  simp only [hr, bind, Except.bind, pure, Except.pure]
  num_goal
  simp only [Gen.ellipsoid.Ellipsoid.es', hes, show (0.0 : ℝ) = 0 by norm_num, not_true_eq_false, decide_false,
    Bool.false_eq_true, ite_false, EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, show (2.0 : ℝ) = 2 by norm_num,
    show (0.5 : ℝ) = 1 / 2 by norm_num, fracPi2_real, fracPi4_real, show ¬ ("stere" = "ups") by decide, ge_iff_le]
  by_cases hpole : |(|frame.phi0|) - π / 2| < 1e-10
  · simp only [if_pos hpole]
    by_cases hs : frame.phi0 < 0
    · simp only [if_pos hs]
      exact ⟨_, rfl, rfl, akm1_polar_sphere_pos (abs_nonneg _) ht hk, rfl, fun h => Mode.noConfusion h⟩
    · simp only [if_neg hs]
      exact ⟨_, rfl, rfl, akm1_polar_sphere_pos (abs_nonneg _) ht hk, rfl, fun h => Mode.noConfusion h⟩
  · simp only [if_neg hpole]
    by_cases ho : |frame.phi0| > 1e-10
    · simp only [if_pos ho]
      have hlt : |frame.phi0| < π / 2 :=
        lt_of_le_of_ne hp fun e => hpole (by rw [e, sub_self, abs_zero]; norm_num)
      exact ⟨_, rfl, rfl, by dsimp only; linarith, rfl, fun _ => ⟨hlt, rfl, rfl⟩⟩
    · simp only [if_neg ho]
      exact ⟨_, rfl, rfl, by dsimp only; linarith, rfl, fun h => Mode.noConfusion h⟩

end ProjModel.Gen.projections.stere

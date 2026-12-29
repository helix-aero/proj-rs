import ProjProofs.Projections.Omerc
import ProjProofs.Core.Projmath
import ProjProofs.LemmasC
import ProjModel.Gen.projections.omerc.s02

/-! # `omerc`: whatever `build` accepts, its constants are those the inverse assumes -/

namespace ProjModel.Gen.projections.omerc

open Real LemmasB ProjModel.LotC

theorem ite_elim {β : Type} {c : Prop} [Decidable c] {a b r : β} {P : Prop} (h1 : c → a = r → P) (h2 : ¬c → b = r → P) :
    ite c a b = r → P := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

set_option maxHeartbeats 2000000 in
/-- On every path of `build` (azimuth, rectified angle or two points), the step built satisfies `Omerc.Built`, the
hypothesis of `Omerc.back`. -/
theorem build_built (name : String) (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ)
    (es0 : 0 ≤ frame.earth.es) (es1 : frame.earth.es < 1) (hp : |frame.phi0| < π / 2) (hk : 0 < frame.k0)
    (step : Gen.engine.Step ℝ) (ok : build name params frame = .ok (some step)) :
    ∃ o : Omerc ℝ, ∃ lam0 : ℝ,
      step = Gen.engine.classic_step { frame with lam0 := lam0 } (Omerc.toKernel o) ∧ o.Built := by
  have hone : 0 < 1 - frame.earth.es := by linarith
  have hcom := sqrt_pos.mpr hone
  have hcos : 0 < cos frame.phi0 := cos_pos' hp
  have hcon : 0 < 1 - frame.earth.es * sin frame.phi0 * sin frame.phi0 := by
    have := sin_sq_le_one frame.phi0
    nlinarith [sq_nonneg (sin frame.phi0)]
  set bq := √(1 + frame.earth.es * (cos frame.phi0 * cos frame.phi0) * (cos frame.phi0 * cos frame.phi0) /
    (1 - frame.earth.es)) with hbq
  have hb : 0 < bq := by
    refine sqrt_pos.mpr ?_
    have : 0 ≤ frame.earth.es * (cos frame.phi0 * cos frame.phi0) * (cos frame.phi0 * cos frame.phi0) /
        (1 - frame.earth.es) :=
      div_nonneg (mul_nonneg (mul_nonneg es0 (mul_self_nonneg _)) (mul_self_nonneg _)) hone.le
    linarith
  set dq := bq * √(1 - frame.earth.es) /
    (cos frame.phi0 * √(1 - frame.earth.es * sin frame.phi0 * sin frame.phi0)) with hdq
  have hd : 0 < dq := div_pos (mul_pos hb hcom) (mul_pos hcos (sqrt_pos.mpr hcon))
  have ht : 0 < Gen.projmath.tsfn frame.phi0 (sin frame.phi0) frame.earth.e := by
    obtain ⟨l, u⟩ := abs_lt.mp hp
    rw [Gen.projmath.tsfn_eq hp]
    exact mul_pos (exp_pos _) (tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith))
  have hsq : √(dq * dq - 1) < dq := by rw [sqrt_lt' hd]; nlinarith
  have hsq0 := sqrt_nonneg (dq * dq - 1)
  have hpow := rpow_pos_of_pos ht bq
  have he1 := mul_pos (show (0 : ℝ) < 0 + dq by linarith) hpow
  have he2 := mul_pos (show 0 < √(dq * dq - 1) + dq by linarith) hpow
  have he3 := mul_pos (show 0 < -√(dq * dq - 1) + dq by linarith) hpow
  have ha : 0 < bq * frame.k0 * √(1 - frame.earth.es) / (1 - frame.earth.es * sin frame.phi0 * sin frame.phi0) :=
    div_pos (mul_pos (mul_pos hb hk) hcom) hcon
  have key : ∀ (a b e : ℝ), 0 < a → 0 < b → 0 < e → ∀ (g r : ℝ) (vn vs u : ℝ) (nr : Bool) (ecc : ℝ),
      Omerc.Built ⟨a, b, e, a * (1 / b), 1 / (a * (1 / b)), 1 / b, sin g, cos g, sin r, cos r, vn, vs, u, nr, ecc⟩ :=
    fun a b e ha hb he g r _ _ _ _ _ => ⟨hb, he, (mul_pos ha (one_div_pos.mpr hb)).ne', rfl, rfl,
      sin_sq_add_cos_sq g, fun _ => sin_sq_add_cos_sq r⟩
  have one : (1.0 : ℝ) = 1 := by norm_num
  have zero : (0.0 : ℝ) = 0 := by norm_num
  unfold build at ok
  split at ok
  · simp only [pure, Except.pure] at ok; cases ok
  simp only [pure_bind, Gen.ellipsoid.Ellipsoid.one_es, Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.e'] at ok
  num_at ok
  simp only [one, zero, ← hbq, ← hdq] at ok
  revert ok
  repeat'
    first
    | (refine ite_elim (fun _ => ?_) (fun _ => ?_))
    | split
  all_goals intro ok
  all_goals
    try simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.ok.injEq,
      Option.some.injEq, reduceCtorEq] at ok
  all_goals
    subst ok
    refine ⟨_, _, rfl, ?_⟩
    first
    | exact key _ _ _ ha hb he1 _ _ _ _ _ _ _
    | exact key _ _ _ ha hb he2 _ _ _ _ _ _ _
    | exact key _ _ _ ha hb he3 _ _ _ _ _ _ _
    | exact key _ _ _ hk (one_div_pos.mpr hcom) one_pos _ _ _ _ _ _ _

end ProjModel.Gen.projections.omerc

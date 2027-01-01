import ProjProofs.Projections.Globe
import ProjProofs.LemmasB
import ProjProofs.Core.ProjmathSeries
import ProjModel.Gen.projections.imw_p.s01
import ProjModel.Gen.projections.imw_p.s02

/-! # `imw_p`: the international map of the world -/

namespace ProjModel.Gen.projections.imw_p

open Real LemmasB

/-- The equator is drawn as a horizontal straight line, at the ordinate the meridian scale gives it. PROJ 9.9.1 puts it at
ordinate 0 whatever the standard parallels, away from the parallels around it. -/
theorem Imw.equator (self : Imw ℝ) (lam x y : ℝ) (hs : self.meridian.to_mu.size ≤ Rs.loopFuel)
    (ok : Imw.forward self lam 0 = .ok (x, y)) : y = self.p_coeff := by
  have flat : |(0 : ℝ)| < FLAT := by rw [abs_zero]; show (0 : ℝ) < 1.0e-5; norm_num
  have m0 : Gen.projmath.Meridian.forward self.meridian 0 = 0 := by
    unfold Gen.projmath.Meridian.forward
    num_goal
    rw [Gen.projmath.auxlat_equator _ hs, mul_zero]
  unfold Imw.forward Imw.locate at ok
  num_at ok
  simp only [Id.run, pure, flat, ite_true, m0, tan_zero, mul_zero, zero_mul, add_zero, Except.ok.injEq,
    Prod.mk.injEq] at ok
  exact ok.2.symm

/-- With a standard parallel on the equator, the equator is true to scale. -/
theorem Imw.equator_scale (self : Imw ℝ) (lam : ℝ) (hs : self.meridian.to_mu.size ≤ Rs.loopFuel)
    (hm : self.mode = .Phi1Zero) (h0 : self.p_coeff = 0) : Imw.forward self lam 0 = .ok (lam, 0) := by
  have flat : |(0 : ℝ)| < FLAT := by rw [abs_zero]; show (0 : ℝ) < 1.0e-5; norm_num
  have m0 : Gen.projmath.Meridian.forward self.meridian 0 = 0 := by
    unfold Gen.projmath.Meridian.forward
    num_goal
    rw [Gen.projmath.auxlat_equator _ hs, mul_zero]
  unfold Imw.forward Imw.locate
  num_goal
  simp only [Id.run, pure, flat, ite_true, m0, hm, h0, tan_zero, mul_zero, zero_mul, add_zero, sub_self]

/-- `standard_parallel` places a point of a standard parallel on its circle, of radius `N cot φ`. -/
theorem standard_circle (es phi lam : ℝ) :
    (standard_parallel es phi lam).1 ^ 2 + ((standard_parallel es phi lam).2.2.2 - (standard_parallel es phi lam).2.1) ^ 2 =
      (standard_parallel es phi lam).2.2.2 ^ 2 := by
  unfold standard_parallel
  num_goal
  linear_combination (1 / (tan phi * √(1 - es * sin phi * sin phi))) ^ 2 * sin_sq_add_cos_sq (lam * sin phi)

set_option maxHeartbeats 1600000 in
/-- Whatever the inverse answers comes from a point `(lam, phi')` whose own forward is the point asked, to `TOL`, and the
answer is the nearest latitude to that point after one more round of the correction of the latitude. -/
theorem Imw.inverse_sound (self : Imw ℝ) (x y lam phi : ℝ) (ok : Imw.inverse self x y = .ok (lam, phi)) :
    ∃ p phi' tx ty yc', phi = globe.cap p ∧ |p| ≤ π / 2 + 1e-9 ∧ Imw.locate self lam phi' = (tx, ty, yc') ∧ |tx - x| ≤ TOL ∧
      |ty - y| ≤ TOL ∧ (p = phi' ∨ p = (phi' - self.phi1) * (y - yc') / (ty - yc') + self.phi1) := by
  unfold Imw.inverse at ok
  num_at ok
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size] at ok
  split at ok
  · cases ok
  rename_i s hs
  split at ok
  · cases ok
  rename_i hi
  obtain ⟨o1, o2, o3⟩ := globe.on_globe_sound ok
  have key := forIn_rule _ (fun n (b : ℝ × ℝ × ℝ × ℝ × ℝ × ℤ) => b.2.2.2.2.2 < 1000 ∧ 1000000 ≤ b.2.2.2.2.2 + n)
    (fun b => b.2.2.2.2.2 = 1000 ∨ ∃ phi' tx ty yc', Imw.locate self b.2.1 phi' = (tx, ty, yc') ∧
      |tx - x| ≤ TOL ∧ |ty - y| ≤ TOL ∧ (b.1 = phi' ∨ b.1 = (phi' - self.phi1) * (y - yc') / (ty - yc') + self.phi1))
    ?_ ?_ ?_ _ _ _ ⟨by norm_num, by simp [Rs.loopFuel]⟩ hs
  · rcases key with h | h
    · exact absurd h hi
    · rw [o1] at h
      obtain ⟨phi', tx, ty, yc', h⟩ := h
      exact ⟨_, phi', tx, ty, yc', o2.symm, o3, h⟩
  · rintro n a ⟨phi, lam, yc, tx, ty, i⟩ b' ⟨h1, h2⟩ h
    simp only at h1 h2 h
    generalize Imw.locate self lam phi = p at h
    push_cast at h2
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (rename_i hc
         simp only [Except.ok.injEq, ForInStep.yield.injEq] at h
         rw [← h]
         simp only [not_or, not_le] at hc ⊢
         constructor <;> [exact hc.1; omega])
  · rintro n a ⟨phi, lam, yc, tx, ty, i⟩ b' ⟨h1, h2⟩ h
    simp only at h1 h2 h
    generalize hp : Imw.locate self lam phi = p at h
    obtain ⟨tx', ty', yc'⟩ := p
    simp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (rename_i hx hc
         simp only [Except.ok.injEq, ForInStep.done.injEq] at h
         rw [← h]
         rcases hc with hc | hc
         · left; simp only; omega
         · first
             | exact absurd hx.2 (not_lt.mpr hc.1)
             | exact .inr ⟨phi, tx', ty', yc', hp, hc.1, hc.2, .inr rfl⟩
             | exact .inr ⟨phi, tx', ty', yc', hp, hc.1, hc.2, .inl rfl⟩)
  · rintro ⟨phi, lam, yc, tx, ty, i⟩ ⟨h1, h2⟩
    simp only at h1 h2
    push_cast at h2
    omega

end ProjModel.Gen.projections.imw_p

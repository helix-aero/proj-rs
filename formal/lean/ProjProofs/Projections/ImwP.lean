import ProjProofs.LemmasB
import ProjModel.Gen.projections.imw_p.s01

/-! # `imw_p`: the international map of the world -/

namespace ProjModel.Gen.projections.imw_p

open Real LemmasB

/-- The equator is drawn as a straight line, true to scale: `(λ, 0)`. -/
theorem Imw.equator (self : Imw ℝ) (lam : ℝ) : Imw.forward self lam 0 = .ok (lam, 0) := by
  unfold Imw.forward Imw.locate
  num_goal
  simp [Id.run]

/-- `standard_parallel` places a point of a standard parallel on its circle, of radius `N cot φ`. -/
theorem standard_circle (es phi lam : ℝ) :
    (standard_parallel es phi lam).1 ^ 2 + ((standard_parallel es phi lam).2.2.2 - (standard_parallel es phi lam).2.1) ^ 2 =
      (standard_parallel es phi lam).2.2.2 ^ 2 := by
  unfold standard_parallel
  num_goal
  linear_combination (1 / (tan phi * √(1 - es * sin phi * sin phi))) ^ 2 * sin_sq_add_cos_sq (lam * sin phi)

/-- Defect: with a standard parallel on the equator and the other one south of it, as in every sheet of the
international map just south of the equator (`+lat_1=-4 +lat_2=0`), the inverse starts from the equator and refuses every
point that is not on it. PROJ 9.9.1 has the same defect. -/
theorem Imw.inverse_south_of_equator (self : Imw ℝ) (h0 : self.phi2 = 0) (x y : ℝ) (hy : TOL < |y|) :
    Imw.inverse self x y = .error .OutsideDomain := by
  have hl : ∀ lam : ℝ, Imw.locate self lam 0 0 = (lam, 0, 0) := by
    intro lam
    unfold Imw.locate
    num_goal
    simp [Id.run]
  unfold Imw.inverse
  num_goal
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, h0]
  rw [show (Rs.loopFuel - 0 + 1 - 1) / 1 = 999999 + 1 from rfl, List.range'_succ, List.forIn_cons]
  have h1 : ¬ (0 : ℝ) - 0 = 0 ∨ TOL < |0 - y| := .inr (by rwa [zero_sub, abs_neg])
  simp only [hl, ite_eq_left h1]
  simp only [sub_self, ite_true, bind, Except.bind]

set_option maxHeartbeats 1600000 in
/-- Whatever the inverse answers comes from a point `(lam, phi')` whose own forward is the point asked, to `TOL`, and the
answer is that point after one more round of the correction of the latitude. -/
theorem Imw.inverse_sound (self : Imw ℝ) (x y lam phi : ℝ) (ok : Imw.inverse self x y = .ok (lam, phi)) :
    ∃ phi' yc tx ty yc', Imw.locate self lam phi' yc = (tx, ty, yc') ∧ |tx - x| ≤ TOL ∧ |ty - y| ≤ TOL ∧
      (phi = phi' ∨ phi = (phi' - self.phi1) * (y - yc') / (ty - yc') + self.phi1) := by
  unfold Imw.inverse at ok
  num_at ok
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size] at ok
  split at ok
  · cases ok
  rename_i s hs
  split at ok
  · cases ok
  rename_i hi
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  have key := forIn_rule _ (fun n (b : ℝ × ℝ × ℝ × ℝ × ℝ × ℤ) => b.2.2.2.2.2 < 1000 ∧ 1000000 ≤ b.2.2.2.2.2 + n)
    (fun b => b.2.2.2.2.2 = 1000 ∨ ∃ phi' yc tx ty yc', Imw.locate self b.2.1 phi' yc = (tx, ty, yc') ∧
      |tx - x| ≤ TOL ∧ |ty - y| ≤ TOL ∧ (b.1 = phi' ∨ b.1 = (phi' - self.phi1) * (y - yc') / (ty - yc') + self.phi1))
    ?_ ?_ ?_ _ _ _ ⟨by norm_num, by simp [Rs.loopFuel]⟩ hs
  · rcases key with h | h
    · exact absurd h hi
    · rw [ok.1, ok.2] at h; exact h
  · rintro n a ⟨phi, lam, yc, tx, ty, i⟩ b' ⟨h1, h2⟩ h
    simp only at h1 h2 h
    generalize Imw.locate self lam phi yc = p at h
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
    generalize hp : Imw.locate self lam phi yc = p at h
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
             | exact .inr ⟨phi, yc, tx', ty', yc', hp, hc.1, hc.2, .inr rfl⟩
             | exact .inr ⟨phi, yc, tx', ty', yc', hp, hc.1, hc.2, .inl rfl⟩)
  · rintro ⟨phi, lam, yc, tx, ty, i⟩ ⟨h1, h2⟩
    simp only at h1 h2
    push_cast at h2
    omega

end ProjModel.Gen.projections.imw_p

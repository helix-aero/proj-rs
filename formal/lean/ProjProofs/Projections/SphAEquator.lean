import ProjProofs.Projections.Globe
import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjModel.Gen.projections.more.s02
import ProjModel.Gen.projections.sphere2.s02

/-! # `vandg` on the equator, and the Newton inverse of `nell_h` -/

namespace ProjModel.Gen.projections.more

open Real ProjModel.LotA

/-- On the equator the closed-form inverse of van der Grinten returns the longitude within `1e-10`, although the
literals `VANDG_TPISQ * VANDG_HPISQ` and `VANDG_PISQ²` differ. -/
theorem Vandg.equator_round_trip (self : Vandg) (lam : ℝ) :
    ∃ lam', Vandg.inverse self lam 0 = .ok (lam', 0) ∧ |lam' - lam| ≤ 1e-10 := by
  have h0 : |(0 : ℝ)| < 1.0e-10 := by rw [abs_zero]; norm_num
  unfold Vandg.inverse VANDG_TOL VANDG_TPISQ VANDG_HPISQ VANDG_PISQ
  simp only [num_abs, num_sqrt, lit0, litHalf]
  rw [ite_eq_left h0]
  refine ⟨_, rfl, ?_⟩
  split
  · next h =>
    rw [zero_sub, abs_neg]
    exact h.trans (by norm_num)
  · next h =>
    have hx : (1e-10 : ℝ) < |lam| := by norm_num at h ⊢; exact h
    set P : ℝ := 9.86960440108935861869 with hP
    set T : ℝ := 19.73920880217871723738 with hT
    set H : ℝ := 4.93480220054467930934 with hH
    have eT : T = 2 * P := by rw [hT, hP]; norm_num
    set t := lam * lam * (lam * lam) + T * (lam * lam + H) with ht
    set A := lam * lam + P with hA
    have P1 : 9 ≤ P := by rw [hP]; norm_num
    have A1 : 9 ≤ A := by rw [hA]; nlinarith [mul_self_nonneg lam]
    have d : |t - A ^ 2| ≤ 1e-19 := by
      have e : t - A ^ 2 = P * (2 * H - P) := by rw [ht, hA, eT]; ring
      rw [e, hP, hH, abs_le]; constructor <;> norm_num
    have tp : 0 ≤ t := by
      have := (abs_le.mp d).1
      have q : (1e-19 : ℝ) ≤ A ^ 2 := le_trans (by norm_num : (1e-19 : ℝ) ≤ 9 ^ 2) (by nlinarith)
      linarith
    have r : |√t - A| ≤ 2e-20 := by
      have s0 := sqrt_nonneg t
      have e : (√t - A) * (√t + A) = t - A ^ 2 := by
        have := sq_sqrt tp; linear_combination this
      have m : |√t - A| * (√t + A) ≤ 1e-19 := by
        rw [← abs_of_pos (show 0 < √t + A by linarith), ← abs_mul, e]; exact d
      have : |√t - A| * 9 ≤ 1e-19 := le_trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) m
      norm_num at this ⊢; linarith
    have l0 : lam ≠ 0 := by intro z; rw [z, abs_zero] at hx; norm_num at hx
    have e : 1 / 2 * (lam * lam - P + √t) / lam - lam = (√t - A) / (2 * lam) := by
      rw [hA]; field_simp; ring
    rw [e, abs_div, abs_mul, abs_two, div_le_iff₀ (by positivity)]
    refine r.trans ?_
    have k : (2e-20 : ℝ) = 1e-10 * (2 * 1e-10) := by norm_num
    rw [k]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.le (by norm_num)) (by norm_num)

end ProjModel.Gen.projections.more

namespace ProjModel.Gen.projections.sphere2

open Real ProjModel.LotA

/-- The Newton step of `nell_h`'s inverse for `p = y / 2`. -/
noncomputable def nellStep (p phi : ℝ) : ℝ :=
  (phi - tan (phi / 2) - p) / (1 - 1 / 2 / (cos (1 / 2 * phi) * cos (1 / 2 * phi)))

/-- A point returned by `nell_h`'s inverse is either a converged Newton iterate (last step below `1e-7`, with the
longitude of that latitude), at the pole when it is `1e-9` beyond or less, or, after 9 steps, the pole of the sign of `y` with `lam = 2x`. -/
theorem NellH.inverse_stop (self : NellH) (x y lam phi : ℝ) (ok : NellH.inverse self x y = .ok (lam, phi)) :
    ∃ p, phi = globe.cap p ∧ |p| ≤ π / 2 + 1e-9 ∧ ((lam = 2 * x / (1 + cos p) ∧
      ∃ prev, |nellStep (y / 2) prev| < 1e-7 ∧ p = prev - nellStep (y / 2) prev) ∨
    (lam = 2 * x ∧ p = if y < 0 then -(π / 2) else π / 2)) := by
  unfold NellH.inverse at ok
  simp only [lit0, lit1, lit2, litHalf, num_cos, num_tan, num_abs, pure_ok, fracPi2_real] at ok
  obtain ⟨s, hloop, ok⟩ := ProjModel.LotC.bind_eq_ok ok
  have key := ProjModel.LotC.while_inv_e Rs.loopFuel _ s _
    (fun s : ℝ × Int => 0 ≤ s.2 ∧ s.2 ≤ 9)
    (fun s : ℝ × Int => s.2 ≠ 0 → ∃ prev, |nellStep (y / 2) prev| < 1e-7 ∧ s.1 = prev - nellStep (y / 2) prev)
    (fun s => s.2.toNat) ⟨by norm_num, le_refl _⟩ (by simp [Rs.loopFuel]) ?_ hloop
  · have ep : 1 / 2 * y = y / 2 := by ring
    split at ok
    · obtain ⟨e1, e2, e3⟩ := globe.on_globe_sound ok
      refine ⟨_, e2.symm, e3, Or.inr ⟨e1.symm, ?_⟩⟩
      have : (1 / 2 * y < 0) = (y < 0) := propext ⟨fun h => by linarith, fun h => by linarith⟩
      simp only [this]
    · rename_i g
      obtain ⟨prev, h1, h2⟩ := key g
      obtain ⟨e1, e2, e3⟩ := globe.on_globe_sound ok
      exact ⟨_, e2.symm, e3, Or.inl ⟨e1.symm, prev, h1, h2⟩⟩
  · intro i s t hP ht
    have ep : 1 / 2 * y = y / 2 := by ring
    split at ht
    · rename_i stop
      cases ht
      intro g
      exact absurd g stop
    rename_i go
    have gne : s.2 ≠ 0 := not_not.mp go
    rw [ep] at ht
    change (if |nellStep (y / 2) s.1| < 1.0e-7 then _ else _) = _ at ht
    split at ht
    · rename_i c
      cases ht
      intro _
      exact ⟨s.1, lt_of_lt_of_le c (by norm_num), rfl⟩
    · cases ht
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show 0 ≤ s.2 - 1; omega
      · show s.2 - 1 ≤ 9; omega
      · show (s.2 - 1).toNat < s.2.toNat; omega

end ProjModel.Gen.projections.sphere2

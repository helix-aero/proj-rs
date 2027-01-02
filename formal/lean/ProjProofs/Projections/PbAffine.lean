import ProjProofs.Reals
import ProjModel.Gen.projections.affine.s01

/-! # `affine`: the two directions of the matrix -/

namespace ProjModel.Gen.projections.affine

open Real ProjModel.Gen.engine

private theorem inverse_cases (f r : Coeffs ℝ) (h : inverse_coeffs f = some r) :
    ∃ D : ℝ, D ≠ 0 ∧ f.tscale ≠ 0 ∧
      D = f.s11 * (f.s22 * f.s33 - f.s23 * f.s32) + f.s12 * -(f.s21 * f.s33 - f.s23 * f.s31) +
        f.s13 * (f.s21 * f.s32 - f.s22 * f.s31) ∧
      r = ⟨(f.s22 * f.s33 - f.s23 * f.s32) / D, -(f.s12 * f.s33 - f.s13 * f.s32) / D, (f.s12 * f.s23 - f.s13 * f.s22) / D,
        -(f.s21 * f.s33 - f.s23 * f.s31) / D, (f.s11 * f.s33 - f.s13 * f.s31) / D, -(f.s11 * f.s23 - f.s13 * f.s21) / D,
        (f.s21 * f.s32 - f.s22 * f.s31) / D, -(f.s11 * f.s32 - f.s12 * f.s31) / D, (f.s11 * f.s22 - f.s12 * f.s21) / D,
        1 / f.tscale⟩ := by
  unfold inverse_coeffs at h
  simp only [Id.run, pure, num_isFinite, not_true_eq_false, or_false, num_eq, show (0.0 : ℝ) = 0 by norm_num, show (1.0 : ℝ) = 1 by norm_num] at h
  split_ifs at h with c
  rw [not_or] at c
  exact ⟨_, c.1, c.2, rfl, (Option.some.inj h).symm⟩

/-- With the inverse matrix the reverse direction undoes the forward one, time included. -/
theorem pb_reverse_forward (f r : Coeffs ℝ) (off : Offsets ℝ) (p : Coord ℝ) (h : inverse_coeffs f = some r) :
    apply_reverse r off (apply_forward f off p) = p := by
  obtain ⟨D, h0, ht, hD, rfl⟩ := inverse_cases f r h
  obtain ⟨x, y, z, t⟩ := p
  unfold apply_reverse apply_forward
  simp only [Coord.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  · rw [hD]; ring
  · rw [hD]; ring
  · rw [hD]; ring
  · ring

/-- And the forward direction undoes the reverse one: every point is reached. -/
theorem pb_forward_reverse (f r : Coeffs ℝ) (off : Offsets ℝ) (p : Coord ℝ) (h : inverse_coeffs f = some r) :
    apply_forward f off (apply_reverse r off p) = p := by
  obtain ⟨D, h0, ht, hD, rfl⟩ := inverse_cases f r h
  obtain ⟨x, y, z, t⟩ := p
  unfold apply_reverse apply_forward
  simp only [Coord.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  · rw [hD]; ring
  · rw [hD]; ring
  · rw [hD]; ring
  · ring

/-- Inverting twice gives the matrix back. -/
theorem pb_inverse_inverse (f r : Coeffs ℝ) (h : inverse_coeffs f = some r) : inverse_coeffs r = some f := by
  obtain ⟨D, h0, ht, hD, rfl⟩ := inverse_cases f r h
  obtain ⟨a, b, c, d, e, g, i, j, k, t⟩ := f
  dsimp only at hD ht ⊢
  have det : (e * k - g * j) / D * ((a * k - c * i) / D * ((a * e - b * d) / D) - -(a * g - c * d) / D * (-(a * j - b * i) / D)) +
      -(b * k - c * j) / D * -(-(d * k - g * i) / D * ((a * e - b * d) / D) - -(a * g - c * d) / D * ((d * j - e * i) / D)) +
      (b * g - c * e) / D * (-(d * k - g * i) / D * (-(a * j - b * i) / D) - (a * k - c * i) / D * ((d * j - e * i) / D)) =
      1 / D := by
    field_simp
    rw [hD]; ring
  unfold inverse_coeffs
  simp only [Id.run, pure, num_isFinite, not_true_eq_false, or_false, num_eq, show (0.0 : ℝ) = 0 by norm_num, show (1.0 : ℝ) = 1 by norm_num, det]
  rw [ite_eq_right (by rw [not_or]; exact ⟨one_div_ne_zero h0, one_div_ne_zero ht⟩)]
  simp only [Option.some.injEq, Coeffs.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> rw [hD] <;> ring

end ProjModel.Gen.projections.affine

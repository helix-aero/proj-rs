import ProjProofs.LemmasB
import ProjModel.Gen.projections.lcca.s01

/-! # `lcca`: the alternative Lambert conformal conic projection -/

namespace ProjModel.Gen.projections.lcca

open Real LemmasB

/-- The radius of the parallel of `phi`. -/
noncomputable def Lcca.radius (o : Lcca ℝ) (phi : ℝ) : ℝ :=
  let d := Gen.projmath.Meridian.forward o.meridian phi - o.m0
  o.r0 - d * (1 + d * d * o.c_coeff)

/-- With the origin in the north, when the inverse answers: the longitude is exact, and the latitude is the inverse of
the meridian series at a distance `d'` within `1e-12 (2 + 3 c d²)`, `d` near `d'`, of the one of the forward. -/
theorem Lcca.round_trip (self : Lcca ℝ) (h0 : 0 < self.cone) (hk : self.k0 ≠ 0) (hc : 0 ≤ self.c_coeff)
    (lam phi x y lam' phi' : ℝ) (h1 : -π < lam * self.cone) (h2 : lam * self.cone < π) (side : 0 < self.radius phi)
    (ok : Lcca.forward self lam phi = .ok (x, y)) (inv : Lcca.inverse self x y = .ok (lam', phi')) :
    lam' = lam ∧ ∃ d d' : ℝ, phi' = Gen.projmath.Meridian.inverse self.meridian (d' + self.m0) ∧ |d' - d| < 1e-12 ∧
      |d' - (Gen.projmath.Meridian.forward self.meridian phi - self.m0)| ≤ 1e-12 * (2 + 3 * self.c_coeff * d ^ 2) := by
  unfold Lcca.forward at ok
  num_at ok
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨hx, hy⟩ := ok
  set D := Gen.projmath.Meridian.forward self.meridian phi - self.m0 with hD
  have hr : self.radius phi = self.r0 - D * (1 + D * D * self.c_coeff) := rfl
  rw [← hr] at hx hy
  set r := self.radius phi with hrr
  set θ := lam * self.cone with hθ
  have ex : x / self.k0 = r * sin θ := by rw [← hx]; field_simp
  have ey : y / self.k0 = self.r0 - r * cos θ := by rw [← hy]; field_simp
  have harg : Complex.arg ⟨self.r0 - (self.r0 - r * cos θ), r * sin θ⟩ = θ :=
    arg_of side (by ring) rfl h1 h2.le
  have hdr : self.r0 - r * cos θ - r * sin θ * tan (1 / 2 * θ) = D * (1 + D * D * self.c_coeff) := by
    have hc2 : 0 < cos (1 / 2 * θ) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have s2 : sin θ = 2 * sin (1 / 2 * θ) * cos (1 / 2 * θ) := by rw [← sin_two_mul]; congr 1; ring
    have c2 : cos θ = 2 * cos (1 / 2 * θ) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
    have : r * cos θ + r * sin θ * tan (1 / 2 * θ) = r := by
      have hs := sin_sq_add_cos_sq (1 / 2 * θ)
      rw [s2, c2, tan_eq_sin_div_cos]
      generalize sin (1 / 2 * θ) = a at *
      generalize cos (1 / 2 * θ) = b at *
      field_simp
      linear_combination 2 * hs
    linarith
  unfold Lcca.inverse at inv
  num_at inv
  rw [ex, ey, harg, hdr] at inv
  simp only [← Array.forIn_toList] at inv
  split at inv
  · cases inv
  rename_i s hs
  split at inv
  · cases inv
  rename_i hcv
  simp only [Except.ok.injEq, Prod.mk.injEq] at inv
  refine ⟨by rw [← inv.1, mul_div_cancel_right₀ _ h0.ne'], ?_⟩
  obtain ⟨d, h3, h4⟩ : ∃ d, s.1 = d - (d * (1 + d * d * self.c_coeff) - D * (1 + D * D * self.c_coeff)) /
      (1 + 3.0 * d * d * self.c_coeff) ∧ |(d * (1 + d * d * self.c_coeff) - D * (1 + D * D * self.c_coeff)) /
      (1 + 3.0 * d * d * self.c_coeff)| < DEL_TOL := by
    refine forIn_rule _ (fun _ b => b.2 = false) (fun b => b.2 = true → ∃ d, b.1 = d - (d * (1 + d * d * self.c_coeff) -
      D * (1 + D * D * self.c_coeff)) / (1 + 3.0 * d * d * self.c_coeff) ∧ |(d * (1 + d * d * self.c_coeff) -
      D * (1 + D * D * self.c_coeff)) / (1 + 3.0 * d * d * self.c_coeff)| < DEL_TOL) ?_ ?_ ?_ _ _ _ rfl hs
      (not_not.mp hcv)
    · intro n a b b' hI h
      split at h
      · cases h
      · simp only [Except.ok.injEq, ForInStep.yield.injEq] at h
        rw [← h]; exact hI
    · intro n a b b' _ h _
      split at h
      · rename_i hstop
        simp only [Except.ok.injEq, ForInStep.done.injEq] at h
        exact ⟨b.1, by rw [← h], hstop⟩
      · cases h
    · intro b hb hb'
      rw [hb] at hb'
      cases hb'
  have hT : (DEL_TOL : ℝ) = 1e-12 := by show (1.0e-12 : ℝ) = 1e-12; norm_num
  rw [hT, show (3.0 : ℝ) = 3 by norm_num] at h4
  rw [show (3.0 : ℝ) = 3 by norm_num] at h3
  have hs1 : 0 < 1 + 3 * d * d * self.c_coeff := by
    have : 0 ≤ d * d * self.c_coeff := mul_nonneg (mul_self_nonneg d) hc
    nlinarith
  generalize hδ : (d * (1 + d * d * self.c_coeff) - D * (1 + D * D * self.c_coeff)) /
    (1 + 3 * d * d * self.c_coeff) = δ at h3 h4
  have hp : (d - D) * (1 + self.c_coeff * (d ^ 2 + d * D + D ^ 2)) = δ * (1 + 3 * d * d * self.c_coeff) := by
    rw [← hδ, div_mul_cancel₀ _ hs1.ne']; ring
  have hge : 1 ≤ 1 + self.c_coeff * (d ^ 2 + d * D + D ^ 2) := by
    have : 0 ≤ d ^ 2 + d * D + D ^ 2 := by nlinarith [sq_nonneg (d + D), sq_nonneg d, sq_nonneg D]
    nlinarith [mul_nonneg hc this]
  have hdD : |d - D| ≤ |δ| * (1 + 3 * d * d * self.c_coeff) := by
    rw [← abs_of_pos hs1, ← abs_mul, ← hp, abs_mul, abs_of_nonneg (zero_le_one.trans hge)]
    exact le_mul_of_one_le_right (abs_nonneg _) hge
  refine ⟨d, s.1, inv.2.symm, ?_, ?_⟩
  · rwa [h3, sub_sub_cancel_left, abs_neg]
  · have a := abs_add_le (s.1 - d) (d - D)
    rw [sub_add_sub_cancel, h3, sub_sub_cancel_left, abs_neg] at a
    rw [h3]
    have h5 : 0 ≤ 1 + 3 * d * d * self.c_coeff := hs1.le
    have h6 := mul_le_mul_of_nonneg_right h4.le h5
    have h7 : 1e-12 * (2 + 3 * self.c_coeff * d ^ 2) = 1e-12 + 1e-12 * (1 + 3 * d * d * self.c_coeff) := by ring
    rw [h7]
    linarith

/-- Defect: with the origin in the south (`cone < 0`, `r0 < 0`), whenever the inverse answers, its longitude is wrong:
`atan2` is taken of a negative radius. PROJ 9.9.1 has the same formula. -/
theorem Lcca.south_wrong (self : Lcca ℝ) (h0 : self.cone < 0) (hk : self.k0 ≠ 0) (lam phi x y lam' phi' : ℝ)
    (side : self.radius phi < 0) (ok : Lcca.forward self lam phi = .ok (x, y))
    (inv : Lcca.inverse self x y = .ok (lam', phi')) : lam' ≠ lam := by
  unfold Lcca.forward at ok
  num_at ok
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨hx, hy⟩ := ok
  set D := Gen.projmath.Meridian.forward self.meridian phi - self.m0 with hD
  have hr : self.radius phi = self.r0 - D * (1 + D * D * self.c_coeff) := rfl
  rw [← hr] at hx hy
  have ex : x / self.k0 = self.radius phi * sin (lam * self.cone) := by rw [← hx]; field_simp
  have ey : self.r0 - y / self.k0 = self.radius phi * cos (lam * self.cone) := by rw [← hy]; field_simp; ring
  unfold Lcca.inverse at inv
  num_at inv
  rw [ex, ey] at inv
  split at inv
  · cases inv
  split at inv
  · cases inv
  simp only [Except.ok.injEq, Prod.mk.injEq] at inv
  rw [← inv.1]
  intro h
  rw [div_eq_iff h0.ne] at h
  exact cone_flipped side h

end ProjModel.Gen.projections.lcca

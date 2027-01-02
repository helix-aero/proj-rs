import ProjProofs.Projections.Z6GeodInverseW

/-! # `geodesic`: how far `direct` goes -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

set_option maxHeartbeats 1000000 in
/-- **`direct` over a short length stays near.** Over `s` polar half-axes, `|s| ≤ δ ≤ 1/1000`, in any azimuth, from a place whose latitude has a
cosine of `25000 |n|^7 + 110 δ` or more, `direct` answers a latitude within `395 |n|^7 + 1.75 δ` rad of the start and a longitude, by whole turns,
within `(250 |n|^7 + 1.2 δ) / cos` rad of it. -/
theorem z6_direct_moves (g : Geodesic ℝ) (a f : ℝ) (hg : Made g a f) (ha : 0 < a) (hf : |f| ≤ 1 / 100) (lat1 lon1 az s δ : ℝ)
    (h1 : |lat1| ≤ 90) (c1 : (tiny : ℝ) ≤ cosReduced (1 - f) lat1) (hs : |s| ≤ δ)
    (wide : 25000 * |f / (2 - f)| ^ 7 + 110 * δ ≤ cos (lat1 * (π / 180))) :
    |((g.direct lat1 lon1 az (a * (1 - f) * s)).1 - lat1) * (π / 180)| ≤ 395 * |f / (2 - f)| ^ 7 + 175 / 100 * δ ∧
      ∃ k : ℤ, |(g.direct lat1 lon1 az (a * (1 - f) * s)).2 * (π / 180) - (lon1 * (π / 180) + 2 * π * k)| ≤
        (250 * |f / (2 - f)| ^ 7 + 12 / 10 * δ) / cos (lat1 * (π / 180)) := by
  obtain ⟨f0, f1⟩ := abs_le.mp hf
  have g0 : 0 < 1 - f := by linarith
  have n7 : 0 ≤ |f / (2 - f)| ^ 7 := by positivity
  have δ0 := (abs_nonneg s).trans hs
  have C0 : 0 < cosReduced (1 - f) lat1 := lt_of_lt_of_le z6_tiny.1 c1
  have cp := z6_cos_pos c1
  have one := sin_sq_add_cos_sq (az * (π / 180))
  have u1 := x3_d_reduced_one (lat := lat1) g0.ne'
  obtain ⟨S, hS⟩ : ∃ S, S = sinReduced (1 - f) lat1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = cosReduced (1 - f) lat1 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = sin (az * (π / 180)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = cos (az * (π / 180)) := ⟨_, rfl⟩
  by_cases mer : sin (az * (π / 180)) = 0
  · have q1 : cos (az * (π / 180)) = 1 ∨ cos (az * (π / 180)) = -1 := mul_self_eq_one_iff.mp (by rw [mer] at one; linarith)
    obtain ⟨t1, e1, e2⟩ : ∃ t, sin t = S ∧ cos t = C * y := by
      obtain ⟨t, a1, a2⟩ := x3_j_unit (y := S) (x := C * y) (Or.inr (by
        rw [hC, hy]; refine mul_ne_zero C0.ne' ?_; rcases q1 with h | h <;> rw [h] <;> norm_num))
      have n : S ^ 2 + (C * y) ^ 2 = 1 := by
        rw [mul_pow, show y ^ 2 = 1 by rw [hy]; rcases q1 with h | h <;> rw [h] <;> norm_num, hS, hC]; linarith
      simp only [norm2, id_run, id_pure, num_hypot, num_div, n, sqrt_one, div_one] at a1 a2
      exact ⟨t, a1, a2⟩
    have m : Mer f S C y S C 1 s δ :=
      ⟨t1, t1, e1, e2, e1, by rw [e2]; ring, by rw [sub_self, abs_zero]; exact pi_pos.le, by rw [sub_self, sub_zero]; exact hs⟩
    rw [hS, hC] at m
    obtain ⟨b1, k, b2⟩ := z6_meridian_direct g a f hg ha hf lat1 lon1 az lat1 y 1 s δ h1 c1 h1 C0 mer hy.symm (by rw [hy]; exact q1)
        (Or.inl rfl) m wide
    refine ⟨b1, k, ?_⟩
    rw [b2, if_pos rfl, add_zero, sub_self, abs_zero]
    positivity
  by_cases eq : S = 0 ∧ y = 0
  · obtain ⟨z1, z2⟩ := eq
    have l0 : lat1 = 0 := by
      have D : √(cos (lat1 * (π / 180)) ^ 2 + ((1 - f) * sin (lat1 * (π / 180))) ^ 2) ≠ 0 := by
        intro z
        unfold cosReduced at C0
        rw [z, div_zero] at C0; exact lt_irrefl _ C0
      rw [hS] at z1
      unfold sinReduced at z1
      have s0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp z1).resolve_right D)).resolve_left g0.ne'
      obtain ⟨a1, a2⟩ := abs_le.mp h1
      have pp := pi_pos
      have := (sin_eq_zero_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).mp s0
      exact (mul_eq_zero.mp this).resolve_right (by positivity)
    subst l0
    obtain ⟨b1, k, b2⟩ := z6_direct_east g a f hg ha hf lon1 (a * (1 - f) * s) az x (by rw [hx]; rw [← hy, z2] at one; linarith) hx.symm
        (by rw [← hy]; exact z2)
    rw [b1, b2, zero_mul, cos_zero, sub_zero, zero_mul, abs_zero, div_one]
    refine ⟨by positivity, k, ?_⟩
    have x1 : |x| ≤ 1 := by rw [hx]; exact abs_sin_le_one _
    rw [show lon1 * (π / 180) + x * (a * (1 - f) * s / a) + 2 * π * k - (lon1 * (π / 180) + 2 * π * k) = x * ((1 - f) * s) by
        field_simp; ring, abs_mul, abs_mul,
      abs_of_pos g0]
    have h2 := mul_le_mul (show 1 - f ≤ 101 / 100 by linarith) hs (abs_nonneg _) (by norm_num)
    have h3 := mul_le_of_le_one_left (show 0 ≤ (1 - f) * |s| by positivity) x1
    linarith
  obtain ⟨ca, hca⟩ : ∃ ca, ca = √(S ^ 2 + (C * y) ^ 2) := ⟨_, rfl⟩
  have nz : S ≠ 0 ∨ C * y ≠ 0 := by
    by_contra q
    rw [not_or, not_not, not_not] at q
    exact eq ⟨q.1, (mul_eq_zero.mp q.2).resolve_left (by rw [hC]; exact C0.ne')⟩
  have p0 : 0 < S ^ 2 + (C * y) ^ 2 := by
    rcases nz with h | h
    · have := sq_pos_of_ne_zero h; positivity
    · have := sq_pos_of_ne_zero h; positivity
  have ca0 : 0 < ca := by rw [hca]; exact sqrt_pos.mpr p0
  have ca2 : ca ^ 2 = S ^ 2 + (C * y) ^ 2 := by rw [hca]; exact sq_sqrt p0.le
  obtain ⟨t, a1, a2⟩ := x3_j_unit (y := S) (x := C * y) nz
  simp only [norm2, id_run, id_pure, num_hypot, num_div, ← hca] at a1 a2
  have link : Link f S C x y S C x y 0 0 := by
    refine ⟨x * C, ca, t, t, ca0, mul_ne_zero (by rw [hx]; exact mer) (by rw [hC]; exact C0.ne'), ?_, rfl, rfl, by rw [a1]; field_simp, by
        rw [a1]; field_simp,
      by rw [a2]; field_simp, by rw [a2]; field_simp, (sub_self _).symm, 0, ?_⟩
    · rw [ca2, hS, hC, hx, hy]; rw [← hS, ← hC] at u1 ⊢; linear_combination C ^ 2 * one + u1
    · unfold lonT lonSphere; simp
  rw [hS, hC, hx, hy] at link
  obtain ⟨b1, b2⟩ := z6_direct_near g a f hg ha hf lat1 lon1 az lat1 _ _ s 0 δ 0 h1 c1 h1 C0 link (by rw [sub_zero]; exact hs)
  obtain ⟨k, b3⟩ := b2 wide
  exact ⟨b1.trans (by linarith), k, by rw [add_zero] at b3; exact b3⟩

end ProjModel.Z6Geod

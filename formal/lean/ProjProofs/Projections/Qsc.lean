import ProjProofs.LemmasB
import ProjModel.Gen.projections.qsc.s01

/-! # `qsc`: the quadrilateralized spherical cube -/

namespace ProjModel.Gen.projections.qsc

open Real LemmasB

/-- `shift_lon` keeps a longitude in `[-π, π]`, and shifting back undoes it, but at the seam. -/
theorem shift_back {l o : ℝ} (h1 : -π < l) (h2 : l < π) (o1 : -π ≤ o) (o2 : o ≤ π) :
    |shift_lon l o| ≤ π ∧ shift_lon (shift_lon l o) (-o) = l := by
  have hp := pi_pos
  have key : ∀ a b : ℝ, shift_lon a b = if a + b < -π then a + b + 2 * π else if π < a + b then a + b - 2 * π else a + b := by
    intro a b
    unfold shift_lon
    simp only [Id.run, pure]
    num_goal
  rw [key (shift_lon l o), key l o]
  constructor
  · rw [abs_le]; split_ifs <;> constructor <;> linarith
  · split_ifs <;> linarith

/-- What the equal-area square rests on: from `t = θ + acos(sin θ cos π/4) - π/2` the inverse's
`tan θ = sin t / (cos t - 1/√2)` is exact on a quarter of a face. -/
theorem theta_back {θ : ℝ} (h : |θ| ≤ π / 4) :
    arctan (sin (θ + arccos (sin θ * cos (π / 4)) - π / 2) /
      (cos (θ + arccos (sin θ * cos (π / 4)) - π / 2) - 1 / √2)) = θ := by
  have hp := pi_pos
  have hm := abs_le.mp h
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set k := 1 / √2 with hk
  have hk0 : 0 < k := by positivity
  have hk2 : k ^ 2 = 1 / 2 := by rw [hk, div_pow, sq_sqrt (by norm_num)]; norm_num
  have hq : cos (π / 4) = k := by
    rw [cos_pi_div_four, hk]; field_simp; rw [sq_sqrt (by norm_num)]
  rw [hq]
  have hb : (sin θ * k) ^ 2 ≤ 1 / 2 := by
    rw [mul_pow, hk2]; nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (cos θ)]
  have hb1 := abs_le_of_sq_le_sq (a := sin θ * k) (b := 1) (by linarith) zero_le_one
  have e1 : θ + arccos (sin θ * k) - π / 2 = θ - arcsin (sin θ * k) := by rw [arccos]; ring
  rw [e1, sin_sub, cos_sub, sin_arcsin (abs_le.mp hb1).1 (abs_le.mp hb1).2, cos_arcsin]
  set c := √(1 - (sin θ * k) ^ 2) with hcd
  have hc2 : c ^ 2 = 1 - (sin θ * k) ^ 2 := by rw [hcd, sq_sqrt (by linarith)]
  have hc0 : 0 ≤ c := sqrt_nonneg _
  have hpos : 0 < c - k * cos θ := by
    have : (k * cos θ) ^ 2 < c ^ 2 := by
      rw [hc2, mul_pow, mul_pow, hk2]; nlinarith [sin_sq_add_cos_sq θ]
    linarith [lt_of_pow_lt_pow_left₀ 2 hc0 this]
  have hden : cos θ * c + sin θ * (sin θ * k) - k = cos θ * (c - k * cos θ) := by
    linear_combination k * sin_sq_add_cos_sq θ
  have hnum : sin θ * c - cos θ * (sin θ * k) = sin θ * (c - k * cos θ) := by ring
  rw [hden, hnum, mul_div_mul_right _ _ hpos.ne', ← tan_eq_sin_div_cos, arctan_tan (by linarith) (by linarith)]

/-- The angle `t` stays in `[-π/12, π/12]`, so the point stays in its quarter of the square. -/
theorem theta_range {θ : ℝ} (h : |θ| ≤ π / 4) : |θ + arccos (sin θ * cos (π / 4)) - π / 2| ≤ π / 12 := by
  have hp := pi_pos
  have pos : ∀ θ : ℝ, 0 ≤ θ → θ ≤ π / 4 → 0 ≤ θ - arcsin (sin θ * cos (π / 4)) ∧ θ - arcsin (sin θ * cos (π / 4)) ≤ π / 12 := by
    intro θ h0 h1
    have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    have hk : 0 < cos (π / 4) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hk2 : cos (π / 4) ^ 2 = 1 / 2 := by rw [cos_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num
    constructor
    · have : arcsin (sin θ * cos (π / 4)) ≤ arcsin (sin θ) :=
        arcsin_le_arcsin (mul_le_of_le_one_right hs (cos_le_one _))
      rw [arcsin_sin (by linarith) (by linarith)] at this
      linarith
    · have key : sin (θ - π / 12) ≤ sin θ * cos (π / 4) := by
        have c1 : cos (θ - π / 3) ≤ cos (θ - π / 6) := by
          rw [← cos_abs (θ - π / 3), ← cos_abs (θ - π / 6)]
          apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
          · rw [abs_le]; constructor <;> linarith
          · rw [abs_of_neg (by linarith : θ - π / 3 < 0), abs_le]; constructor <;> linarith
        have e1 : 2 * (sin (θ - π / 12) * sin (π / 4)) = cos (θ - π / 3) - cos (θ + π / 6) := by
          rw [show θ - π / 3 = (θ - π / 12) - π / 4 by ring, show θ + π / 6 = (θ - π / 12) + π / 4 by ring,
            cos_sub (θ - π / 12), cos_add (θ - π / 12)]; ring
        have e2 : 2 * (sin θ * (1 / 2)) = cos (θ - π / 6) - cos (θ + π / 6) := by
          rw [cos_sub, cos_add, sin_pi_div_six]; ring
        rw [show sin (π / 4) = cos (π / 4) by rw [sin_pi_div_four, cos_pi_div_four]] at e1
        have : sin (θ - π / 12) * cos (π / 4) ≤ sin θ * cos (π / 4) * cos (π / 4) := by
          rw [mul_assoc, ← sq, hk2]; linarith
        exact le_of_mul_le_mul_right this hk
      have := arcsin_le_arcsin key
      rw [arcsin_sin (by linarith) (by linarith)] at this
      linarith
  have e : θ + arccos (sin θ * cos (π / 4)) - π / 2 = θ - arcsin (sin θ * cos (π / 4)) := by rw [arccos]; ring
  have hm := abs_le.mp h
  rw [e]
  rcases le_total 0 θ with h0 | h0
  · obtain ⟨a, b⟩ := pos θ h0 hm.2
    rw [abs_of_nonneg a]; exact b
  · obtain ⟨a, b⟩ := pos (-θ) (by linarith) (by linarith)
    rw [sin_neg, neg_mul, arcsin_neg] at a b
    rw [abs_le]; constructor <;> linarith

/-- The top face on the sphere, in the quarter around longitude 90 degrees: the inverse undoes the forward. -/
theorem Qsc.top_round_trip (self : Qsc ℝ) (hf : self.face = .Top) (hs : self.ellipsoidal = false) {lam phi x y : ℝ}
    (h1 : π / 4 ≤ lam) (h2 : lam ≤ π / 2 + π / 4) (p1 : -(π / 2) < phi) (p2 : phi < π / 2)
    (ok : Qsc.forward self lam phi = .ok (x, y)) : Qsc.inverse self x y = .ok (lam, phi) := by
  have hp := pi_pos
  have n12 : (12.0 : ℝ) = 12 := by norm_num
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = lam - π / 2 := ⟨_, rfl⟩
  have hθ1 : |θ| ≤ π / 4 := by rw [abs_le, hθ]; constructor <;> linarith
  have hθm := abs_le.mp hθ1
  have hcθ : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hback := theta_back hθ1
  have hrange := theta_range hθ1
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = θ + arccos (sin θ * cos (π / 4)) - π / 2 := ⟨_, rfl⟩
  rw [← hτ] at hback hrange
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = arctan (12 / π * τ) := ⟨_, rfl⟩
  have hμt : tan μ = 12 / π * τ := by rw [hμ, tan_arctan]
  have hμc : 0 < cos μ := by rw [hμ]; exact cos_arctan_pos _
  have hμr : -(π / 2) < μ ∧ μ < π / 2 := by rw [hμ]; exact ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
  have hsc : |sin μ| ≤ cos μ := by
    have h3 : |tan μ| ≤ 1 := by
      rw [hμt, abs_mul, abs_of_pos (by positivity)]
      calc 12 / π * |τ| ≤ 12 / π * (π / 12) := by gcongr
        _ = 1 := by field_simp
    rwa [tan_eq_sin_div_cos, abs_div, abs_of_pos hμc, div_le_one hμc] at h3
  obtain ⟨D, hD⟩ : ∃ D, D = 1 - cos (arctan (1 / cos θ)) := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD, cos_arctan, sub_pos, div_lt_one (by positivity)]
    apply lt_sqrt_of_sq_lt
    have : 0 < (1 / cos θ) ^ 2 := by positivity
    linarith
  have hsφ : sin phi < 1 := by
    have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith : -(π / 2) ≤ phi) le_rfl p2
    rwa [sin_pi_div_two] at this
  obtain ⟨t, ht⟩ : ∃ t, t = √((1 - sin phi) / (cos μ * cos μ) / D) := ⟨_, rfl⟩
  have hin : 0 < (1 - sin phi) / (cos μ * cos μ) / D := by
    have : 0 < 1 - sin phi := by linarith
    positivity
  have ht0 : 0 < t := by rw [ht]; exact sqrt_pos.mpr hin
  have ht2 : cos μ * cos μ * t * t * D = 1 - sin phi := by
    rw [mul_assoc _ t t, ← sq t, ht, sq_sqrt hin.le]; field_simp
  unfold Qsc.forward Qsc.face_angles at ok
  num_at ok
  simp only [hf, hs, Bool.false_eq_true, ite_false, n12,
    ite_eq_left (show π / 4 ≤ lam ∧ lam ≤ π / 2 + π / 4 from ⟨h1, h2⟩), cos_pi_div_two_sub] at ok
  rw [← hθ, ← hτ, ← hμ, ← hD, ← ht] at ok
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨rfl, rfl⟩ := ok
  have hx : 0 ≤ t * cos μ ∧ |t * sin μ| ≤ t * cos μ := by
    refine ⟨by positivity, ?_⟩
    rw [abs_mul, abs_of_pos ht0]; gcongr
  have harg : Complex.arg ⟨t * cos μ, t * sin μ⟩ = μ :=
    arg_of ht0 rfl rfl (by linarith) (by linarith)
  have hroot : √(t * cos μ * (t * cos μ) + t * sin μ * (t * sin μ)) = t := by
    rw [show t * cos μ * (t * cos μ) + t * sin μ * (t * sin μ) = t ^ 2 by
      linear_combination t ^ 2 * sin_sq_add_cos_sq μ, sqrt_sq ht0.le]
  unfold Qsc.inverse Qsc.invert_face
  num_goal
  simp only [hf, hs, Bool.false_eq_true, ite_false, n12, ite_eq_left hx, harg, hroot, tan_arctan, hμt]
  rw [show π / 12 * (12 / π * τ) = τ by field_simp, hback, ← hD, ht2]
  have hcl : Rs.clampF (1 - (1 - sin phi)) (-1) 1 = sin phi := by
    unfold Rs.clampF
    num_goal
    rw [sub_sub_cancel, ite_eq_right (not_lt.mpr (neg_one_le_sin phi)), ite_eq_right (not_lt.mpr hsφ.le)]
  simp only [hcl, Id.run]
  rw [show arccos (sin phi) = π / 2 - phi by rw [arccos, arcsin_sin p1.le p2.le], hθ]
  congr 2 <;> ring

end ProjModel.Gen.projections.qsc

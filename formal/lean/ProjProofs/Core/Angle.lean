import ProjProofs.LemmasC
import ProjModel.Gen.coord

/-! # `angle::adjlon`, `coord` -/

namespace ProjModel.Gen.angle

open LotC

theorem adjlon_eq (lon : ℝ) : adjlon lon =
    if |lon| < Real.pi + 1.0e-12 then lon
    else lon + Real.pi - 2 * Real.pi * ⌊(lon + Real.pi) / (2 * Real.pi)⌋ - Real.pi := by
  unfold adjlon
  simp only [Id.run, num_abs, num_pi, num_add, num_lt, num_ofScientific, tau_real, num_sub, num_mul,
    num_div, num_floor]
  split_ifs <;> rfl

/-- The answer is the angle it was given, modulo a whole number of turns. -/
theorem adjlon_congr (lon : ℝ) : ∃ k : ℤ, adjlon lon = lon - 2 * Real.pi * k := by
  rw [adjlon_eq]
  split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨⌊(lon + Real.pi) / (2 * Real.pi)⌋, by ring⟩

/-- No answer is farther than `π`, but for the `1e-12` the code lets pass unchanged. -/
theorem adjlon_range (lon : ℝ) : |adjlon lon| < Real.pi + 1.0e-12 := by
  rw [adjlon_eq]
  split_ifs with h
  · exact h
  · have hp := Real.pi_pos
    have h2 : 0 < 2 * Real.pi := by linarith
    have h1 := Int.floor_le ((lon + Real.pi) / (2 * Real.pi))
    have h3 := Int.lt_floor_add_one ((lon + Real.pi) / (2 * Real.pi))
    rw [le_div_iff₀ h2] at h1
    rw [div_lt_iff₀ h2] at h3
    rw [abs_lt]
    norm_num
    constructor <;> linarith

/-- Outside the tolerance the answer is in `[-π, π)`. -/
theorem adjlon_range_strict (lon : ℝ) (h : Real.pi + 1.0e-12 ≤ |lon|) :
    -Real.pi ≤ adjlon lon ∧ adjlon lon < Real.pi := by
  rw [adjlon_eq, if_neg (not_lt.mpr h)]
  have h2 : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have h1 := Int.floor_le ((lon + Real.pi) / (2 * Real.pi))
  have h3 := Int.lt_floor_add_one ((lon + Real.pi) / (2 * Real.pi))
  rw [le_div_iff₀ h2] at h1
  rw [div_lt_iff₀ h2] at h3
  constructor <;> linarith

/-- Wrapping twice is wrapping once. -/
theorem adjlon_idem (lon : ℝ) : adjlon (adjlon lon) = adjlon lon := by
  conv_lhs => rw [adjlon_eq]
  rw [if_pos (adjlon_range lon)]

theorem adjlon_of_lt (lon : ℝ) (h : |lon| < Real.pi) : adjlon lon = lon := by
  rw [adjlon_eq, if_pos (by norm_num; linarith)]

/-- The sine and the cosine do not see `adjlon`: it is the same meridian. -/
theorem adjlon_sin (lon : ℝ) : Real.sin (adjlon lon) = Real.sin lon := by
  obtain ⟨k, h⟩ := adjlon_congr lon
  rw [h, show lon - 2 * Real.pi * k = lon - k * (2 * Real.pi) by ring, Real.sin_sub_int_mul_two_pi]

theorem adjlon_cos (lon : ℝ) : Real.cos (adjlon lon) = Real.cos lon := by
  obtain ⟨k, h⟩ := adjlon_congr lon
  rw [h, show lon - 2 * Real.pi * k = lon - k * (2 * Real.pi) by ring, Real.cos_sub_int_mul_two_pi]

/-- An angle of `(-π, π)` plus whole turns comes back to itself. -/
theorem adjlon_add_turns (lon : ℝ) (k : ℤ) (h : |lon| < Real.pi - 1.0e-12) :
    adjlon (lon + 2 * Real.pi * k) = lon := by
  have hp := Real.pi_gt_three
  have hl := abs_lt.mp h
  norm_num at hl
  by_cases hk : k = 0
  · subst hk; simpa using adjlon_of_lt lon (by norm_num at h; linarith)
  have hbig : Real.pi + 1.0e-12 ≤ |lon + 2 * Real.pi * k| := by
    norm_num
    rcases lt_or_gt_of_ne hk with hk | hk
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      have : 2 * Real.pi * k ≤ -(2 * Real.pi) := by nlinarith
      rw [abs_of_neg (by linarith)]; linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : 2 * Real.pi ≤ 2 * Real.pi * k := by nlinarith
      rw [abs_of_pos (by linarith)]; linarith
  rw [adjlon_eq, if_neg (not_lt.mpr hbig)]
  have : ⌊(lon + 2 * Real.pi * k + Real.pi) / (2 * Real.pi)⌋ = k := by
    rw [Int.floor_eq_iff, le_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> linarith
  rw [this]; ring

end ProjModel.Gen.angle

namespace ProjModel.Gen.coord

open LotC

/-- `normalized` keeps the latitude, moves the longitude by whole turns, and puts it within `180°` (and the
`1e-12` radian of `adjlon`). -/
theorem Geographic.normalized_spec (p : Geographic ℝ) :
    p.normalized.lat_deg = p.lat_deg ∧ (∃ k : ℤ, p.normalized.lon_deg = p.lon_deg - 360 * k) ∧
      |p.normalized.lon_deg| < 180 + 1.0e-12 * (180 / Real.pi) := by
  have hp := Real.pi_pos
  refine ⟨rfl, ?_, ?_⟩
  · obtain ⟨k, h⟩ := angle.adjlon_congr (Rs.toRadians p.lon_deg)
    refine ⟨k, ?_⟩
    simp only [Geographic.normalized, h]
    simp only [Rs.toDegrees, Rs.toRadians, num_mul, num_div, num_pi, num_ofScientific]
    field_simp
    norm_num
    ring
  · have h := angle.adjlon_range (Rs.toRadians p.lon_deg)
    simp only [Geographic.normalized]
    generalize angle.adjlon (Rs.toRadians p.lon_deg) = r at h
    simp only [Rs.toDegrees, num_mul, num_div, num_pi, num_ofScientific]
    have h180 : (180.0 : ℝ) = 180 := by norm_num
    rw [h180, abs_mul, abs_of_pos (by positivity : 0 < 180 / Real.pi)]
    calc |r| * (180 / Real.pi) < (Real.pi + 1.0e-12) * (180 / Real.pi) := by
          apply mul_lt_mul_of_pos_right h; positivity
      _ = _ := by field_simp

end ProjModel.Gen.coord

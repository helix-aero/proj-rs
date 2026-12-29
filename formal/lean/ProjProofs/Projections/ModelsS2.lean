import ProjProofs.Core.Ellipsoid
import ProjModel.Gen.projections.s2.s02

/-! # `s2`: face coordinates, face choice, refusals and `build` -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.s2

open Real LemmasB

/-- `uv_to_st` undoes `st_to_uv` on the unit interval, for the linear, quadratic and identity maps. -/
theorem uv_st (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) (uv : Uv) (huv : uv ≠ .Tangent) :
    uv_to_st (st_to_uv s uv) uv = s := by
  unfold st_to_uv uv_to_st
  cases uv
  · num_goal
    norm_num
    ring
  · num_goal
    norm_num only
    by_cases h : 1 / 2 ≤ s
    · have hn : (0 : ℝ) ≤ (4 * s * s - 1) / 3 := by nlinarith
      rw [ite_eq_left h, ite_eq_left hn, show 1 + 3 * ((4 * s * s - 1) / 3) = (2 * s) ^ 2 by ring, sqrt_sq (by linarith)]
      ring
    · have hn : ¬ (0 : ℝ) ≤ (1 - 4 * (1 - s) * (1 - s)) / 3 := by
        push Not at h ⊢; nlinarith
      rw [ite_eq_right h, ite_eq_right hn, show 1 - 3 * ((1 - 4 * (1 - s) * (1 - s)) / 3) = (2 * (1 - s)) ^ 2 by ring,
        sqrt_sq (by linarith)]
      ring
  · exact absurd rfl huv
  · rfl

/-- The linear and quadratic maps send the unit interval of a face into `[-1, 1]`, ends to ends. -/
theorem st_to_uv_range (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) (uv : Uv) (huv : uv = .Linear ∨ uv = .Quadratic) :
    -1 ≤ st_to_uv s uv ∧ st_to_uv s uv ≤ 1 ∧ st_to_uv (0 : ℝ) uv = -1 ∧ st_to_uv (1 : ℝ) uv = 1 := by
  unfold st_to_uv
  rcases huv with rfl | rfl
  · num_goal
    norm_num
    exact ⟨h0, by linarith⟩
  · num_goal
    norm_num only
    refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;> split <;> nlinarith

/-- Every face coordinate pair gives a point of the unit sphere. -/
theorem face_uv_unit (face : Int) (u v : ℝ) :
    let p := face_uv_to_xyz face u v
    p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := by
  intro p
  have hq : 0 < 1 + u * u + v * v := by nlinarith [mul_self_nonneg u, mul_self_nonneg v]
  have hm : (1 / √(1 + u * u + v * v)) ^ 2 * (1 + u * u + v * v) = 1 := by
    rw [div_pow, sq_sqrt hq.le]; field_simp
  simp only [p, face_uv_to_xyz]
  num_goal
  generalize 1 / √(1 + u * u + v * v) = m at *
  split <;> simp only <;> linear_combination hm

/-- The face coordinates of the point built from `(u, v)` are `(u, v)`: the other direction of `xyz_uv`. -/
theorem uv_xyz (face : Int) (u v : ℝ) :
    let p := face_uv_to_xyz face u v
    xyz_to_face_uv face p.1 p.2.1 p.2.2 = (u, v) := by
  intro p
  have hq : 0 < 1 + u * u + v * v := by nlinarith [mul_self_nonneg u, mul_self_nonneg v]
  have hm : (1 / √(1 + u * u + v * v)) ≠ 0 := (div_pos one_pos (sqrt_pos.mpr hq)).ne'
  simp only [p, face_uv_to_xyz]
  num_goal
  try simp only [lit1]
  generalize 1 / √(1 + u * u + v * v) = m at *
  unfold xyz_to_face_uv
  split <;> (try split) <;> (try (exfalso; omega)) <;> (try contradiction) <;> num_goal <;>
    simp only [Prod.mk.injEq] <;> constructor <;> field_simp

/-- The face `build` picks for an origin holds that origin: it lies on the side of the face's axis.
Longitudes up to `±π`, latitudes up to the poles. -/
theorem face_from_origin_holds (phi0 lam0 : ℝ) (hp : |phi0| ≤ π / 2) (hl : |lam0| ≤ π) :
    let f := face_from_origin phi0 lam0
    0 ≤ f ∧ f ≤ 5 ∧
    0 < (match f with
      | 0 => cos phi0 * cos lam0 | 1 => cos phi0 * sin lam0 | 2 => sin phi0
      | 3 => -(cos phi0 * cos lam0) | 4 => -(cos phi0 * sin lam0) | _ => -sin phi0) := by
  intro f
  have hpi := pi_pos
  obtain ⟨p1, p2⟩ := abs_le.mp hp
  obtain ⟨l1, l2⟩ := abs_le.mp hl
  have h2 : (Rs.fracPi2 : ℝ) = π / 2 := by show π / (2.0 : ℝ) = π / 2; norm_num
  have h8 : (Rs.fracPi8 : ℝ) = π / 8 := by show π / (8.0 : ℝ) = π / 8; norm_num
  simp only [f, face_from_origin]
  num_goal
  simp only [h2, h8, fracPi4_real, lit0]
  split_ifs with a b c d e
  · exact ⟨by norm_num, by norm_num, sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
  · exact ⟨by norm_num, by norm_num, by
      show 0 < -sin phi0
      rw [← sin_neg]; exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
  all_goals
    have hc : 0 < cos phi0 := cos_pos_of_mem_Ioo ⟨by linarith [not_le.mp b], by linarith [not_le.mp a]⟩
  · obtain ⟨c1, c2⟩ := abs_le.mp c
    exact ⟨by norm_num, by norm_num, mul_pos hc (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)⟩
  · have := abs_of_pos e
    exact ⟨by norm_num, by norm_num,
      mul_pos hc (sin_pos_of_pos_of_lt_pi e (by linarith [not_le.mp c]))⟩
  · have hn : lam0 ≤ 0 := not_lt.mp e
    rw [abs_of_nonpos hn] at c d
    refine ⟨by norm_num, by norm_num, ?_⟩
    show 0 < -(cos phi0 * sin lam0)
    rw [← mul_neg, ← sin_neg]
    exact mul_pos hc (sin_pos_of_pos_of_lt_pi (by linarith [not_le.mp c]) (by linarith))
  · refine ⟨by norm_num, by norm_num, ?_⟩
    show 0 < -(cos phi0 * cos lam0)
    rw [← mul_neg, ← cos_abs lam0]
    exact mul_pos hc (neg_pos.mpr (cos_neg_of_pi_div_two_lt_of_lt (by linarith [not_le.mp d]) (by linarith)))

/-- A latitude in range is kept and the longitude reduced, without `+geoc` or `+over`. -/
theorem S2.prepare_in_range (self : S2 ℝ) (hg : self.frame.geoc = false) (ho : self.frame.over = false)
    (lon lat : ℝ) (h : |lat| ≤ π / 2) : S2.prepare self lon lat = .ok (lon |> Gen.angle.adjlon, lat) := by
  unfold S2.prepare
  num_goal
  simp only [ite_eq_right (not_lt.mpr h), hg, ho, Bool.false_eq_true, not_false_eq_true, ite_false, ite_true]

/-- A latitude past the north pole by more than `1e-12` is refused. -/
theorem S2.prepare_north (self : S2 ℝ) (lon lat : ℝ) (h : π / 2 + 1.0e-12 < lat) :
    S2.prepare self lon lat = .error .InvalidCoord := by
  have h2 : (Rs.fracPi2 : ℝ) = π / 2 := by show π / (2.0 : ℝ) = π / 2; norm_num
  have hpos : 0 < lat := by
    have := pi_pos
    have : (0 : ℝ) < 1.0e-12 := by norm_num
    linarith
  have habs : π / 2 < |lat| := by
    rw [abs_of_pos hpos]
    have : (0 : ℝ) < 1.0e-12 := by norm_num
    linarith
  unfold S2.prepare EPS_LAT
  num_goal
  simp only [h2, lit0, habs, hpos, show (1.0e-12 : ℝ) < lat - π / 2 by linarith, not_true, or_self, ite_true,
    ite_false]

end ProjModel.Gen.projections.s2

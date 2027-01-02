import ProjProofs.Reals
import ProjModel.Gen.projections.qsc.s01
import ProjModel.Gen.projections.interrupt.s00
import ProjModel.Gen.projections.tmerczoned.s01

/-! # Zones and faces: the sector of a face of `qsc`, the seams of `igh`, the zones of `tmerczoned` -/

namespace ProjModel.Gen.projections

open Real

namespace qsc

/-- The quarter turns that `equat_theta` takes off. -/
noncomputable def quarter : Area → ℝ
  | .A0 => 0
  | .A1 => π / 2
  | .A2 => π
  | .A3 => -(π / 2)

private theorem fracPi4 : (Rs.fracPi4 : ℝ) = π / 4 := by
  show π / (4.0 : ℝ) = π / 4
  norm_num

/-- Away from the centre of the face, the angle kept is the one of the sector: at most an eighth of a turn, and the direction
`(x, y)` is that angle after the quarter turns of the sector. -/
theorem pb_equat_theta (phi x y : ℝ) (h : 1.0e-10 ≤ phi) :
    |(equat_theta phi y x).1| ≤ π / 4 ∧
      ‖(⟨x, y⟩ : ℂ)‖ * cos ((equat_theta phi y x).1 + quarter (equat_theta phi y x).2) = x ∧
      ‖(⟨x, y⟩ : ℂ)‖ * sin ((equat_theta phi y x).1 + quarter (equat_theta phi y x).2) = y := by
  have hx := Complex.norm_mul_cos_arg (⟨x, y⟩ : ℂ)
  have hy := Complex.norm_mul_sin_arg (⟨x, y⟩ : ℂ)
  have b1 := Complex.neg_pi_lt_arg (⟨x, y⟩ : ℂ)
  have b2 := Complex.arg_le_pi (⟨x, y⟩ : ℂ)
  dsimp only at hx hy
  unfold equat_theta EPS10
  simp only [num_abs, num_atan2, fracPi2_real, fracPi4, num_pi, Id.run, pure, show (0.0 : ℝ) = 0 by norm_num]
  rw [ite_eq_right (not_lt.mpr h)]
  generalize Complex.arg (⟨x, y⟩ : ℂ) = a at *
  split_ifs with c1 c2 c3 c4
  · refine ⟨c1, ?_⟩
    simpa [quarter] using ⟨hx, hy⟩
  · refine ⟨abs_le.mpr ⟨by linarith [c2.1], by linarith [c2.2]⟩, ?_⟩
    simpa [quarter] using ⟨hx, hy⟩
  · have : π / 2 + π / 4 < a := by
      rcases c3 with c | c
      · exact c
      · linarith [pi_pos]
    refine ⟨abs_le.mpr ⟨by linarith, by linarith [pi_pos]⟩, ?_⟩
    simpa [quarter] using ⟨hx, hy⟩
  · have : a ≤ -(π / 2 + π / 4) := by
      rcases c3 with c | c
      · linarith [pi_pos]
      · exact c
    refine ⟨abs_le.mpr ⟨by linarith [pi_pos], by linarith⟩, ?_⟩
    simp only [quarter]
    rw [show a + π + π = a + 2 * π by ring, cos_add_two_pi, sin_add_two_pi]
    exact ⟨hx, hy⟩
  · rw [not_or, not_lt, not_le] at c3
    have : a < -(π / 4) := by
      by_contra k
      rw [not_lt] at k
      rw [not_le, lt_abs] at c1
      rcases c1 with c | c
      · exact c2 ⟨c, c3.1⟩
      · linarith
    refine ⟨abs_le.mpr ⟨by linarith [c3.2], by linarith⟩, ?_⟩
    simpa [quarter] using ⟨hx, hy⟩

end qsc

namespace interrupt

/-- A lobe covers its longitudes and `1e-10` more on each side. -/
theorem pb_covers_iff (lam lo hi : ℝ) : covers lam lo hi = true ↔ lo - 1.0e-10 ≤ lam ∧ lam ≤ hi + 1.0e-10 := by
  unfold covers EPS
  simp

/-- The abscissa drawn for a seam is the one of the projection at the seam, for a projection that stretches longitudes `K`
times at most: the miss is `K · 1e-10`. -/
theorem pb_seam_close (f : ℝ → ℝ → ℝ × ℝ) (lam phi K : ℝ) (h : ∀ d, |d| ≤ 1.0e-10 → |(f (lam + d) phi).1 - (f lam phi).1| ≤ K * |d|) :
    |seam f lam phi - (f lam phi).1| ≤ K * 1.0e-10 := by
  have p : |(1.0e-10 : ℝ)| = 1.0e-10 := abs_of_pos (by norm_num)
  have a := h 1.0e-10 p.le
  have b := h (-1.0e-10) (by rw [abs_neg, p])
  rw [abs_neg] at b
  rw [p] at a b
  unfold seam EPS
  dsimp only
  rw [sub_eq_add_neg lam]
  rw [abs_le] at a b ⊢
  norm_num at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- On a seam of a projection linear in longitude (every zone of `igh` near the equator) the seam is exact. -/
theorem pb_seam_linear (f : ℝ → ℝ → ℝ × ℝ) (lam phi k c : ℝ) (h : ∀ l, (f l phi).1 = c + k * l) :
    seam f lam phi = (f lam phi).1 := by
  unfold seam
  dsimp only
  rw [h, h, h]
  norm_num
  ring

end interrupt

namespace tmerczoned

/-- The longitude given back is the one the forward direction took: its centre is subtracted there and added here. -/
theorem Zoned.pb_longitude (self : Zoned ℝ) (zone : ℤ) (lam : ℝ) :
    self.longitude zone (lam - ((zone : ℝ) - 0.5) * self.zone_width) = lam := by
  unfold Zoned.longitude
  simp

/-- Two zones hold the same coordinates, one false easting apart. -/
theorem Zoned.pb_inverse_in_shift (self : Zoned ℝ) (zone k : ℤ) (x y : ℝ) :
    self.inverse_in (zone + k) (x + k * self.offset) y = self.inverse_in zone x y := by
  unfold Zoned.inverse_in
  simp only [num_ofInt]
  rw [show x + k * self.offset - ((zone + k : ℤ) : ℝ) * self.offset = x - (zone : ℝ) * self.offset by push_cast; ring]

end tmerczoned

end ProjModel.Gen.projections

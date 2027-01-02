import ProjProofs.Core.T3Real

namespace ProjModel

open Gen.outside

noncomputable section

theorem t3_below_iff (L : ℝ) (p : Packet ℝ) :
    t3AllBelow L p = true ↔ ∀ k (h : k < p.lanes.size), |p.lanes[k]| < L := by
  unfold t3AllBelow PacketMask.all Packet.abs Packet.lt Packet.test Packet.each Packet.splat_like
  rw [Array.all_eq_true]
  simp

theorem t3_below_one (L x : ℝ) : t3AllBelow L ⟨#[x]⟩ = decide (|x| < L) := by
  unfold t3AllBelow; t3_ones [num_abs]

theorem t3_below_cut (L : ℝ) (p : Packet ℝ) (i : Nat) (h : t3AllBelow L p = true) : t3AllBelow L (t3Cut i 1 p) = true := by
  rw [t3_below_iff] at h ⊢
  intro k hk
  rw [t3_size_cut] at hk
  simp only [t3Cut, Array.getElem_extract]
  exact h _ _

theorem t3_quotient_bound (s : ℝ) (h0 : 0 ≤ s) : -1 ≤ t3AtanQuotient s ∧ t3AtanQuotient s ≤ 0 := by
  unfold t3AtanQuotient
  have h2 := pow_nonneg h0 2
  have h3 := pow_nonneg h0 3
  have h4 := pow_nonneg h0 4
  have h5 := pow_nonneg h0 5
  have hq : 0 < 1.945506571482613964425e2 + 4.853903996359136964868e2 * s + 4.328810604912902668951e2 * s ^ 2
    + 1.650270098316988542046e2 * s ^ 3 + 2.485846490142306297962e1 * s ^ 4 + s ^ 5 := by positivity
  constructor
  · rw [le_div_iff₀ hq]; norm_num; nlinarith
  · rw [div_nonpos_iff]; right; exact ⟨by norm_num; nlinarith, hq.le⟩

theorem t3_rational_neg (z : ℝ) : t3AtanRational (-z) = -t3AtanRational z := by
  unfold t3AtanRational; rw [neg_sq]; ring

theorem t3_rational_nonneg (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) : 0 ≤ t3AtanRational z := by
  have := t3_quotient_bound (z ^ 2) (sq_nonneg z)
  unfold t3AtanRational
  have h3 : z ^ 3 ≤ z := by nlinarith [mul_nonneg h0 h0]
  have h4 : 0 ≤ z ^ 3 := pow_nonneg h0 3
  nlinarith [mul_nonneg h4 (by linarith [this.1] : (0 : ℝ) ≤ t3AtanQuotient (z ^ 2) + 1)]

/-- What `atan` gives for one lane over `ℝ`: Cephes' reduction of `|x|` at 0.66 and at `tan(3π/8)`, the rational of
the reduced number, the constant of the interval, then the sign of `x`. -/
def t3Atan (x : ℝ) : ℝ :=
  if |x| < 0.66 then t3AtanRational x
  else
    let v := if |x| ≤ 2.414213562373095 then
        t3AtanRational ((|x| - 1) / (|x| + 1)) + 6.1232339957367660359e-17 * 0.5 + Real.pi / 4
      else t3AtanRational (-1 / |x|) + 6.1232339957367660359e-17 + Real.pi / 2
    if x < 0 then -|v| else |v|

theorem t3_atan_general (x : ℝ) :
    ((((Gen.simd.math.atan_rational ((Packet.select ((Packet.abs ⟨#[x]⟩).ge (Packet.splat_like ⟨#[x]⟩ Gen.simd.math.ATAN_SMALL))
      (Packet.select ((Packet.abs ⟨#[x]⟩).le (Packet.splat_like ⟨#[x]⟩ Gen.simd.math.TAN_3PI_8))
        ((Packet.abs ⟨#[x]⟩).sub (Packet.splat_like ⟨#[x]⟩ 1.0)) (Packet.splat_like ⟨#[x]⟩ 1.0).neg) (Packet.abs ⟨#[x]⟩)).div
      (Packet.select ((Packet.abs ⟨#[x]⟩).ge (Packet.splat_like ⟨#[x]⟩ Gen.simd.math.ATAN_SMALL))
        (Packet.select ((Packet.abs ⟨#[x]⟩).le (Packet.splat_like ⟨#[x]⟩ Gen.simd.math.TAN_3PI_8))
          ((Packet.abs ⟨#[x]⟩).add (Packet.splat_like ⟨#[x]⟩ 1.0)) (Packet.abs ⟨#[x]⟩)) (Packet.splat_like ⟨#[x]⟩ 1.0)))).add
      (Packet.select ((Packet.abs ⟨#[x]⟩).ge (Packet.splat_like ⟨#[x]⟩ Gen.simd.math.ATAN_SMALL))
        (Packet.select ((Packet.abs ⟨#[x]⟩).le (Packet.splat_like ⟨#[x]⟩ Gen.simd.math.TAN_3PI_8))
          (Packet.splat_like ⟨#[x]⟩ (Gen.simd.math.PIO2_MID * 0.5)) (Packet.splat_like ⟨#[x]⟩ Gen.simd.math.PIO2_MID))
        (Packet.splat_like ⟨#[x]⟩ 0.0))).add
      (Packet.select ((Packet.abs ⟨#[x]⟩).ge (Packet.splat_like ⟨#[x]⟩ Gen.simd.math.ATAN_SMALL))
        (Packet.select ((Packet.abs ⟨#[x]⟩).le (Packet.splat_like ⟨#[x]⟩ Gen.simd.math.TAN_3PI_8))
          (Packet.splat_like ⟨#[x]⟩ Rs.fracPi4) (Packet.splat_like ⟨#[x]⟩ Rs.fracPi2))
        (Packet.splat_like ⟨#[x]⟩ 0.0))).copysign ⟨#[x]⟩ : Packet ℝ) = ⟨#[t3Atan x]⟩ := by
  t3_ones [t3_atan_rational_real]
  congr 2
  unfold t3Atan Gen.simd.math.ATAN_SMALL Gen.simd.math.TAN_3PI_8 Gen.simd.math.PIO2_MID
  have h4 : (Rs.fracPi4 : ℝ) = Real.pi / 4 := by
    show Real.pi / (4.0 : ℝ) = Real.pi / 4
    norm_num
  rw [fracPi2_real, h4]
  simp only [num_abs, num_copysign, num_ofScientific]
  by_cases h : |x| < 0.66
  · have h' : ¬ |x| ≥ (0.66 : ℝ) := not_le.mpr h
    simp only [h, h', decide_false, ite_true, Bool.false_eq_true, ite_false]
    norm_num
    have hp := t3_rational_nonneg |x| (abs_nonneg x) (h.le.trans (by norm_num))
    rw [abs_of_nonneg hp]
    split
    · rename_i hx; rw [abs_of_neg hx, t3_rational_neg, neg_neg]
    · rename_i hx; rw [abs_of_nonneg (not_lt.mp hx)]
  · have h' : |x| ≥ (0.66 : ℝ) := not_lt.mp h
    simp only [h, h', decide_true, ite_true, ite_false, decide_eq_true_eq]
    by_cases h2 : |x| ≤ 2.414213562373095
    · simp only [h2, ite_true]; norm_num
    · simp only [h2, ite_false]; norm_num

/-- `atan` over `ℝ` on one lane. -/
theorem t3_atan_one_real (x : ℝ) : Packet.atan ⟨#[x]⟩ = ⟨#[t3Atan x]⟩ := by
  have hb := t3_below_one Gen.simd.math.ATAN_SMALL x
  unfold t3AllBelow at hb
  unfold Packet.atan
  simp only [Id.run, pure]
  rw [hb]
  split
  · rename_i h
    have h' : |x| < 0.66 := of_decide_eq_true h
    show Gen.simd.math.atan_rational ⟨#[x]⟩ = _
    rw [t3_atan_rational_real]
    unfold t3Atan
    simp only [h', ite_true]
  · exact t3_atan_general x

/-- Over `ℝ` the lanes of `atan` do not depend on each other: the short path that a packet of small lanes takes gives
the same numbers as the general one. -/
theorem t3_atan_lane_real (p : Packet ℝ) (i : Nat) (hi : i < p.lanes.size) :
    t3Cut i 1 p.atan = (t3Cut i 1 p).atan := by
  by_cases hb : t3AllBelow Gen.simd.math.ATAN_SMALL p = true
  · exact t3_cut_atan i 1 p (by rw [hb, t3_below_cut _ _ _ hb])
  · have hc := t3_cut_one i p hi
    rw [hc, t3_atan_one_real, ← t3_atan_general, ← hc]
    unfold t3AllBelow at hb
    unfold Packet.atan
    simp only [Id.run, pure]
    rw [ite_eq_right hb]
    t3_cuts [t3_cut_atan_rational]

end
end ProjModel

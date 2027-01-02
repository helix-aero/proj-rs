import ProjProofs.LemmasB
import ProjModel.Gen.projmath

/-! # `projmath`: the trigonometric series of the auxiliary latitudes -/

namespace ProjModel.Gen.projmath

open Real LemmasB

/-- `clenshaw` sums `f₀ sin 2ζ + f₁ sin 4ζ + f₂ sin 6ζ + …`, whatever the number of coefficients. -/
theorem clenshaw_eq (ζ : ℝ) (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) :
    clenshaw (sin ζ) (cos ζ) f = ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * ζ) := by
  unfold clenshaw
  simp only [Id.run]
  num_goal
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hx : 2 * (cos ζ - sin ζ) * (cos ζ + sin ζ) = 2 * cos (2 * ζ) := by
    rw [cos_two_mul]; linear_combination -2 * sin_sq_add_cos_sq ζ
  rw [hx]
  refine forIn_rule_id _ (fun n (b : ℝ × ℝ × ℤ) => 0 ≤ b.2.2 ∧ b.2.2 ≤ n ∧
      ∑ j ∈ Finset.Ico b.2.2.toNat f.size, f.getD j default * sin (2 * (j + 1) * ζ) =
        b.1 * sin (2 * (b.2.2 + 1) * ζ) - b.2.1 * sin (2 * b.2.2 * ζ) ∧ b.2.2.toNat ≤ f.size)
    (fun (b : ℝ × ℝ × ℤ) => 2 * sin ζ * cos ζ * b.1 = ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * ζ))
    ?_ ?_ ?_ _ _ ?_
  · rintro n a ⟨u0, u1, k⟩ b' ⟨h1, h2, h3, h4⟩ h
    try simp only at h1 h2 h3 h4 h
    split at h
    · cases h
    rename_i hk
    cases h
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨(k - 1).toNat, by omega⟩
    have e1 : ((m : ℤ) + 1).toNat = m + 1 := by omega
    have e2 : ((m : ℤ) + 1 - 1).toNat = m := by omega
    rw [e1] at h3 h4
    refine ⟨by simp only; omega, by simp only; push_cast at h2; omega, ?_, by simp only; omega⟩
    simp only [e2, Rs.idx]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), h3]
    push_cast
    have t1 : sin (2 * ((m : ℝ) + 1 + 1) * ζ) = 2 * cos (2 * ζ) * sin (2 * ((m : ℝ) + 1) * ζ) - sin (2 * m * ζ) := by
      rw [show 2 * ((m : ℝ) + 1 + 1) * ζ = 2 * (m + 1) * ζ + 2 * ζ by ring,
        show 2 * (m : ℝ) * ζ = 2 * (m + 1) * ζ - 2 * ζ by ring, sin_add, sin_sub]
      ring
    rw [t1, show (m : ℝ) + 1 - 1 = m by ring]
    ring
  · rintro n a ⟨u0, u1, k⟩ b' ⟨h1, h2, h3, h4⟩ h
    try simp only at h1 h2 h3 h4 h
    split at h
    · rename_i hk
      cases h
      obtain rfl : k = 0 := by omega
      simp only [Int.toNat_zero, Int.cast_zero, zero_add, mul_zero, zero_mul, sin_zero, sub_zero, mul_one] at h3
      rw [Finset.range_eq_Ico, h3, sin_two_mul]; ring
    · cases h
  · rintro ⟨u0, u1, k⟩ ⟨h1, h2, h3, h4⟩
    try simp only at h1 h2 h3 h4
    obtain rfl : k = 0 := by push_cast at h2; omega
    simp only [Int.toNat_zero, Int.cast_zero, zero_add, mul_zero, zero_mul, sin_zero, sub_zero, mul_one] at h3
    rw [Finset.range_eq_Ico, h3, sin_two_mul]; ring
  · refine ⟨by simp, ?_, by simp, by simp⟩
    show (f.size : ℤ) ≤ _
    simp only [List.length_range', Rs.loopFuel] at *
    omega

/-- A latitude of `auxlat_convert`: `ζ + Σ fⱼ sin 2(j+1)ζ`. -/
theorem auxlat_eq (ζ : ℝ) (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) :
    auxlat_convert ζ f = ζ + ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * ζ) := by
  unfold auxlat_convert auxlat_convert_sincos
  num_goal
  rw [clenshaw_eq ζ f hf]

/-- Every auxiliary latitude is odd, and fixes the equator and the poles exactly. -/
theorem auxlat_odd (ζ : ℝ) (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) :
    auxlat_convert (-ζ) f = -auxlat_convert ζ f := by
  rw [auxlat_eq _ f hf, auxlat_eq _ f hf, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_neg, sin_neg]; ring

theorem auxlat_equator (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) : auxlat_convert 0 f = 0 := by
  rw [auxlat_eq _ f hf]; simp

theorem auxlat_pole (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) : auxlat_convert (π / 2) f = π / 2 := by
  rw [auxlat_eq _ f hf, add_eq_left]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [show 2 * ((j : ℝ) + 1) * (π / 2) = ((j + 1 : ℕ) : ℝ) * π by push_cast; ring, sin_nat_mul_pi, mul_zero]

/-- The series moves a latitude by at most the sum of its coefficients. -/
theorem auxlat_near (ζ : ℝ) (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) :
    |auxlat_convert ζ f - ζ| ≤ ∑ j ∈ Finset.range f.size, |f.getD j default| := by
  rw [auxlat_eq _ f hf, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

/-- The series that go from one latitude to another have six coefficients, when the table has them. -/
theorem coeffs_size (n : ℝ) (i o : AuxLat) (f : Array ℝ) (h : auxlat_coeffs n i o = some f) : f.size = 6 := by
  unfold auxlat_coeffs at h
  simp only [Id.run, bind, pure] at h
  split at h
  · cases h
  have h0 : (Array.replicate (Int.toNat (ORDER (α := ℝ))) (0.0 : ℝ)).size = 6 := by
    rw [Array.size_replicate]; rfl
  split at h <;>
  · simp only [← Array.forIn_toList, Option.some.injEq] at h
    rw [← h]
    refine forIn_rule_id _ (fun _ (b : ℤ × ℝ × Array ℝ) => b.2.2.size = 6) (fun (b : ℤ × ℝ × Array ℝ) => b.2.2.size = 6)
      ?_ ?_ (fun _ h => h) _ _ h0
    · intro n a b b' hI hs
      cases hs
      simpa [Rs.setIdx] using hI
    · intro n a b b' hI hs
      cases hs

/-- The meridian arc of `Meridian::new`: odd, and exact at the equator and at the poles, where the arc is a quarter of
the rectifying circle; the inverse gives these points back exactly. -/
theorem meridian_landmarks (n : ℝ) (hr : (Meridian.new n).radius ≠ 0) :
    Meridian.forward (Meridian.new n) 0 = 0 ∧
      Meridian.forward (Meridian.new n) (π / 2) = (Meridian.new n).radius * (π / 2) ∧
      Meridian.inverse (Meridian.new n) (Meridian.forward (Meridian.new n) (π / 2)) = π / 2 ∧
      (∀ phi, Meridian.forward (Meridian.new n) (-phi) = -Meridian.forward (Meridian.new n) phi) ∧
      ∀ s, Meridian.inverse (Meridian.new n) (-s) = -Meridian.inverse (Meridian.new n) s := by
  have size : ∀ i o, ((auxlat_coeffs n i o).getD default).size ≤ Rs.loopFuel := by
    intro i o
    cases h : auxlat_coeffs n i o with
    | none => exact Nat.zero_le _
    | some f => rw [Option.getD_some, coeffs_size n i o f h]; simp [Rs.loopFuel]
  have h1 : (Meridian.new n).to_mu.size ≤ Rs.loopFuel := size _ _
  have h2 : (Meridian.new n).to_phi.size ≤ Rs.loopFuel := size _ _
  generalize Meridian.new n = m at *
  unfold Meridian.forward Meridian.inverse
  num_goal
  refine ⟨by rw [auxlat_equator _ h1, mul_zero], by rw [auxlat_pole _ h1], ?_, fun phi => ?_, fun s => ?_⟩
  · rw [auxlat_pole _ h1, mul_div_cancel_left₀ _ hr, auxlat_pole _ h2]
  · rw [auxlat_odd _ _ h1, mul_neg]
  · rw [neg_div, auxlat_odd _ _ h2]

/-- With coefficients all zero the series adds nothing. -/
theorem clenshaw_zero (s c : ℝ) (f : Array ℝ) (h : ∀ k, Rs.idx f k = 0) : clenshaw s c f = 0 := by
  unfold clenshaw
  simp only [Id.run]
  num_goal
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  refine forIn_rule_id _ (fun _ (b : ℝ × ℝ × ℤ) => b.1 = 0 ∧ b.2.1 = 0) (fun (b : ℝ × ℝ × ℤ) => 2 * s * c * b.1 = 0)
    ?_ ?_ ?_ _ _ ⟨rfl, rfl⟩
  · rintro n a ⟨u0, u1, k⟩ b' ⟨h1, h2⟩ hs
    simp only at h1 h2 hs
    split at hs
    · cases hs
    · cases hs
      simp [h1, h2, h]
  · rintro n a ⟨u0, u1, k⟩ b' ⟨h1, h2⟩ hs
    simp only at h1 h2 hs
    split at hs
    · cases hs
      simp [h1]
    · cases hs
  · rintro ⟨u0, u1, k⟩ ⟨h1, h2⟩
    simp only at h1
    simp [h1]

/-- On the sphere (`n = 0`) every coefficient is zero: all the latitudes are the same. -/
theorem coeffs_sphere (i o : AuxLat) (f : Array ℝ) (h : auxlat_coeffs 0 i o = some f) (k : Int) : Rs.idx f k = 0 := by
  unfold auxlat_coeffs at h
  simp only [Id.run, bind, pure] at h
  split at h
  · cases h
  have h0 : ∀ k, Rs.idx (Array.replicate (Int.toNat (ORDER (α := ℝ))) (0.0 : ℝ)) k = 0 := by
    intro k
    unfold Rs.idx
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split
    · rw [Option.getD_some]; norm_num
    · rfl
  split at h <;>
  · simp only [← Array.forIn_toList, Option.some.injEq] at h
    rw [← h]
    refine forIn_rule_id _ (fun _ (b : ℤ × ℝ × Array ℝ) => b.2.1 = 0 ∧ ∀ k, Rs.idx b.2.2 k = 0)
      (fun (b : ℤ × ℝ × Array ℝ) => Rs.idx b.2.2 k = 0) ?_ ?_ (fun _ h => h.2 k) _ _ ⟨rfl, h0⟩
    · rintro n a b b' ⟨h1, h2⟩ hs
      cases hs
      refine ⟨by simp only [h1]; exact zero_mul _, fun k => ?_⟩
      simp only [h1]
      have h3 := h2 k
      unfold Rs.idx Rs.setIdx at *
      rw [Array.getD_eq_getD_getElem?] at h3 ⊢
      rw [Array.getElem?_setIfInBounds]
      split
      · split
        · rw [Option.getD_some]; exact zero_mul _
        · rfl
      · exact h3
    · intro n a b b' hI hs
      cases hs

end ProjModel.Gen.projmath

import ProjProofs.LemmasA
import ProjModel.Gen.projections.cea.s01

/-! # `cea`: the cylindrical equal-area projection, on the sphere -/

namespace ProjModel.Gen.projections.cea

open Real ProjModel.LotA

theorem Cea.round_trip (self : Cea ℝ) (lam phi x y : ℝ) (hk : self.k0 ≠ 0) (hs : self.ellips = false) (h : |phi| ≤ π / 2)
    (ok : Cea.forward self lam phi = .ok (x, y)) : Cea.inverse self x y = .ok (lam, phi) := by
  unfold Cea.forward at ok
  simp only [hs, Bool.false_eq_true, ite_false, num_sin] at ok
  cases ok
  have e : sin phi / self.k0 * self.k0 = sin phi := by field_simp
  have h1 := abs_sin_le_one phi
  have hp := abs_le.mp h
  unfold Cea.inverse EPS
  simp only [hs, Bool.false_eq_true, ite_false, num_abs, num_asin, fracPi2_real, lit0, lit1, e, pure_ok]
  rw [ite_eq_right (by norm_num; linarith)]
  have e2 : self.k0 * lam / self.k0 = lam := by field_simp
  rw [e2]
  split
  · next h2 =>
    have h3 : |sin phi| = 1 := le_antisymm h1 h2
    have h4 := arcsin_sin hp.1 hp.2
    rcases eq_or_eq_neg_of_abs_eq h3 with h | h
    · rw [h, arcsin_one] at h4; rw [ite_eq_right (by rw [h]; norm_num), h4]
    · rw [h, arcsin_neg_one] at h4; rw [ite_eq_left (by rw [h]; norm_num), h4]
  · rw [arcsin_sin hp.1 hp.2]

/-- The sphere's area, exactly, whatever `lat_ts`. -/
theorem Cea.area (self : Cea ℝ) (lam phi : ℝ) (hk : self.k0 ≠ 0) (hs : self.ellips = false) :
    AreaScale (Cea.forward self) lam phi 1 := by
  refine .of_pseudo (g := fun _ => self.k0) (h := fun p => sin p / self.k0) (fun l => .of_forall fun p => ?_)
    (hasDerivAt_const _ _) ((hasDerivAt_sin phi).div_const _) (by field_simp)
  unfold Cea.forward
  simp only [hs, Bool.false_eq_true, ite_false, num_sin]; congr 2; ring

theorem Cea.inverse_error_iff (self : Cea ℝ) (x y : ℝ) (hs : self.ellips = false) :
    Cea.inverse self x y = .error .OutsideDomain ↔ 1 + 1.0e-10 < |y * self.k0| := by
  unfold Cea.inverse EPS
  simp only [hs, Bool.false_eq_true, ite_false, num_abs, lit1]
  split
  · next h => exact ⟨fun _ => by linarith, fun _ => rfl⟩
  · next h => exact ⟨fun h' => (by cases h'), fun h' => absurd (by linarith) h⟩

/-- The latitudes that come out are on the sphere. -/
theorem Cea.inverse_range (self : Cea ℝ) (x y lam phi : ℝ) (hs : self.ellips = false)
    (ok : Cea.inverse self x y = .ok (lam, phi)) : |phi| ≤ π / 2 := by
  unfold Cea.inverse EPS at ok
  simp only [hs, Bool.false_eq_true, ite_false, num_abs, lit0, lit1, fracPi2_real, num_asin, pure_ok, throw_error] at ok
  have hp := pi_pos
  split at ok
  · cases ok
  · cases ok
    split
    · split
      · rw [abs_neg, abs_of_pos (by linarith)]
      · rw [abs_of_pos (by linarith)]
    · exact abs_le.mpr ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩

end ProjModel.Gen.projections.cea

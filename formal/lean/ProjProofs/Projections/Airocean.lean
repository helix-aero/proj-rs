import ProjProofs.LemmasB
import ProjModel.Gen.projections.airocean.s00

/-! # `airocean`: Fuller's map -/

namespace ProjModel.Gen.projections.airocean

open Real LemmasB

/-- `HORIZONTAL_INV` undoes `HORIZONTAL`, both ways. -/
theorem horizontal (v : Xyz ℝ) :
    apply HORIZONTAL_INV (apply HORIZONTAL v) = v ∧ apply HORIZONTAL (apply HORIZONTAL_INV v) = v := by
  unfold apply HORIZONTAL HORIZONTAL_INV
  num_goal
  cases v
  constructor <;> simp [Rs.idx]

/-- `det` turns with its arguments and changes sign with a swap: the three tests of `in_face` have one orientation. -/
theorem det_turn (u v w : Xyz ℝ) : det u v w = det v w u ∧ det v u w = -det u v w := by
  unfold det
  num_goal
  constructor <;> ring

/-- The geocentric latitude and back, exactly, on any ellipsoid. -/
theorem Airocean.geocentric_round_trip (self : Airocean ℝ) (ha : 0 < self.a) (hb : 0 < self.b) {phi : ℝ}
    (hp : |phi| < π / 2) : Airocean.to_geodetic self (Airocean.to_geocentric self phi) = phi := by
  have hm := abs_lt.mp hp
  unfold Airocean.to_geodetic Airocean.to_geocentric
  simp only [Id.run, pure]
  num_goal
  by_cases h0 : self.es = 0
  · simp only [ite_eq_left h0]
  simp only [ite_eq_right h0]
  set r := self.b / self.a with hr
  have hr0 : 0 < r := by positivity
  have hba : self.b = r * self.a := by rw [hr]; field_simp
  set T := tan phi with hT
  have hT2 : 0 < r ^ 2 * T ^ 2 + 1 := by positivity
  set q := √(r ^ 2 * T ^ 2 + 1) with hq
  have hq0 : 0 < q := sqrt_pos.mpr hT2
  have hq2 : q ^ 2 = r ^ 2 * T ^ 2 + 1 := by rw [hq, sq_sqrt hT2.le]
  have e1 : √(r * r * T * (r * r * T) + r * r) = r * q := by
    rw [show r * r * T * (r * r * T) + r * r = (r * q) ^ 2 by rw [mul_pow, hq2]; ring, sqrt_sq (by positivity)]
  have e2 : self.b / (r * q) = self.a / q := by rw [hba]; field_simp
  have e3 : √(self.a * self.a - self.a / q * (self.a / q)) = self.a * (r * |T|) / q := by
    rw [show self.a * self.a - self.a / q * (self.a / q) = (self.a * (r * |T|) / q) ^ 2 by
      rw [div_pow, mul_pow, mul_pow, sq_abs]; field_simp; rw [hq2]; ring, sqrt_sq (by positivity)]
  have e4 : self.a * (r * |T|) / q / (r * (self.a / q)) = |T| := by field_simp
  rw [tan_arctan, e1, e2, e3, e4]
  have hs : r * r * T < 0 ↔ T < 0 := by
    constructor
    · intro h; by_contra h'; exact absurd h (not_lt.mpr (mul_nonneg (by positivity) (not_lt.mp h')))
    · intro h; exact mul_neg_of_pos_of_neg (by positivity) h
  by_cases hn : T < 0
  · have : arctan (r * r * T) < 0 := by rw [arctan_lt_zero]; exact hs.mpr hn
    simp only [this, decide_true, ite_true]
    rw [abs_of_neg hn, arctan_neg, neg_neg, hT, arctan_tan hm.1 hm.2]
  · have : ¬ arctan (r * r * T) < 0 := by rw [arctan_lt_zero]; exact fun h => hn (hs.mp h)
    simp only [this, decide_false, Bool.false_eq_true, ite_false]
    rw [abs_of_nonneg (not_lt.mp hn), hT, arctan_tan hm.1 hm.2]

end ProjModel.Gen.projections.airocean

import ProjProofs.Core.Geodesic
import ProjProofs.Core.GeodScalar

/-! # `geodesic`: exact degree trigonometry and meridian crossings -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.geodesic

open LotC

/-- `atan2dx` gives back the angle `sincosdx` was given, on `(-180, 180]`. -/
theorem areaK4_atan2_sincos (x : ℝ) (h1 : -180 < x) (h2 : x ≤ 180) :
    atan2dx (sincosdx x).1 (sincosdx x).2 = x := by
  have hp := Real.pi_pos
  have hr : (0 : ℝ) < Real.pi / 180 := by positivity
  have nz : Real.cos (x * (Real.pi / 180)) ≠ 0 ∨ Real.sin (x * (Real.pi / 180)) ≠ 0 := by
    by_contra c
    rw [not_or, not_ne_iff, not_ne_iff] at c
    have := Real.sin_sq_add_cos_sq (x * (Real.pi / 180))
    rw [c.1, c.2] at this; norm_num at this
  have m : x * (Real.pi / 180) ∈ Set.Ioc (-Real.pi) Real.pi := by
    constructor
    · have := mul_lt_mul_of_pos_right h1 hr; linarith
    · have := mul_le_mul_of_nonneg_right h2 hr.le; linarith
  have z : (⟨Real.cos (x * (Real.pi / 180)), Real.sin (x * (Real.pi / 180))⟩ : ℂ) =
      Complex.cos (x * (Real.pi / 180) : ℝ) + Complex.sin (x * (Real.pi / 180) : ℝ) * Complex.I := by
    apply Complex.ext <;>
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, -Complex.ofReal_mul, -Complex.ofReal_div]
  rw [sincosdx_eq, atan2dx_eq _ _ nz]
  show Complex.arg ⟨Real.cos (x * (Real.pi / 180)), Real.sin (x * (Real.pi / 180))⟩ / (Real.pi / 180) = x
  rw [z, Complex.arg_cos_add_sin_mul_I m, mul_div_assoc, div_self hr.ne', mul_one]

/-- Sine is odd and cosine even in `sincosdx`, for every `x` in degrees. -/
theorem areaK4_sincos_neg (x : ℝ) : sincosdx (-x) = (-(sincosdx x).1, (sincosdx x).2) := by
  simp only [sincosdx_eq, neg_mul, Real.sin_neg, Real.cos_neg]

/-- The angle of `atan2dx` is in `(-180, 180]` for every non-zero vector. -/
theorem areaK4_atan2_range (y x : ℝ) (h : x ≠ 0 ∨ y ≠ 0) : -180 < atan2dx y x ∧ atan2dx y x ≤ 180 := by
  have hr : (0 : ℝ) < Real.pi / 180 := by have := Real.pi_pos; positivity
  rw [atan2dx_eq y x h]
  have a := Complex.neg_pi_lt_arg ⟨x, y⟩
  have b := Complex.arg_le_pi ⟨x, y⟩
  constructor
  · rw [lt_div_iff₀ hr]; linarith
  · rw [div_le_iff₀ hr]; linarith

/-- Off the `x` axis, `atan2dx` is odd in `y`. -/
theorem areaK4_atan2_neg (y x : ℝ) (h : y ≠ 0) : atan2dx (-y) x = -atan2dx y x := by
  have c : (⟨x, -y⟩ : ℂ) = (starRingEnd ℂ) ⟨x, y⟩ := by apply Complex.ext <;> simp
  have n : Complex.arg ⟨x, y⟩ ≠ Real.pi := fun e => h (Complex.arg_eq_pi_iff.mp e).2
  rw [atan2dx_eq _ _ (Or.inr (neg_ne_zero.mpr h)), atan2dx_eq _ _ (Or.inr h), c, Complex.arg_conj,
    if_neg n, neg_div]

/-- Walking an edge backwards counts the opposite crossing (longitudes in `(-180, 180)`, less than
180 apart). -/
theorem areaK4_transit_swap (a b : ℝ) (ha : |a| < 180) (hb : |b| < 180) (hd : |b - a| < 180) :
    transit b a = -transit a b := by
  rw [transit_spec a b ha hb hd, transit_spec b a hb ha (by rwa [abs_sub_comm])]
  rcases lt_or_ge a 0 with p | p <;> rcases lt_or_ge b 0 with q | q <;>
    simp [p, q, not_lt.mpr, not_le.mpr]

/-- The counts of `transit_direct` along consecutive edges add up to the count of the whole path:
they depend on the two ends only, and a path back to its start counts zero. -/
theorem areaK4_transit_direct_add (a b c : ℝ) :
    transit_direct a b + transit_direct b c = transit_direct a c ∧ transit_direct b a = -transit_direct a b := by
  simp only [transit_direct_spec]; constructor <;> ring

end ProjModel.Gen.geodesic

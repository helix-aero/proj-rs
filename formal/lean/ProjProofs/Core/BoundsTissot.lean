import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjModel.Gen.gie_api.s01

/-! # `pj_factors`: the Tissot indicatrix computed from the four derivatives -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.all false

namespace ProjModel.Gen.gie_api

open LotC LotA Real
open ProjModel.Gen.engine (TransformError)

/-- Cauchy-Schwarz in the plane, in the form the areal scale needs. -/
theorem BoundsT.det_le (a b c d : ℝ) : a * d - b * c ≤ √(b ^ 2 + d ^ 2) * √(a ^ 2 + c ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine le_trans (le_abs_self _) ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * b + c * d)])

/-- The last lines of `pj_factors`, for scales `h`, `k` and an areal scale `0 < s <= h k`. -/
theorem BoundsT.axes (h k s : ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k) (s0 : 0 < s) (s1 : s ≤ h * k) :
    let t := k * k + h * h
    let A := √(t + 2 * s)
    let B := if 0 < t - 2 * s then √(t - 2 * s) else 0
    let a := 1 / 2 * (A + B)
    let b := 1 / 2 * (A - B)
    a * b = s ∧ a ^ 2 + b ^ 2 = h ^ 2 + k ^ 2 ∧ 0 < b ∧ b ≤ a := by
  intro t A B a b
  have d : 0 ≤ t - 2 * s := by
    show 0 ≤ k * k + h * h - 2 * s
    nlinarith [sq_nonneg (h - k)]
  have A2 : A ^ 2 = t + 2 * s := Real.sq_sqrt (by linarith [show 0 ≤ t from add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)])
  have B2 : B ^ 2 = t - 2 * s := by
    show (if 0 < t - 2 * s then √(t - 2 * s) else 0) ^ 2 = t - 2 * s
    split_ifs with p
    · exact Real.sq_sqrt d
    · have : t - 2 * s = 0 := le_antisymm (not_lt.mp p) d
      rw [this]; ring
  have A0 : 0 ≤ A := Real.sqrt_nonneg _
  have B0 : 0 ≤ B := by
    show 0 ≤ (if 0 < t - 2 * s then √(t - 2 * s) else 0)
    split_ifs <;> positivity
  have BA : B < A := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 1 / 2 * (A + B) * (1 / 2 * (A - B)) = s
    nlinarith
  · show (1 / 2 * (A + B)) ^ 2 + (1 / 2 * (A - B)) ^ 2 = h ^ 2 + k ^ 2
    have : t = k * k + h * h := rfl
    nlinarith
  · show 0 < 1 / 2 * (A - B)
    linarith
  · show 1 / 2 * (A - B) ≤ 1 / 2 * (A + B)
    linarith

/-- `pj_factors` on a sphere or an ellipsoid where the projection keeps the orientation (positive Jacobian):
it answers, the Tissot axes `a >= b > 0` have `a b = s` and `a² + b² = h² + k²`, the areal scale is positive and at
most `h k` once the ellipsoid scaling is applied, `theta'` is the arcsine of the normalised Jacobian whatever the
ellipsoid, the angular distortion is `2 asin((a - b) / (a + b))`, and the convergence is `-atan2(dx/dphi, dy/dphi)`. -/
theorem BoundsT.factors_spec (x_l y_p x_p y_l lat es one_es : ℝ) (hc : 0 < cos lat)
    (hes : es = 0 ∨ (0 < one_es ∧ 0 < 1 - es * sin lat ^ 2))
    (det : 0 < y_p * x_l - x_p * y_l) :
    ∃ F, factors_from_derivatives x_l y_p x_p y_l lat es one_es = .ok F ∧
      F.tissot_semimajor * F.tissot_semiminor = F.areal_scale ∧
      F.tissot_semimajor ^ 2 + F.tissot_semiminor ^ 2 = F.meridional_scale ^ 2 + F.parallel_scale ^ 2 ∧
      0 < F.tissot_semiminor ∧ F.tissot_semiminor ≤ F.tissot_semimajor ∧ 0 < F.areal_scale ∧
      F.areal_scale ≤ F.meridional_scale * F.parallel_scale ∧
      F.meridian_parallel_angle
        = arcsin ((y_p * x_l - x_p * y_l) / (√(x_p ^ 2 + y_p ^ 2) * √(x_l ^ 2 + y_l ^ 2))) ∧
      F.angular_distortion = 2 * arcsin ((F.tissot_semimajor - F.tissot_semiminor)
        / (F.tissot_semimajor + F.tissot_semiminor)) ∧
      F.meridian_convergence = -Complex.arg ⟨y_p, x_p⟩ := by
  have CS := BoundsT.det_le x_l x_p y_l y_p
  rw [mul_comm x_l y_p] at CS
  set H := √(x_p ^ 2 + y_p ^ 2) with hH
  set K := √(x_l ^ 2 + y_l ^ 2) with hK
  have HK : 0 < H * K := lt_of_lt_of_le det CS
  have H0 : 0 < H := lt_of_le_of_ne (Real.sqrt_nonneg _) (fun c => by rw [← c] at HK; simp at HK)
  have K0 : 0 < K := lt_of_le_of_ne (Real.sqrt_nonneg _) (fun c => by rw [← c] at HK; simp at HK)
  have two : (2.0 : ℝ) = 2 := by norm_num
  have half : (0.5 : ℝ) = 1 / 2 := by norm_num
  have one : (1.0 : ℝ) = 1 := by norm_num
  have zero : (0.0 : ℝ) = 0 := by norm_num
  have main : ∀ hs k r : ℝ, 0 < hs → 0 < k → 0 < r →
      (y_p * x_l - x_p * y_l) * r / cos lat ≤ hs * k →
      (y_p * x_l - x_p * y_l) * r / cos lat / (hs * k) = (y_p * x_l - x_p * y_l) / (H * K) →
      ∀ (G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Factors ℝ),
      (∀ a b c d e f, (G a b c d e f).meridional_scale = hs ∧ (G a b c d e f).parallel_scale = k ∧
        (G a b c d e f).areal_scale = (y_p * x_l - x_p * y_l) * r / cos lat ∧
        (G a b c d e f).angular_distortion = a ∧ (G a b c d e f).meridian_parallel_angle = b ∧
        (G a b c d e f).meridian_convergence = c ∧ (G a b c d e f).tissot_semimajor = d ∧
        (G a b c d e f).tissot_semiminor = e) →
      let s := (y_p * x_l - x_p * y_l) * r / cos lat
      let t := k * k + hs * hs
      let A := √(t + 2 * s)
      let B := if 0 < t - 2 * s then √(t - 2 * s) else 0
      let a := 1 / 2 * (A + B)
      let b := 1 / 2 * (A - B)
      ∃ F, (Except.mapError (fun (() : Unit) => TransformError.OutsideDomain) (Gen.projmath.aasin (s / (hs * k)))
          >>= fun th => Except.mapError (fun (() : Unit) => TransformError.OutsideDomain)
            (Gen.projmath.aasin ((a - b) / (a + b)))
          >>= fun w => .ok (G (2 * w) th (-Complex.arg ⟨y_p, x_p⟩) a b 0)) = .ok F ∧
        F.tissot_semimajor * F.tissot_semiminor = F.areal_scale ∧
        F.tissot_semimajor ^ 2 + F.tissot_semiminor ^ 2 = F.meridional_scale ^ 2 + F.parallel_scale ^ 2 ∧
        0 < F.tissot_semiminor ∧ F.tissot_semiminor ≤ F.tissot_semimajor ∧ 0 < F.areal_scale ∧
        F.areal_scale ≤ F.meridional_scale * F.parallel_scale ∧
        F.meridian_parallel_angle = arcsin ((y_p * x_l - x_p * y_l) / (H * K)) ∧
        F.angular_distortion = 2 * arcsin ((F.tissot_semimajor - F.tissot_semiminor)
          / (F.tissot_semimajor + F.tissot_semiminor)) ∧
        F.meridian_convergence = -Complex.arg ⟨y_p, x_p⟩ := by
    intro hs k r h0 k0 r0 le q G hG s t A B a b
    have s0 : 0 < s := div_pos (mul_pos det r0) hc
    have ax := BoundsT.axes hs k s h0.le k0.le s0 le
    obtain ⟨e1, e2, e3, e4⟩ : a * b = s ∧ a ^ 2 + b ^ 2 = hs ^ 2 + k ^ 2 ∧ 0 < b ∧ b ≤ a := ax
    have q1 : |s / (hs * k)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg s0.le (mul_pos h0 k0).le), div_le_one (mul_pos h0 k0)]
      exact le
    have q2 : |(a - b) / (a + b)| ≤ 1 := by
      have : 0 < a + b := by linarith
      rw [abs_of_nonneg (div_nonneg (by linarith) this.le), div_le_one this]
      linarith
    rw [aasin_of_le_one q1, aasin_of_le_one q2]
    refine ⟨_, rfl, ?_⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hG (2 * arcsin ((a - b) / (a + b))) (arcsin (s / (hs * k)))
      (-Complex.arg ⟨y_p, x_p⟩) a b 0
    rw [g1, g2, g3, g4, g5, g6, g7, g8]
    exact ⟨e1, e2, e3, e4, s0, le, by rw [show s / (hs * k) = _ from q], rfl, rfl⟩
  unfold factors_from_derivatives
  by_cases z : es = 0
  · have z' : Num.eq es (0.0 : ℝ) := by rw [zero]; exact z
    have le : (y_p * x_l - x_p * y_l) * 1 / cos lat ≤ H * (K / cos lat) := by
      rw [mul_one, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right CS hc.le
    have q : (y_p * x_l - x_p * y_l) * 1 / cos lat / (H * (K / cos lat))
        = (y_p * x_l - x_p * y_l) / (H * K) := by
      field_simp
    have m := main H (K / cos lat) 1 H0 (div_pos K0 hc) one_pos le q
      (fun a b c d e f => ⟨H, K / cos lat, (y_p * x_l - x_p * y_l) * 1 / cos lat, a, b, c, d, e, x_l, x_p, y_l, y_p⟩)
      (fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    simp only [bind, Except.bind, pure, Except.pure] at m ⊢
    rw [if_pos z', two, half]
    simp only [one, zero]
    exact m
  · have z' : ¬ Num.eq es (0.0 : ℝ) := by rw [zero]; exact z
    obtain ⟨oe, tp⟩ := hes.resolve_left z
    set T := 1 - es * sin lat ^ 2 with hT
    have eT : 1 - es * sin lat * sin lat = T := by rw [hT]; ring
    have n0 : 0 < √T := Real.sqrt_pos.mpr tp
    have nn : √T * √T = T := Real.mul_self_sqrt tp.le
    have le : (y_p * x_l - x_p * y_l) * (T * T / one_es) / cos lat
        ≤ H * (T * √T / one_es) * (K / cos lat * √T) := by
      have : H * (T * √T / one_es) * (K / cos lat * √T) = H * K * (T * T / one_es) / cos lat := by
        have : H * (T * √T / one_es) * (K / cos lat * √T) = H * K * (T * (√T * √T) / one_es) / cos lat := by ring
        rw [this, nn]
      rw [this]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right CS (by positivity)) hc.le
    have q : (y_p * x_l - x_p * y_l) * (T * T / one_es) / cos lat
        / (H * (T * √T / one_es) * (K / cos lat * √T)) = (y_p * x_l - x_p * y_l) / (H * K) := by
      have : H * (T * √T / one_es) * (K / cos lat * √T) = H * K * (T * T / one_es) / cos lat := by
        have : H * (T * √T / one_es) * (K / cos lat * √T) = H * K * (T * (√T * √T) / one_es) / cos lat := by ring
        rw [this, nn]
      rw [this]
      have : T ≠ 0 := tp.ne'
      field_simp
    have m := main (H * (T * √T / one_es)) (K / cos lat * √T) (T * T / one_es)
      (mul_pos H0 (div_pos (mul_pos tp n0) oe)) (mul_pos (div_pos K0 hc) n0)
      (div_pos (mul_pos tp tp) oe) le q
      (fun a b c d e f => ⟨H * (T * √T / one_es), K / cos lat * √T,
        (y_p * x_l - x_p * y_l) * (T * T / one_es) / cos lat, a, b, c, d, e, x_l, x_p, y_l, y_p⟩)
      (fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    simp only [bind, Except.bind, pure, Except.pure] at m ⊢
    rw [if_neg z', two, half]
    simp only [one, zero]
    rw [show (1 : ℝ) - es * Num.sin lat * Num.sin lat = T from eT]
    exact m

/-- Where the derivatives satisfy the Cauchy-Riemann equations of the sphere, the factors are those of a
conformal map: `h = k`, `a = b = h`, `s = k²`, no angular distortion, and a right angle between meridian and
parallel. -/
theorem BoundsT.factors_conformal (u v lat one_es : ℝ) (hc : 0 < cos lat) (nz : 0 < u ^ 2 + v ^ 2) :
    ∃ F, factors_from_derivatives (cos lat * u) u v (-(cos lat * v)) lat 0 one_es = .ok F ∧
      F.meridional_scale = √(u ^ 2 + v ^ 2) ∧ F.parallel_scale = √(u ^ 2 + v ^ 2) ∧
      F.areal_scale = u ^ 2 + v ^ 2 ∧ F.tissot_semimajor = √(u ^ 2 + v ^ 2) ∧
      F.tissot_semiminor = √(u ^ 2 + v ^ 2) ∧ F.angular_distortion = 0 ∧ F.meridian_parallel_angle = π / 2 ∧
      F.meridian_convergence = -Complex.arg ⟨u, v⟩ := by
  have det : u * (cos lat * u) - v * (-(cos lat * v)) = cos lat * (u ^ 2 + v ^ 2) := by ring
  obtain ⟨F, hF, ab, sq, b0, ba, s0, sle, th, om, cv⟩ :=
    BoundsT.factors_spec (cos lat * u) u v (-(cos lat * v)) lat 0 one_es hc (Or.inl rfl)
      (by rw [det]; positivity)
  set m := √(u ^ 2 + v ^ 2) with hm
  have m0 : 0 < m := Real.sqrt_pos.mpr nz
  have m2 : m ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt nz.le
  have e1 : √(v ^ 2 + u ^ 2) = m := by rw [hm, add_comm]
  have e2 : √((cos lat * u) ^ 2 + (-(cos lat * v)) ^ 2) = cos lat * m := by
    rw [show (cos lat * u) ^ 2 + (-(cos lat * v)) ^ 2 = cos lat ^ 2 * (u ^ 2 + v ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
  have zero : (0.0 : ℝ) = 0 := by norm_num
  have flds : F.meridional_scale = m ∧ F.parallel_scale = m ∧ F.areal_scale = u ^ 2 + v ^ 2 := by
    unfold factors_from_derivatives at hF
    have z' : Num.eq (0 : ℝ) (0.0 : ℝ) := by rw [zero]; rfl
    simp only [if_pos z', bind, Except.bind, pure, Except.pure] at hF
    split at hF
    · cases hF
    split at hF
    · cases hF
    injection hF with hF
    subst hF
    refine ⟨e1, ?_, ?_⟩
    · show √((cos lat * u) ^ 2 + (-(cos lat * v)) ^ 2) / cos lat = m
      rw [e2]; field_simp
    · show (u * (cos lat * u) - v * (-(cos lat * v))) * (1.0 : ℝ) / cos lat = u ^ 2 + v ^ 2
      rw [det, show (1.0 : ℝ) = 1 by norm_num]; field_simp
  obtain ⟨fh, fk, fs⟩ := flds
  rw [fh, fk] at sq
  rw [fs] at ab
  have abeq : F.tissot_semimajor = F.tissot_semiminor := by
    have : (F.tissot_semimajor - F.tissot_semiminor) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff two_ne_zero |>.mp this
    linarith
  have am : F.tissot_semimajor = m := by
    rw [← abeq] at ab
    exact (mul_self_inj (by linarith) m0.le).mp (by rw [ab, ← m2]; ring)
  refine ⟨F, hF, fh, fk, fs, am, abeq ▸ am, ?_, ?_, cv⟩
  · rw [om, abeq, sub_self, zero_div, arcsin_zero, mul_zero]
  · rw [th, det, e1, e2]
    have : cos lat * (u ^ 2 + v ^ 2) / (m * (cos lat * m)) = 1 := by
      rw [← m2]; field_simp
    rw [this, arcsin_one]

end ProjModel.Gen.gie_api

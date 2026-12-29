import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjModel.Gen.projections.tpeqd.s01

/-! # `tpeqd`: the inverse gives back the second control point -/

namespace ProjModel.Gen.projections.tpeqd

open Real ProjModel.LotA

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- The plane point `(z0 / 2, 0)`, image of the second control point, is sent back to it. The constants are those of
`build` (`build_ok`): `z0` is the distance of the control points, `a12` their azimuth, `D` their difference of
longitude, tied by the three spherical relations. -/
theorem inverse_second_point (self : Tpeqd ℝ) (p1 p2 D a12 z0 : ℝ) (hk0 : sin p1 ≠ 0 ∨ cos a12 ≠ 0)
    (hp1 : |p1| < π / 2) (hp2 : |p2| < π / 2) (z00 : 0 < z0) (z01 : z0 < π)
    (hn : cos z0 = sin p1 * sin p2 + cos p1 * cos p2 * cos D)
    (ha : sin z0 * cos a12 = cos p1 * sin p2 - sin p1 * cos p2 * cos D)
    (hb : sin z0 * sin a12 = cos p2 * sin D)
    (e2 : self.dlam2 = D * (1 / 2)) (e3 : self.hz0 = 1 / 2 * z0) (e4 : self.thz0 = tan (1 / 2 * z0))
    (e5 : self.rhshz0 = 1 / 2 / sin (1 / 2 * z0))
    (ca : self.ca = cos (arcsin (cos p1 * sin a12))) (sa : self.sa = sin (arcsin (cos p1 * sin a12)))
    (lp : ∃ m : ℤ, self.lp = Complex.arg ⟨sin p1, cos p1 * cos a12⟩ - self.hz0 - m * (2 * π))
    (lc : self.lamc = π / 2 - Complex.arg ⟨cos a12, sin a12 * sin p1⟩ - self.dlam2) :
    ∃ lam, Tpeqd.inverse self (1 / 2 * z0) 0 = .ok (lam, p2) ∧ cos lam = cos self.dlam2 ∧
      sin lam = sin self.dlam2 := by
  have hpi := pi_pos
  set h := 1 / 2 * z0 with hh
  have z2h : z0 = 2 * h := by rw [hh]; ring
  have h0 : 0 < h := by rw [hh]; linarith
  have h1 : h < π / 2 := by rw [hh]; linarith
  have cp := cos_pos_of_abs hp1
  have cq := cos_pos_of_abs hp2
  have sh : 0 < sin h := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have ch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have sz : sin z0 ≠ 0 := (sin_pos_of_pos_of_lt_pi z00 z01).ne'
  set v := cos p1 * sin a12 with hv
  have vb : |v| ≤ 1 := by
    rw [hv, abs_mul]; exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_sin_le_one _)
  obtain ⟨v1, v2⟩ := abs_le.mp vb
  have v3 : 0 ≤ 1 - v ^ 2 := by nlinarith [(sq_le_one_iff_abs_le_one v).mpr vb]
  have sa' : self.sa = v := by rw [sa, sin_arcsin v1 v2]
  set k := √(1 - v ^ 2) with hk
  have ca' : self.ca = k := by rw [ca, cos_arcsin]
  have k2 : k ^ 2 = sin p1 ^ 2 + (cos p1 * cos a12) ^ 2 := by
    rw [hk, sq_sqrt v3, hv]
    linear_combination -(sin_sq_add_cos_sq p1) - cos p1 ^ 2 * sin_sq_add_cos_sq a12
  have kp : 0 < k := by
    have q : 0 < sin p1 ^ 2 + (cos p1 * cos a12) ^ 2 := by
      rcases hk0 with z | z
      · exact add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero z) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero (mul_ne_zero cp.ne' z))
    rw [← k2] at q
    exact lt_of_le_of_ne (hk ▸ sqrt_nonneg _) (fun z => by rw [← z] at q; norm_num at q)
  set z1 : ℂ := ⟨sin p1, cos p1 * cos a12⟩ with hz1
  have n1 : ‖z1‖ = k := by
    rw [Complex.norm_def, hz1, Complex.normSq_mk]
    rw [show sin p1 * sin p1 + cos p1 * cos a12 * (cos p1 * cos a12) = k ^ 2 by rw [k2]; ring, sqrt_sq kp.le]
  have c1 : k * cos z1.arg = sin p1 := by rw [← n1]; exact Complex.norm_mul_cos_arg z1
  have s1 : k * sin z1.arg = cos p1 * cos a12 := by rw [← n1]; exact Complex.norm_mul_sin_arg z1
  set z2 : ℂ := ⟨cos a12, sin a12 * sin p1⟩ with hz2
  have n2 : ‖z2‖ = k := by
    rw [Complex.norm_def, hz2, Complex.normSq_mk]
    rw [show cos a12 * cos a12 + sin a12 * sin p1 * (sin a12 * sin p1) = k ^ 2 by
      rw [k2]; linear_combination (sin p1 ^ 2) * sin_sq_add_cos_sq a12 - (cos a12 ^ 2) * sin_sq_add_cos_sq p1,
      sqrt_sq kp.le]
  have c2 : k * cos z2.arg = cos a12 := by rw [← n2]; exact Complex.norm_mul_cos_arg z2
  have s2 : k * sin z2.arg = sin a12 * sin p1 := by rw [← n2]; exact Complex.norm_mul_sin_arg z2
  obtain ⟨m, hm⟩ := lp
  have side : h - self.lp = (z0 - z1.arg) + m * (2 * π) := by rw [hm, e3, z2h]; ring
  have cside : cos (h - self.lp) = cos (z0 - z1.arg) := by rw [side, cos_add_int_mul_two_pi]
  have sside : sin (h - self.lp) = sin (z0 - z1.arg) := by rw [side, sin_add_int_mul_two_pi]
  have kc : k * cos (z0 - z1.arg) = sin p2 := by
    have : k * cos (z0 - z1.arg) = cos z0 * sin p1 + sin z0 * cos a12 * cos p1 := by
      rw [cos_sub]; linear_combination (cos z0) * c1 + (sin z0) * s1
    rw [this, ha, hn]; linear_combination sin p2 * sin_sq_add_cos_sq p1
  have ks : k * sin (z0 - z1.arg) = cos p2 * (sin a12 * sin p1 * sin D - cos a12 * cos D) := by
    have e : k * sin (z0 - z1.arg) = sin z0 * sin p1 - cos z0 * (cos p1 * cos a12) := by
      rw [sin_sub]; linear_combination (sin z0) * c1 - (cos z0) * s1
    rw [e]
    apply mul_left_cancel₀ sz
    have sq := sin_sq_add_cos_sq z0
    have q1 := sin_sq_add_cos_sq p1
    have q2 := sin_sq_add_cos_sq p2
    have qD := sin_sq_add_cos_sq D
    have l : sin z0 * (sin z0 * sin p1 - cos z0 * (cos p1 * cos a12)) = sin p1 - cos z0 * sin p2 := by
      linear_combination sin p1 * sq - cos z0 * cos p1 * ha - cos z0 * sin p2 * q1 - cos z0 * sin p1 * hn
    have r : sin z0 * (cos p2 * (sin a12 * sin p1 * sin D - cos a12 * cos D)) =
        sin p1 * cos p2 ^ 2 - cos p1 * cos p2 * sin p2 * cos D := by
      linear_combination cos p2 * sin p1 * sin D * hb - cos p2 * cos D * ha + sin p1 * cos p2 ^ 2 * qD
    rw [l, r, hn]; linear_combination -(sin p1) * q2
  have sc : v * sin p2 = cos p2 * (sin a12 * sin p1 * cos D + cos a12 * sin D) := by
    apply mul_left_cancel₀ sz
    linear_combination (sin z0 * sin p2) * hv + (cos p1 * sin p2 - cos p2 * sin p1 * cos D) * hb
      - cos p2 * sin D * ha
  set t0 := z2.arg - π / 2 + D with ht0
  have ct0 : k * cos t0 = sin a12 * sin p1 * cos D + cos a12 * sin D := by
    rw [ht0, cos_add, cos_sub_pi_div_two, sin_sub_pi_div_two]; linear_combination cos D * s2 + sin D * c2
  have st0 : k * sin t0 = sin a12 * sin p1 * sin D - cos a12 * cos D := by
    rw [ht0, sin_add, cos_sub_pi_div_two, sin_sub_pi_div_two]; linear_combination sin D * s2 - cos D * c2
  have re : v * cos (z0 - z1.arg) = cos p2 * cos t0 := by
    apply mul_left_cancel₀ kp.ne'
    rw [show k * (v * cos (z0 - z1.arg)) = v * (k * cos (z0 - z1.arg)) by ring,
      show k * (cos p2 * cos t0) = cos p2 * (k * cos t0) by ring, kc, ct0, sc]
  have im : sin (z0 - z1.arg) = cos p2 * sin t0 := by
    apply mul_left_cancel₀ kp.ne'
    rw [ks, ← st0]; ring
  have cz2 : √(0 ^ 2 + (h + h) ^ 2) = z0 := by
    rw [show (0 : ℝ) ^ 2 + (h + h) ^ 2 = z0 ^ 2 by rw [z2h]; ring, sqrt_sq z00.le]
  have cz1 : √(0 ^ 2 + (h - h) ^ 2) = 0 := by
    rw [show (0 : ℝ) ^ 2 + (h - h) ^ 2 = 0 by ring, sqrt_zero]
  have hs : (cos z0 + 1) * tan h = 2 * cos h * sin h := by
    rw [z2h, cos_two_mul, tan_eq_sin_div_cos]; field_simp; ring
  have hd : cos z0 - 1 = -(2 * sin h * sin h) := by
    rw [z2h, cos_two_mul]; linear_combination 2 * sin_sq_add_cos_sq h
  have lq : Complex.arg ⟨2 * cos h * sin h, -(2 * sin h * sin h)⟩ = -h := by
    have := arg_polar (r := 2 * sin h) (t := -h) (by positivity) (by linarith) (by linarith)
    rw [show (⟨2 * cos h * sin h, -(2 * sin h * sin h)⟩ : ℂ) = ⟨2 * sin h * cos (-h), 2 * sin h * sin (-h)⟩ by
      apply Complex.ext <;> simp [cos_neg, sin_neg] <;> ring]
    exact this
  have hy : √((tan h * (cos z0 + 1)) ^ 2 + (-(2 * sin h * sin h)) ^ 2) * (1 / 2 / sin h) = 1 := by
    rw [mul_comm (tan h), hs]
    rw [show (2 * cos h * sin h) ^ 2 + (-(2 * sin h * sin h)) ^ 2 = (2 * sin h) ^ 2 by
      linear_combination (4 * sin h ^ 2) * sin_sq_add_cos_sq h, sqrt_sq (by positivity)]
    field_simp
  have acos1 : acos_or (1 : ℝ) = .ok 0 := by
    unfold acos_or; rw [aacos_ok (by rw [abs_one]; norm_num), arccos_one]; rfl
  have asin1 : asin_or (sin p2) = .ok p2 := by
    have b := abs_lt.mp hp2
    unfold asin_or
    rw [aasin_of_le_one (abs_sin_le_one _), arcsin_sin b.1.le b.2.le]; rfl
  have lat : self.sa * 0 + self.ca * 1 * cos (h - self.lp) = sin p2 := by
    rw [cside, ca', mul_zero, zero_add, mul_one, kc]
  refine ⟨Complex.arg ⟨self.sa * 1 * cos (h - self.lp) - self.ca * 0, 1 * sin (h - self.lp)⟩ + self.lamc, ?_, ?_⟩
  · unfold Tpeqd.inverse
    simp only [e3, e4, e5, lit0, num_hypot, num_cos, num_atan2, num_sin, cz1, cz2, cos_zero, sin_zero, add_comm (1 : ℝ),
      hs, hd, lq, neg_neg]
    have hy' : √((tan h * (cos z0 + 1)) ^ 2 + (-(2 * sin h * sin h)) ^ 2) * (1 / 2 / sin h) = 1 := hy
    change (acos_or (√((tan h * (cos z0 + 1)) ^ 2 + (-(2 * sin h * sin h)) ^ 2) * (1 / 2 / sin h)) >>= _) = _
    rw [hy', acos1]
    simp only [ok_bind]
    rw [ite_eq_right (show ¬((0 : ℝ) < 0) from lt_irrefl 0)]
    simp only [pure_ok, ok_bind, sin_zero, cos_zero]
    change (asin_or (self.sa * 0 + self.ca * 1 * cos (h - self.lp)) >>= _) = _
    rw [lat, asin1]
    rfl
  · set t := Complex.arg ⟨self.sa * 1 * cos (h - self.lp) - self.ca * 0, 1 * sin (h - self.lp)⟩ with ht
    have r1 : self.sa * 1 * cos (h - self.lp) - self.ca * 0 = cos p2 * cos t0 := by
      rw [cside, sa', mul_one, mul_zero, sub_zero, re]
    have r2 : 1 * sin (h - self.lp) = cos p2 * sin t0 := by rw [one_mul, sside, im]
    rw [r1, r2] at ht
    have nz : ‖(⟨cos p2 * cos t0, cos p2 * sin t0⟩ : ℂ)‖ = cos p2 := by
      rw [Complex.norm_def, Complex.normSq_mk]
      rw [show cos p2 * cos t0 * (cos p2 * cos t0) + cos p2 * sin t0 * (cos p2 * sin t0) = cos p2 ^ 2 by
        linear_combination (cos p2 ^ 2) * sin_sq_add_cos_sq t0, sqrt_sq cq.le]
    have ct : cos t = cos t0 := by
      have := Complex.norm_mul_cos_arg (⟨cos p2 * cos t0, cos p2 * sin t0⟩ : ℂ)
      rw [nz, ← ht] at this; exact mul_left_cancel₀ cq.ne' this
    have st' : sin t = sin t0 := by
      have := Complex.norm_mul_sin_arg (⟨cos p2 * cos t0, cos p2 * sin t0⟩ : ℂ)
      rw [nz, ← ht] at this; exact mul_left_cancel₀ cq.ne' this
    have tot : t + self.lamc = (t - t0) + self.dlam2 := by rw [lc, ht0, e2]; ring
    have c0 : cos (t - t0) = 1 := by rw [cos_sub, ct, st']; linear_combination sin_sq_add_cos_sq t0
    have s0 : sin (t - t0) = 0 := by rw [sin_sub, ct, st']; ring
    rw [tot, cos_add, sin_add, c0, s0]; constructor <;> ring

/-- The three relations hold for the `z0` and `a12` that `build` computes. -/
theorem spherical_relations (p1 p2 D : ℝ) :
    let z0 := arccos (sin p1 * sin p2 + cos p1 * cos p2 * cos D)
    let a12 := Complex.arg ⟨cos p1 * sin p2 - sin p1 * cos p2 * cos D, cos p2 * sin D⟩
    cos z0 = sin p1 * sin p2 + cos p1 * cos p2 * cos D ∧
      sin z0 * cos a12 = cos p1 * sin p2 - sin p1 * cos p2 * cos D ∧ sin z0 * sin a12 = cos p2 * sin D := by
  intro z0 a12
  set c := sin p1 * sin p2 + cos p1 * cos p2 * cos D with hc
  set z : ℂ := ⟨cos p1 * sin p2 - sin p1 * cos p2 * cos D, cos p2 * sin D⟩ with hz
  have key : c ^ 2 + ((cos p1 * sin p2 - sin p1 * cos p2 * cos D) ^ 2 + (cos p2 * sin D) ^ 2) = 1 := by
    rw [hc]
    linear_combination (cos p2 ^ 2) * sin_sq_add_cos_sq D + sin_sq_add_cos_sq p2 +
      (sin p2 ^ 2 + cos p2 ^ 2 * cos D ^ 2) * sin_sq_add_cos_sq p1
  have c1 : |c| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg (cos p1 * sin p2 - sin p1 * cos p2 * cos D), sq_nonneg (cos p2 * sin D)]
  have n : ‖z‖ = sin z0 := by
    rw [Complex.norm_def, hz, Complex.normSq_mk, show z0 = arccos c from rfl, sin_arccos]
    congr 1
    linear_combination key
  obtain ⟨l, h⟩ := abs_le.mp c1
  refine ⟨cos_arccos l h, ?_, ?_⟩
  · rw [← n]; exact Complex.norm_mul_cos_arg z
  · rw [← n]; exact Complex.norm_mul_sin_arg z

end ProjModel.Gen.projections.tpeqd

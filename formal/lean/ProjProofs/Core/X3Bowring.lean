import ProjProofs.LemmasB
import ProjModel.Gen.engine.s00

/-! # `cart`: the way back from geocentric coordinates at every height -/

namespace ProjModel.X3Bowring

noncomputable section

open Real LemmasB

/-- What the constructors of `Ellipsoid` build, for an ellipsoid at most half as flat again as the Earth. -/
structure Earthlike (e : Gen.ellipsoid.Ellipsoid ℝ) : Prop where
  a : 0 < e.a
  es0 : 0 ≤ e.es
  es1 : e.es ≤ 1 / 100
  f : e.f = 1 - √(1 - e.es)
  ra : e.ra = 1 / e.a

/-! ## The angles, as polynomials -/

theorem x3_b_cubic {su cu sb cb : ℝ} (hu : su ^ 2 + cu ^ 2 = 1) (hb : sb ^ 2 + cb ^ 2 = 1)
    (hd : 0 ≤ cu * cb + su * sb) :
    |cb * su ^ 3 + sb * cu ^ 3 - sb * cb| ≤ 2 * (su * cb - cu * sb) ^ 2 := by
  set D := cu * cb + su * sb with hD
  set d := su * cb - cu * sb with hd'
  set P := su * cb + cu * sb with hP
  set Q := cu * cb - su * sb with hQ
  have h1 : D ^ 2 + d ^ 2 = 1 := by rw [hD, hd']; linear_combination (sb ^ 2 + cb ^ 2) * hu + hb
  have h2 : P ^ 2 + Q ^ 2 = 1 := by rw [hP, hQ]; linear_combination (sb ^ 2 + cb ^ 2) * hu + hb
  have hD1 : D ≤ 1 := by nlinarith [sq_nonneg d]
  have hd1 : |d| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg D])
  have hP1 : |P| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg Q])
  have hQ1 : |Q| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg P])
  have e : cb * su ^ 3 + sb * cu ^ 3 - sb * cb = (1 - D) * (P * (2 + D) / 2 + Q * d / 2) := by
    have a1 : cb * su ^ 3 + sb * cu ^ 3 = P - su * cu * D := by
      rw [hP, hD]; linear_combination (cb * su + sb * cu) * hu
    have a2 : 2 * (su * cu) = P * D + Q * d := by
      rw [hP, hD, hQ, hd']; linear_combination (-2 * su * cu) * hb
    have a3 : 2 * (sb * cb) = P * D - Q * d := by
      rw [hP, hD, hQ, hd']; linear_combination (-2 * sb * cb) * hu
    rw [a1]; linear_combination -D / 2 * a2 - 1 / 2 * a3
  have hle : 1 - D ≤ d ^ 2 := by nlinarith
  rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - D)]
  have hb2 : |P * (2 + D) / 2 + Q * d / 2| ≤ 2 := by
    have b1 : |P * (2 + D) / 2| ≤ 3 / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 + D), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg P]
    have b2 : |Q * d / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg Q, abs_nonneg d, mul_le_mul hQ1 hd1 (abs_nonneg d) zero_le_one]
    exact (abs_add_le _ _).trans (by linarith)
  calc (1 - D) * |P * (2 + D) / 2 + Q * d / 2| ≤ d ^ 2 * 2 :=
        mul_le_mul hle hb2 (abs_nonneg _) (sq_nonneg _)
    _ = _ := by ring

/-! ## One step of the method of Bowring, on the ellipsoid of half-axis 1 -/

structure Meridian (E b w S C H : ℝ) : Prop where
  E0 : 0 ≤ E
  E1 : E ≤ 1 / 100
  b0 : 0 < b
  b2 : b ^ 2 = 1 - E
  w0 : 0 < w
  w2 : w ^ 2 = 1 - E * S ^ 2
  sc : S ^ 2 + C ^ 2 = 1
  C0 : 0 < C
  H0 : -(1 / 100) ≤ H

variable {E b w S C H : ℝ}

theorem Meridian.x3_sizes (m : Meridian E b w S C H) : 99 / 100 ≤ b ∧ b ≤ 1 ∧ 9949 / 10000 ≤ b ∧ b ≤ w ∧ w ≤ 1 := by
  obtain ⟨hE0, hE1, hb0, hb2, hw0, hw2, hsc, hC0, hH⟩ := m
  have hS : S ^ 2 ≤ 1 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, ?_⟩
  · apply le_of_sq_le_sq _ hw0.le; rw [hb2, hw2]; nlinarith
  · apply le_of_sq_le_sq _ zero_le_one; rw [hw2]; nlinarith [mul_nonneg hE0 (sq_nonneg S)]

def pp (w C H : ℝ) : ℝ := (1 / w + H) * C
def zz (b w S H : ℝ) : ℝ := (1 / w * b ^ 2 + H) * S
def nn (b w S C H : ℝ) : ℝ := √(zz b w S H ^ 2 + (pp w C H * b) ^ 2)
def cu (b w S C H : ℝ) : ℝ := pp w C H * b / nn b w S C H
def su (b w S C H : ℝ) : ℝ := zz b w S H / nn b w S C H
def xx (E b w S C H : ℝ) : ℝ := pp w C H - E * cu b w S C H ^ 3
def yy (E b w S C H : ℝ) : ℝ := zz b w S H + E / b * su b w S C H ^ 3

theorem Meridian.x3_inv_w (m : Meridian E b w S C H) : 1 ≤ 1 / w := by
  rw [le_div_iff₀ m.w0]; linarith [m.x3_sizes.2.2.2.2]

theorem Meridian.x3_norm_ge (m : Meridian E b w S C H) : 989 / 1000 * (1 + H) ≤ nn b w S C H := by
  obtain ⟨-, -, hb, hbw, hw1⟩ := m.x3_sizes
  have hi := m.x3_inv_w
  have hH := m.H0
  have hb1 := m.b2
  have hE1 := m.E1
  apply le_sqrt_of_sq_le
  have h1 : 989 / 1000 * (1 + H) ≤ 1 / w * b ^ 2 + H := by
    have : b ^ 2 ≤ 1 / w * b ^ 2 := by nlinarith [sq_nonneg b]
    nlinarith
  have h2 : 989 / 1000 * (1 + H) ≤ (1 / w + H) * b := by nlinarith
  have h0 : 0 ≤ 989 / 1000 * (1 + H) := by linarith
  have k1 := pow_le_pow_left₀ h0 h1 2
  have k2 := pow_le_pow_left₀ h0 h2 2
  have e : zz b w S H ^ 2 + (pp w C H * b) ^ 2 = (1 / w * b ^ 2 + H) ^ 2 * S ^ 2 + ((1 / w + H) * b) ^ 2 * C ^ 2 := by
    unfold zz pp; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right k1 (sq_nonneg S), mul_le_mul_of_nonneg_right k2 (sq_nonneg C), m.sc]

theorem Meridian.x3_norm_pos (m : Meridian E b w S C H) : 0 < nn b w S C H :=
  lt_of_lt_of_le (by linarith [m.H0]) m.x3_norm_ge

theorem Meridian.x3_p_pos (m : Meridian E b w S C H) : 0 < pp w C H :=
  mul_pos (by linarith [m.x3_inv_w, m.H0]) m.C0

theorem Meridian.x3_unit (m : Meridian E b w S C H) : su b w S C H ^ 2 + cu b w S C H ^ 2 = 1 := by
  have h := m.x3_norm_pos
  have h2 : nn b w S C H ^ 2 = zz b w S H ^ 2 + (pp w C H * b) ^ 2 := sq_sqrt (by positivity)
  unfold su cu
  rw [div_pow, div_pow, ← add_div, ← h2, div_self (by positivity)]

theorem Meridian.x3_off (m : Meridian E b w S C H) :
    su b w S C H * (C / w) - cu b w S C H * (b * S / w) = H * E * S * C / (w * nn b w S C H) := by
  have h := m.x3_norm_pos
  have hw := m.w0
  unfold su cu zz pp
  field_simp
  linear_combination (-H * w * S * C) * m.b2

theorem Meridian.x3_off_sq (m : Meridian E b w S C H) :
    (su b w S C H * (C / w) - cu b w S C H * (b * S / w)) ^ 2 ≤ 104 / 100 * (E * H / (1 + H)) ^ 2 * (S * C) ^ 2 := by
  obtain ⟨-, -, hb, hbw, hw1⟩ := m.x3_sizes
  have h := m.x3_norm_pos
  have hw := m.w0
  have hn := m.x3_norm_ge
  have hH : 0 < 1 + H := by linarith [m.H0]
  rw [m.x3_off]
  have k : 983 / 1000 * (1 + H) ≤ w * nn b w S C H := by nlinarith
  have k2 := pow_le_pow_left₀ (by linarith) k 2
  rw [div_pow, div_le_iff₀ (by positivity)]
  have e : (H * E * S * C) ^ 2 = (E * H / (1 + H)) ^ 2 * (S * C) ^ 2 * (1 + H) ^ 2 := by field_simp
  rw [e]
  have hq : 0 ≤ (E * H / (1 + H)) ^ 2 * (S * C) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left k2 hq, mul_nonneg hq (sq_nonneg (1 + H))]

theorem Meridian.x3_cross (m : Meridian E b w S C H) :
    yy E b w S C H * C - xx E b w S C H * S =
      E * w / b * (C / w * su b w S C H ^ 3 + b * S / w * cu b w S C H ^ 3 - b * S / w * (C / w)) := by
  have hw := m.w0
  have hb := m.b0
  have e : zz b w S H * C - pp w C H * S = -(E * S * C / w) := by
    unfold zz pp; field_simp; linear_combination (S * C) * m.b2
  have : yy E b w S C H * C - xx E b w S C H * S =
      (zz b w S H * C - pp w C H * S) + E / b * su b w S C H ^ 3 * C + E * cu b w S C H ^ 3 * S := by
    unfold yy xx; ring
  rw [this, e]
  field_simp
  ring

theorem Meridian.x3_su_sign (m : Meridian E b w S C H) : 0 ≤ su b w S C H * S := by
  have h := m.x3_norm_pos
  have hw := m.x3_inv_w
  have : 0 ≤ 1 / w * b ^ 2 + H := by nlinarith [m.b2, m.E1, m.H0, sq_nonneg b]
  have e : su b w S C H * S = (1 / w * b ^ 2 + H) / nn b w S C H * S ^ 2 := by unfold su zz; ring
  rw [e]; positivity

theorem Meridian.x3_cu_pos (m : Meridian E b w S C H) : 0 < cu b w S C H :=
  div_pos (mul_pos m.x3_p_pos m.b0) m.x3_norm_pos

/-- What is left of the point across the true vertical. -/
theorem Meridian.x3_cross_le (m : Meridian E b w S C H) :
    |yy E b w S C H * C - xx E b w S C H * S| ≤ 21 / 10 * E * (E * H / (1 + H)) ^ 2 * (S * C) ^ 2 := by
  obtain ⟨-, -, hb, hbw, hw1⟩ := m.x3_sizes
  have hw := m.w0
  have hb0 := m.b0
  have hE := m.E0
  have hc : 0 < C / w := div_pos m.C0 hw
  have one : (b * S / w) ^ 2 + (C / w) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), m.w2, mul_pow, m.b2]
    linear_combination m.sc
  have hd : 0 ≤ cu b w S C H * (C / w) + su b w S C H * (b * S / w) := by
    have e : su b w S C H * (b * S / w) = b / w * (su b w S C H * S) := by ring
    rw [e]
    have := m.x3_su_sign
    have := m.x3_cu_pos
    positivity
  have h1 := x3_b_cubic m.x3_unit one hd
  have h2 := m.x3_off_sq
  rw [m.x3_cross, abs_mul, abs_of_nonneg (by positivity)]
  have h3 : E * w / b ≤ 1007 / 1000 * E := by
    rw [div_le_iff₀ hb0]; nlinarith
  calc E * w / b * _ ≤ 1007 / 1000 * E * (2 * (104 / 100 * (E * H / (1 + H)) ^ 2 * (S * C) ^ 2)) :=
        mul_le_mul h3 (h1.trans (by linarith)) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
        have : 0 ≤ E * ((E * H / (1 + H)) ^ 2 * (S * C) ^ 2) := by positivity
        nlinarith

theorem Meridian.x3_along_ge (m : Meridian E b w S C H) :
    984 / 1000 * (1 + H) ≤ xx E b w S C H * C + yy E b w S C H * S := by
  obtain ⟨-, -, hb, hbw, hw1⟩ := m.x3_sizes
  have hw := m.w0
  have hb0 := m.b0
  have hE := m.E0
  have e : pp w C H * C + zz b w S H * S = w + H := by
    unfold pp zz
    field_simp
    linear_combination (1 + w * H) * m.sc + S ^ 2 * m.b2 - m.w2
  have e2 : xx E b w S C H * C + yy E b w S C H * S = w + H - E * (cu b w S C H ^ 3 * C) +
      E / b * su b w S C H ^ 2 * (su b w S C H * S) := by
    rw [← e]; unfold xx yy; ring
  have h1 : cu b w S C H ≤ 1 := by nlinarith [m.x3_unit, sq_nonneg (su b w S C H)]
  have h2 : C ≤ 1 := by nlinarith [m.sc, sq_nonneg S]
  have h3 : cu b w S C H ^ 3 * C ≤ 1 := by
    have a := pow_le_one₀ (n := 3) m.x3_cu_pos.le h1
    have a0 : 0 ≤ cu b w S C H ^ 3 := pow_nonneg m.x3_cu_pos.le 3
    nlinarith [m.C0]
  have h4 : 0 ≤ E / b * su b w S C H ^ 2 * (su b w S C H * S) := mul_nonneg (by positivity) m.x3_su_sign
  have h5 := mul_le_mul_of_nonneg_left h3 hE
  rw [e2]
  linarith [m.H0, m.E1]

theorem Meridian.x3_x_pos (m : Meridian E b w S C H) : 0 < xx E b w S C H := by
  obtain ⟨-, hb1, hb, hbw, hw1⟩ := m.x3_sizes
  have hp := m.x3_p_pos
  have hn := m.x3_norm_pos
  have hc := m.x3_cu_pos
  have h1 : cu b w S C H ≤ 1 := by nlinarith [m.x3_unit, sq_nonneg (su b w S C H)]
  have h2 : cu b w S C H ^ 3 ≤ cu b w S C H := by
    have := pow_le_one₀ (n := 2) hc.le h1
    nlinarith
  have h3 : cu b w S C H ≤ 2 * pp w C H := by
    unfold cu
    rw [div_le_iff₀ hn]
    have : (97 : ℝ) / 100 ≤ nn b w S C H := le_trans (by linarith [m.H0]) m.x3_norm_ge
    nlinarith
  unfold xx
  nlinarith [m.E0, m.E1, mul_le_mul_of_nonneg_left (h2.trans h3) m.E0]

/-! ## The angle and the height that follow -/

theorem Meridian.x3_angle (m : Meridian E b w S C H) (phi : ℝ) (hp : |phi| < π / 2) (hS : S = sin phi) (hC : C = cos phi) :
    |arctan (yy E b w S C H / xx E b w S C H) - phi| ≤
      35 / 10 * (E ^ 3 * H ^ 2 / (1 + H) ^ 3) * (S * C) ^ 2 := by
  have hx := m.x3_x_pos
  have hal := m.x3_along_ge
  have hcr := m.x3_cross_le
  have hH : 0 < 1 + H := by linarith [m.H0]
  have hE := m.E0
  generalize xx E b w S C H = X at *
  generalize yy E b w S C H = Y at *
  set psi := arctan (Y / X) with hpsi
  obtain ⟨R, hR⟩ : ∃ R, R = √(X ^ 2 + Y ^ 2) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  have e1 : √(1 + (Y / X) ^ 2) = R / X := by
    rw [show 1 + (Y / X) ^ 2 = (X ^ 2 + Y ^ 2) / X ^ 2 by field_simp, sqrt_div' _ (sq_nonneg _), sqrt_sq hx.le, ← hR]
  have hc : cos psi = X / R := by rw [hpsi, cos_arctan, e1]; field_simp
  have hs : sin psi = Y / R := by rw [hpsi, sin_arctan, e1]; field_simp
  have hsd : sin (psi - phi) = (Y * C - X * S) / R := by rw [sin_sub, hc, hs, hS, hC]; ring
  have hcd : cos (psi - phi) = (X * C + Y * S) / R := by rw [cos_sub, hc, hs, hS, hC]; ring
  have hDp : 0 < X * C + Y * S := lt_of_lt_of_le (by linarith) hal
  have hDR : X * C + Y * S ≤ R := by
    have := cos_le_one (psi - phi)
    rw [hcd, div_le_one hR0] at this; exact this
  have hp' := abs_lt.mp hp
  have q1 := neg_pi_div_two_lt_arctan (Y / X)
  have q2 := arctan_lt_pi_div_two (Y / X)
  rw [← hpsi] at q1 q2
  have hin : |psi - phi| ≤ π / 2 := by
    by_contra hcon
    rw [not_le] at hcon
    have hlt : |psi - phi| < π := by rw [abs_lt]; constructor <;> linarith
    have : cos (|psi - phi|) < 0 := cos_neg_of_pi_div_two_lt_of_lt hcon (by linarith [pi_pos])
    rw [cos_abs, hcd] at this
    have := div_pos hDp hR0
    linarith
  have hj : 2 / π * |psi - phi| ≤ |sin (psi - phi)| := mul_abs_le_abs_sin hin
  have hsin : |sin (psi - phi)| ≤ 21 / 10 * E * (E * H / (1 + H)) ^ 2 * (S * C) ^ 2 / (984 / 1000 * (1 + H)) := by
    rw [hsd, abs_div, abs_of_pos hR0]
    exact div_le_div₀ (by positivity) hcr (by positivity) (hal.trans hDR)
  have e3 : 21 / 10 * E * (E * H / (1 + H)) ^ 2 * (S * C) ^ 2 / (984 / 1000 * (1 + H)) =
      21 / 10 / (984 / 1000) * ((E ^ 3 * H ^ 2 / (1 + H) ^ 3) * (S * C) ^ 2) := by field_simp
  rw [e3] at hsin
  have hq : 0 ≤ (E ^ 3 * H ^ 2 / (1 + H) ^ 3) * (S * C) ^ 2 := by positivity
  have hpi := pi_lt_d2
  have hpi0 := pi_pos
  have h5 : |psi - phi| ≤ π / 2 * |sin (psi - phi)| := by
    have := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ π / 2)
    rwa [← mul_assoc, show π / 2 * (2 / π) = 1 by field_simp, one_mul] at this
  calc |psi - phi| ≤ π / 2 * (21 / 10 / (984 / 1000) * ((E ^ 3 * H ^ 2 / (1 + H) ^ 3) * (S * C) ^ 2)) :=
        h5.trans (mul_le_mul_of_nonneg_left hsin (by positivity))
    _ ≤ 35 / 10 * (E ^ 3 * H ^ 2 / (1 + H) ^ 3) * (S * C) ^ 2 := by norm_num at hpi ⊢; nlinarith

theorem x3_b_small {E H : ℝ} (h0 : 0 ≤ E) (h1 : E ≤ 1 / 100) (hH : -(1 / 100) ≤ H) :
    E ^ 3 * H ^ 2 / (1 + H) ^ 3 ≤ 1 / 100000 := by
  have hp : 0 < 1 + H := by linarith
  have a1 : H ^ 2 ≤ 103 / 100 * (1 + H) ^ 3 := by
    rcases le_total H 0 with h | h
    · have b1 : (99 / 100 : ℝ) ^ 3 ≤ (1 + H) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      norm_num at b1
      nlinarith
    · have : 0 ≤ H ^ 3 := by positivity
      nlinarith [sq_nonneg H]
  have a2 : E ^ 3 ≤ (1 / 100) ^ 3 := pow_le_pow_left₀ h0 h1 3
  rw [div_le_iff₀ (by positivity)]
  calc E ^ 3 * H ^ 2 ≤ (1 / 100) ^ 3 * (103 / 100 * (1 + H) ^ 3) := mul_le_mul a2 a1 (sq_nonneg _) (by norm_num)
    _ ≤ _ := by linarith [pow_pos hp 3]

theorem x3_b_cos {B phi psi : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1 / 100000) (hC0 : 0 < cos phi)
    (near : |psi - phi| ≤ 35 / 10 * B * (sin phi * cos phi) ^ 2) :
    99 / 100 * cos phi ≤ cos psi ∧ |cos psi - cos phi| / cos psi ≤ 354 / 100 * B := by
  have hC1 := cos_le_one phi
  have near2 : |psi - phi| ≤ 35 / 10 * B * cos phi := near.trans (by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_pow]
    have a1 : sin phi ^ 2 * cos phi ^ 2 ≤ 1 * cos phi ^ 2 :=
      mul_le_mul_of_nonneg_right (sin_sq_le_one phi) (sq_nonneg _)
    have a2 : cos phi ^ 2 ≤ cos phi := by nlinarith
    linarith)
  have dc := (abs_cos_sub_cos_le psi phi).trans near2
  have dc' := abs_le.mp dc
  have a3 : B * cos phi ≤ 1 / 100000 * cos phi := mul_le_mul_of_nonneg_right hB1 hC0.le
  have hcp : 99 / 100 * cos phi ≤ cos psi := by linarith
  refine ⟨hcp, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  have a4 := mul_le_mul_of_nonneg_left hcp hB0
  have a5 : 0 ≤ B * cos phi := by positivity
  linarith

theorem x3_b_radius {E B w w' phi psi : ℝ} (hE : 0 ≤ E) (hE1 : E ≤ 1 / 100) (hB0 : 0 ≤ B) (hw : 9949 / 10000 ≤ w)
    (hw' : 0 < w') (h1 : w ^ 2 = 1 - E * sin phi ^ 2) (h2 : w' ^ 2 = 1 - E * sin psi ^ 2)
    (near : |psi - phi| ≤ 35 / 40 * B) : |(w' - w) / (w * w')| ≤ 19 / 1000 * B := by
  have hw'1 : 9949 / 10000 ≤ w' := by
    apply le_of_sq_le_sq _ hw'.le
    rw [h2]
    have := mul_le_mul hE1 (sin_sq_le_one psi) (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 100)
    linarith
  have hww1 : 98 / 100 ≤ w * w' := by
    have := mul_le_mul hw hw'1 (by norm_num) (by linarith)
    linarith
  have a1 : |sin phi ^ 2 - sin psi ^ 2| ≤ 2 * |psi - phi| := by
    rw [show sin phi ^ 2 - sin psi ^ 2 = (sin psi + sin phi) * -(sin psi - sin phi) by ring, abs_mul, abs_neg]
    refine mul_le_mul ?_ (abs_sin_sub_sin_le psi phi) (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith [abs_sin_le_one psi, abs_sin_le_one phi])
  have a2 : w' - w = E * (sin phi ^ 2 - sin psi ^ 2) / (w' + w) := by
    rw [eq_div_iff (by linarith)]; linear_combination h2 - h1
  have a3 : |w' - w| ≤ 176 / 10000 * B / (198 / 100) := by
    rw [a2, abs_div, abs_mul, abs_of_nonneg hE, abs_of_pos (by linarith : 0 < w' + w)]
    refine div_le_div₀ (by positivity) ?_ (by norm_num) (by linarith)
    have : E * |sin phi ^ 2 - sin psi ^ 2| ≤ 1 / 100 * (2 * (35 / 40 * B)) :=
      mul_le_mul hE1 (by linarith) (abs_nonneg _) (by norm_num)
    linarith
  rw [abs_div, abs_of_pos (by linarith : 0 < w * w'), div_le_iff₀ (by linarith)]
  have a4 := mul_le_mul_of_nonneg_left hww1 hB0
  linarith

theorem Meridian.x3_height (m : Meridian E b w S C H) (phi psi w' : ℝ) (hS : S = sin phi) (hC : C = cos phi)
    (hw' : 0 < w') (hw2 : w' ^ 2 = 1 - E * sin psi ^ 2)
    (near : |psi - phi| ≤ 35 / 10 * (E ^ 3 * H ^ 2 / (1 + H) ^ 3) * (S * C) ^ 2) :
    99 / 100 * C ≤ cos psi ∧
      |(pp w C H / cos psi - 1 / w') - H| ≤ 4 * (E ^ 3 * H ^ 2 / (1 + H) ^ 2) := by
  obtain ⟨-, -, hb, hbw, hw1⟩ := m.x3_sizes
  have hH : 0 < 1 + H := by linarith [m.H0]
  have hE := m.E0
  have hC0 := m.C0
  have hw := m.w0
  have hB1 := x3_b_small hE m.E1 m.H0
  have hB0 : 0 ≤ E ^ 3 * H ^ 2 / (1 + H) ^ 3 := by positivity
  have hBH : E ^ 3 * H ^ 2 / (1 + H) ^ 2 = E ^ 3 * H ^ 2 / (1 + H) ^ 3 * (1 + H) := by field_simp
  rw [hBH]
  generalize E ^ 3 * H ^ 2 / (1 + H) ^ 3 = B at *
  subst hS hC
  obtain ⟨c1, c2⟩ := x3_b_cos hB0 hB1 hC0 near
  have near3 : |psi - phi| ≤ 35 / 40 * B := near.trans (by
    have : (sin phi * cos phi) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (sin phi ^ 2 - cos phi ^ 2), m.sc]
    have := mul_le_mul_of_nonneg_left this hB0
    linarith)
  have c3 := x3_b_radius hE m.E1 hB0 (hb.trans hbw) hw' m.w2 hw2 near3
  have hcp0 : 0 < cos psi := by linarith
  refine ⟨c1, ?_⟩
  have split : (pp w (cos phi) H / cos psi - 1 / w') - H =
      (1 / w + H) * ((cos phi - cos psi) / cos psi) + (w' - w) / (w * w') := by
    unfold pp; field_simp; ring
  have hinv : 1 / w ≤ 10052 / 10000 := by rw [div_le_iff₀ hw]; linarith
  have p1 : |(1 / w + H) * ((cos phi - cos psi) / cos psi)| ≤ 1006 / 1000 * (1 + H) * (354 / 100 * B) := by
    rw [abs_mul, abs_of_nonneg (by linarith [m.x3_inv_w] : 0 ≤ 1 / w + H), abs_div, abs_of_pos hcp0, abs_sub_comm]
    exact mul_le_mul (by linarith [m.H0]) c2 (by positivity) (by positivity)
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add p1 c3).trans ?_)
  have a1 : 99 / 100 * B ≤ B * (1 + H) := by
    have := mul_le_mul_of_nonneg_left (by linarith [m.H0] : 99 / 100 ≤ 1 + H) hB0
    linarith
  have a2 : 0 ≤ B * (1 + H) := by positivity
  linarith

/-! ## The function of the crate -/

theorem x3_b_forward (e : Gen.ellipsoid.Ellipsoid ℝ) (lam phi h : ℝ) :
    let n := e.a / √(1 - e.es * sin phi ^ 2)
    Gen.engine.geodetic_to_cartesian e lam phi h =
      ((n + h) * cos phi * cos lam, (n + h) * cos phi * sin lam, (n * (1 - e.es) + h) * sin phi) := by
  simp only [Gen.engine.geodetic_to_cartesian, Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.a']
  num_goal
  split_ifs with h0
  · simp [h0]
  · rw [show e.es * sin phi * sin phi = e.es * sin phi ^ 2 by ring]

theorem x3_b_code (e : Gen.ellipsoid.Ellipsoid ℝ) (x y z P Z b lam X Y N : ℝ) (hP : 0 < P) (hb : 1 - e.f = b)
    (k1 : x * e.ra = P * cos lam) (k2 : y * e.ra = P * sin lam) (k3 : z * e.ra = Z)
    (hN : N = √(Z ^ 2 + (P * b) ^ 2)) (hN0 : 0 < N) (hX : X = P - e.es * (P * b / N) ^ 3)
    (hY : Y = Z + e.es / (1 - e.es) * b * (Z / N) ^ 3) (hX0 : 0 < X) :
    let q := Gen.engine.cartesian_to_geodetic e x y z
    q.2.1 = arctan (Y / X) ∧ (1.0e-6 ≤ cos (arctan (Y / X)) →
      q.2.2 = e.a * (P / cos (arctan (Y / X)) - 1 / √(1 - e.es * sin (arctan (Y / X)) ^ 2))) := by
  obtain ⟨R, hR⟩ : ∃ R, R = √(Y * Y + X * X) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; exact sqrt_pos.mpr (by nlinarith [mul_pos hX0 hX0, mul_self_nonneg Y])
  have er : √(1 + (Y / X) ^ 2) = R / X := by
    rw [show 1 + (Y / X) ^ 2 = (Y * Y + X * X) / X ^ 2 by field_simp; ring, sqrt_div' _ (sq_nonneg _),
      sqrt_sq hX0.le, ← hR]
  have cpsi : X * (1 / R) = cos (arctan (Y / X)) := by rw [cos_arctan, er]; field_simp
  have spsi : Y * (1 / R) = sin (arctan (Y / X)) := by rw [sin_arctan, er]; field_simp
  have hroot : √(P * cos lam * (P * cos lam) + P * sin lam * (P * sin lam)) = P := by
    rw [show P * cos lam * (P * cos lam) + P * sin lam * (P * sin lam) = P ^ 2 by
      linear_combination P ^ 2 * sin_sq_add_cos_sq lam, sqrt_sq hP.le]
  have hnn : √(Z * Z + P * b * (P * b)) = N := by rw [hN]; congr 1; ring
  have hyy : Z + e.es / (1 - e.es) * b * (Z * (1 / N)) * (Z * (1 / N)) * (Z * (1 / N)) = Y := by rw [hY]; ring
  have hxx : P - e.es * (P * b * (1 / N)) * (P * b * (1 / N)) * (P * b * (1 / N)) = X := by rw [hX]; ring
  clear hN hX hY er
  intro q
  simp only [q, Gen.engine.cartesian_to_geodetic, Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.a',
    Gen.ellipsoid.Ellipsoid.ra', Gen.ellipsoid.Ellipsoid.flattening, Gen.ellipsoid.Ellipsoid.e2s]
  num_goal
  rw [k1, k2, k3, hroot, hb, hnn]
  simp only [hN0.ne', not_false_eq_true, ite_true, hyy, hxx, ite_eq_right (not_le.mpr hX0), ← hR, hR0.ne', cpsi, spsi]
  refine ⟨trivial, fun hc6 => ?_⟩
  rw [ite_eq_right (not_lt.mpr hc6)]
  generalize sin (arctan (Y / X)) = t
  have hn0 : (if e.es = 0 then e.a else e.a / √(1 - e.es * t * t)) = e.a / √(1 - e.es * t ^ 2) := by
    split_ifs with h0
    · simp [h0]
    · rw [show e.es * t * t = e.es * t ^ 2 by ring]
  rw [hn0]; ring

/-- `cart`, there and back at any height above `-a / 100` (64 km under the Earth), satellites included, on an ellipsoid
with `es ≤ 1/100` (the Earth has `0.0067`): the longitude is exact, the latitude is wrong by at most
`es³ h² a / (a + h)³` radian, and farther than `2e-6` radian from the poles the height by at most `4 es³ h² a / (a + h)²`.
Up to 10 km on the Earth this is under `1e-12` radian and `1e-4` metre. -/
theorem x3_cart_any_height (e : Gen.ellipsoid.Ellipsoid ℝ) (hs : Earthlike e) (lam phi h : ℝ) (h1 : -π < lam)
    (h2 : lam ≤ π) (hp : |phi| < π / 2) (hh : -(e.a / 100) ≤ h) :
    let p := Gen.engine.geodetic_to_cartesian e lam phi h
    let q := Gen.engine.cartesian_to_geodetic e p.1 p.2.1 p.2.2
    q.1 = lam ∧ |q.2.1 - phi| ≤ e.es ^ 3 * h ^ 2 * e.a / (e.a + h) ^ 3 ∧
      (2.0e-6 ≤ cos phi → |q.2.2 - h| ≤ 4 * e.es ^ 3 * h ^ 2 * e.a / (e.a + h) ^ 2) := by
  intro p q
  obtain ⟨ha, hE0, hE1, hf, hra⟩ := hs
  have hc := cos_pos' hp
  have hsc := sin_sq_add_cos_sq phi
  have hwpos : 0 < 1 - e.es * sin phi ^ 2 := by nlinarith [sin_sq_le_one phi, sq_nonneg (sin phi)]
  obtain ⟨w, hw⟩ : ∃ w, w = √(1 - e.es * sin phi ^ 2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = √(1 - e.es) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; exact sqrt_pos.mpr (by linarith)
  have hb2 : b ^ 2 = 1 - e.es := by rw [hb]; exact sq_sqrt (by linarith)
  have m : Meridian e.es b w (sin phi) (cos phi) (h / e.a) :=
    ⟨hE0, hE1, hb0, hb2, by rw [hw]; exact sqrt_pos.mpr hwpos, by rw [hw]; exact sq_sqrt hwpos.le, hsc, hc, by
      rw [le_div_iff₀ ha]; linarith⟩
  have hpp := m.x3_p_pos
  have hbf : 1 - e.f = b := by rw [hf, hb]; ring
  have hq : p = _ := x3_b_forward e lam phi h
  rw [← hw] at hq
  have k1 : p.1 * (1 / e.a) = pp w (cos phi) (h / e.a) * cos lam := by
    rw [hq]; unfold pp; field_simp
  have k2 : p.2.1 * (1 / e.a) = pp w (cos phi) (h / e.a) * sin lam := by
    rw [hq]; unfold pp; field_simp
  have k3 : p.2.2 * (1 / e.a) = zz b w (sin phi) (h / e.a) := by
    rw [hq]; unfold zz; rw [hb2]; field_simp
  have hx := m.x3_x_pos
  have hn := m.x3_norm_pos
  have code := x3_b_code e p.1 p.2.1 p.2.2 _ _ b lam (xx e.es b w (sin phi) (cos phi) (h / e.a))
    (yy e.es b w (sin phi) (cos phi) (h / e.a)) (nn b w (sin phi) (cos phi) (h / e.a)) hpp hbf (hra ▸ k1) (hra ▸ k2)
    (hra ▸ k3) rfl hn rfl (by unfold yy su; rw [← hb2]; field_simp) hx
  have ang := m.x3_angle phi hp rfl rfl
  set psi := arctan (yy e.es b w (sin phi) (cos phi) (h / e.a) / xx e.es b w (sin phi) (cos phi) (h / e.a)) with hpsi
  have hq2 : q.1 = Complex.arg ⟨p.1 * e.ra, p.2.1 * e.ra⟩ := rfl
  have hall : q.2.1 = psi ∧ (1.0e-6 ≤ cos psi → q.2.2 = e.a * (pp w (cos phi) (h / e.a) / cos psi -
      1 / √(1 - e.es * sin psi ^ 2))) := code
  have hah : 0 < e.a + h := by linarith
  have hscale : e.es ^ 3 * (h / e.a) ^ 2 / (1 + h / e.a) ^ 3 = e.es ^ 3 * h ^ 2 * e.a / (e.a + h) ^ 3 := by
    rw [show 1 + h / e.a = (e.a + h) / e.a by field_simp]; field_simp
  have hB0 : 0 ≤ e.es ^ 3 * (h / e.a) ^ 2 / (1 + h / e.a) ^ 3 := by rw [hscale]; positivity
  refine ⟨?_, ?_, fun hc6 => ?_⟩
  · rw [hq2, hra, k1, k2]
    exact arg_of hpp rfl rfl h1 h2
  · rw [hall.1, ← hscale]
    refine ang.trans ?_
    have : (sin phi * cos phi) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (sin phi ^ 2 - cos phi ^ 2), hsc]
    have := mul_le_mul_of_nonneg_left this hB0
    linarith
  · have hw2pos : 0 < 1 - e.es * sin psi ^ 2 := by nlinarith [sin_sq_le_one psi, sq_nonneg (sin psi)]
    obtain ⟨c1, c2⟩ := m.x3_height phi psi √(1 - e.es * sin psi ^ 2) rfl rfl (sqrt_pos.mpr hw2pos) (sq_sqrt hw2pos.le) ang
    rw [hall.2 (by norm_num at hc6 ⊢; linarith)]
    have e1 : e.a * (pp w (cos phi) (h / e.a) / cos psi - 1 / √(1 - e.es * sin psi ^ 2)) - h =
        e.a * (pp w (cos phi) (h / e.a) / cos psi - 1 / √(1 - e.es * sin psi ^ 2) - h / e.a) := by field_simp
    rw [e1, abs_mul, abs_of_pos ha]
    refine (mul_le_mul_of_nonneg_left c2 ha.le).trans (le_of_eq ?_)
    rw [show 1 + h / e.a = (e.a + h) / e.a by field_simp]; field_simp

end

end ProjModel.X3Bowring

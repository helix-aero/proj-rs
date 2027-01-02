import ProjProofs.Core.Projmath
import ProjProofs.LemmasA
import ProjModel.Gen.projections.krovak.s01

/-! # `krovak`: the oblique conformal conic projection of Czechoslovakia -/

namespace ProjModel.Gen.projections.krovak

open Real LemmasB

/-- What `build` stores that the round trip needs. -/
structure Krovak.Built (o : Krovak ℝ) : Prop where
  alpha : 0 < o.alpha
  k : 0 < o.k
  k_pow : o.k_pow = o.k ^ (-1 / o.alpha)
  inv_alpha : o.inv_alpha = 1 / o.alpha
  n : 0 < o.n
  sin_s0 : o.sin_s0 = o.n
  inv_n : o.inv_n = 1 / o.n
  rho0 : 0 < o.rho0
  tan_s0 : 0 < o.tan_s0
  rho_num : o.rho_num = o.rho0 * o.tan_s0 ^ o.n
  ad : o.sin_ad ^ 2 + o.cos_ad ^ 2 = 1
  e0 : 0 ≤ o.e
  e1 : o.e < 1
  n1 : o.n ≤ 1
  modified : o.modified = false

/-- The tangent of half the conformal colatitude the forward goes through. -/
noncomputable def chi (e phi : ℝ) : ℝ :=
  tan (phi / 2 + π / 4) * ((1 - e * sin phi) / (1 + e * sin phi)) ^ (e / 2)

theorem tan_half {t : ℝ} (h : |t| < π / 2) : 0 < tan (t / 2 + π / 4) ∧ 2 * arctan (tan (t / 2 + π / 4)) - π / 2 = t := by
  have := abs_lt.mp h
  refine ⟨tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith), ?_⟩
  rw [arctan_tan (by linarith) (by linarith)]
  ring

/-- An angle from its sine `t` and the sign of its cosine: with `c` the cosine times `r > 0`, both come back. -/
theorem side_spec {t c r : ℝ} (hr : 0 < r) (h : (r * t) ^ 2 + c ^ 2 = r ^ 2) :
    r * cos (asin_side t c) = c ∧ sin (asin_side t c) = t ∧ -π < asin_side t c ∧ asin_side t c ≤ π := by
  have ht : |t| ≤ 1 := by
    have : (r * t) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg c]
    have := abs_le_of_sq_le_sq this hr.le
    rw [abs_mul, abs_of_pos hr] at this
    exact le_of_mul_le_mul_left (by linarith) hr
  have ht' := abs_le.mp ht
  have hp := pi_pos
  have a1 := neg_pi_div_two_le_arcsin t
  have a2 := arcsin_le_pi_div_two t
  have s := sin_arcsin ht'.1 ht'.2
  have hc : r * cos (arcsin t) = |c| := by
    have h0 : 0 ≤ cos (arcsin t) := cos_arcsin_nonneg t
    rw [← abs_of_nonneg (mul_nonneg hr.le h0)]
    refine (sq_eq_sq_iff_abs_eq_abs _ _).mp ?_
    have := sin_sq_add_cos_sq (arcsin t)
    rw [s] at this
    linear_combination r ^ 2 * this - h
  have e : (asin_side t c : ℝ) = if c < 0 then (if arcsin t < 0 then -π else π) - arcsin t else arcsin t := by
    unfold asin_side
    have : (Rs.clampF t (-1.0 : ℝ) (1.0 : ℝ)) = t := by
      have := ProjModel.LotA.clampF_eq ht
      norm_num at this ⊢; exact this
    simp only [this]
    num_goal
    split_ifs <;> simp_all [abs_of_pos hp]
  rw [e]
  by_cases h0 : c < 0
  · rw [ite_eq_left h0]
    rw [abs_of_neg h0] at hc
    by_cases hn : arcsin t < 0
    · rw [ite_eq_left hn]
      refine ⟨?_, ?_, by linarith, by linarith⟩
      · rw [show -π - arcsin t = -(arcsin t + π) by ring, cos_neg, cos_add_pi]; linarith
      · rw [show -π - arcsin t = -(arcsin t + π) by ring, sin_neg, sin_add_pi, neg_neg, s]
    · rw [ite_eq_right hn]
      refine ⟨by rw [cos_pi_sub]; linarith, by rw [sin_pi_sub, s], by linarith, by linarith⟩
  · rw [ite_eq_right h0, hc, abs_of_nonneg (not_lt.mp h0)]
    exact ⟨rfl, s, by linarith, by linarith⟩

/-- An angle of `(-π, π]` is known by its sine and its cosine. -/
theorem angle_unique {a b : ℝ} (a1 : -π < a) (a2 : a ≤ π) (b1 : -π < b) (b2 : b ≤ π) (hs : sin a = sin b)
    (hc : cos a = cos b) : a = b := by
  rw [← arg_of (r := 1) one_pos (one_mul _).symm (one_mul _).symm a1 a2, hs, hc]
  exact arg_of one_pos (one_mul _).symm (one_mul _).symm b1 b2

/-- `asin_side` gives back the angle `θ` whose sine it reads, `c` being a positive multiple of its cosine. -/
theorem side_back {θ c r : ℝ} (hr : 0 < r) (h1 : -π < θ) (h2 : θ ≤ π) (hc : c = r * cos θ) :
    asin_side (sin θ) c = θ := by
  obtain ⟨a, b, l, u⟩ := side_spec (t := sin θ) (c := c) hr (by rw [hc]; linear_combination r ^ 2 * sin_sq_add_cos_sq θ)
  exact angle_unique l u h1 h2 b (mul_left_cancel₀ hr.ne' (a.trans hc))

set_option maxHeartbeats 1600000 in
/-- Without the correction of `mod_krovak`, wherever the forward does not stop on the pole of the cone or its antipode: the
longitude comes back exactly, and the latitude is the inverse series of the exact conformal latitude. PROJ 9.9.1 takes the
angles from their sines alone, and comes back only in the half of the sphere around the pole of the cone. -/
theorem Krovak.round_trip (self : Krovak ℝ) (hb : self.Built) (lam phi x y : ℝ)
    (hp : |phi| < π / 2) (hv : |lam * self.alpha| < π) (u s : ℝ)
    (hu : u = 2 * (arctan (self.k * tan (phi / 2 + π / 4) ^ self.alpha /
      ((1 + self.e * sin phi) / (1 - self.e * sin phi)) ^ (self.alpha * self.e / 2)) - π / 4))
    (hs : s = arcsin (self.cos_ad * sin u + self.sin_ad * cos u * cos (-lam * self.alpha)))
    (off : ¬ cos s < 1.0e-12)
    (ok : Krovak.forward self lam phi = .ok (x, y)) :
    Krovak.inverse self x y =
      .ok (lam, Gen.projmath.auxlat_convert (2 * arctan (chi self.e phi) - π / 2) self.cgb) := by
  obtain ⟨hal, hk, hkp, hia, hn, hsn, hin, hr0, ht0, hrn, had, he0, he1, hn1, hmo⟩ := hb
  obtain ⟨tp, -⟩ := tan_half hp
  have hes := abs_lt.mp (Gen.projmath.e_sin_lt he0 he1 phi)
  have hq : 0 < (1 + self.e * sin phi) / (1 - self.e * sin phi) := div_pos (by linarith) (by linarith)
  set g := ((1 + self.e * sin phi) / (1 - self.e * sin phi)) ^ (self.alpha * self.e / 2) with hg
  have hgp : 0 < g := by rw [hg]; positivity
  set W := self.k * tan (phi / 2 + π / 4) ^ self.alpha / g with hW
  have hWp : 0 < W := by rw [hW]; positivity
  have hup : |u| < π / 2 := by
    have a := arctan_pos.mpr hWp
    have b := arctan_lt_pi_div_two W
    rw [hu, abs_lt]; constructor <;> linarith
  have hcu := cos_pos' hup
  have htu : tan (u / 2 + π / 4) = W := by
    rw [hu, show 2 * (arctan W - π / 4) / 2 + π / 4 = arctan W by ring, tan_arctan]
  set v := -lam * self.alpha with hvd
  have hv' : |v| < π := by rw [hvd, neg_mul, abs_neg]; exact hv
  have hcs : 0 < cos s := by
    have : (0 : ℝ) < 1.0e-12 := by norm_num
    linarith [not_lt.mp off]
  have hsum : (self.cos_ad * sin u + self.sin_ad * cos u * cos v) ^ 2 + (cos u * sin v) ^ 2 +
      (self.cos_ad * cos u * cos v - self.sin_ad * sin u) ^ 2 = 1 := by
    linear_combination (sin u ^ 2 + cos u ^ 2 * cos v ^ 2) * had + cos u ^ 2 * sin_sq_add_cos_sq v +
      sin_sq_add_cos_sq u
  have hsins : sin s = self.cos_ad * sin u + self.sin_ad * cos u * cos v := by
    have h1 := abs_le.mp (abs_le_of_sq_le_sq (a := self.cos_ad * sin u + self.sin_ad * cos u * cos v) (b := 1)
      (by linarith [sq_nonneg (cos u * sin v), sq_nonneg (self.cos_ad * cos u * cos v - self.sin_ad * sin u)])
      zero_le_one)
    rw [hs, sin_arcsin h1.1 h1.2]
  have hsp : |s| < π / 2 := by
    have a : s ≤ π / 2 := hs ▸ arcsin_le_pi_div_two _
    have b : -(π / 2) ≤ s := hs ▸ neg_pi_div_two_le_arcsin _
    rw [abs_lt]
    constructor
    · refine lt_of_le_of_ne b (fun h => ?_)
      rw [← h, cos_neg, cos_pi_div_two] at hcs; exact lt_irrefl _ hcs
    · refine lt_of_le_of_ne a (fun h => ?_)
      rw [h, cos_pi_div_two] at hcs; exact lt_irrefl _ hcs
  set d := asin_side (cos u * sin v / cos s) (self.cos_ad * cos u * cos v - self.sin_ad * sin u) with hd
  have hcs2 : cos s ^ 2 = (cos u * sin v) ^ 2 + (self.cos_ad * cos u * cos v - self.sin_ad * sin u) ^ 2 := by
    have := sin_sq_add_cos_sq s
    rw [hsins] at this
    linarith
  obtain ⟨hrot, hsd', hd1⟩ := side_spec (t := cos u * sin v / cos s)
    (c := self.cos_ad * cos u * cos v - self.sin_ad * sin u) hcs (by rw [mul_div_cancel₀ _ hcs.ne', ← hcs2])
  rw [← hd] at hrot hsd' hd1
  have hsd : cos s * sin d = cos u * sin v := by rw [hsd']; field_simp
  obtain ⟨ts, hs2⟩ := tan_half hsp
  set ρ := self.rho_num / tan (s / 2 + π / 4) ^ self.n with hρ
  have hρp : 0 < ρ := by rw [hρ, hrn]; positivity
  have hxy : (if self.easting_northing = true then (-x - 2 * self.x0 / BESSEL_A, -y - 2 * self.y0 / BESSEL_A) else (x, y)) =
      (ρ * sin (self.n * d), ρ * cos (self.n * d)) := by
    unfold Krovak.forward at ok
    simp only [hmo] at ok
    num_at ok
    rw [← hg, ← hW, ← hu, ← hvd, ← hs, ite_eq_right off, ← hd, ← hρ] at ok
    by_cases hen : self.easting_northing = true
    · simp only [hen, ite_true, Except.ok.injEq, Prod.mk.injEq, mul_one] at ok ⊢
      constructor
      · rw [← ok.1]; ring
      · rw [← ok.2]; ring
    · simp only [hen, ite_false, Bool.false_eq_true, Except.ok.injEq, Prod.mk.injEq, mul_one] at ok ⊢
      exact ⟨ok.1.symm, ok.2.symm⟩
  have hnd : -π < self.n * d ∧ self.n * d ≤ π := by constructor <;> nlinarith [hd1.1, hd1.2]
  have harg : Complex.arg ⟨ρ * cos (self.n * d), ρ * sin (self.n * d)⟩ = self.n * d := arg_of hρp rfl rfl hnd.1 hnd.2
  have hrh : √((ρ * cos (self.n * d)) ^ 2 + (ρ * sin (self.n * d)) ^ 2) = ρ := by
    rw [add_comm]; exact sqrt_polar hρp.le _
  have hroot : (self.rho0 / ρ) ^ (1 / self.n) * self.tan_s0 = tan (s / 2 + π / 4) := by
    have : self.rho0 / ρ = (tan (s / 2 + π / 4) / self.tan_s0) ^ self.n := by
      rw [hρ, hrn, div_rpow ts.le ht0.le]; field_simp
    rw [this, ← rpow_mul (by positivity), mul_one_div_cancel hn.ne', rpow_one]; field_simp
  have hs3 : 2 * (arctan (tan (s / 2 + π / 4)) - π / 4) = s := by linarith
  have hu3 : arcsin (self.cos_ad * sin s - self.sin_ad * cos s * cos d) = u := by
    have : self.cos_ad * sin s - self.sin_ad * cos s * cos d = sin u := by
      rw [mul_assoc, hrot, hsins]; linear_combination sin u * had
    rw [this, arcsin_sin' hup.le]
  have hv3 : asin_side (cos s * sin d / cos u) (self.cos_ad * cos s * cos d + self.sin_ad * sin s) = v := by
    rw [hsd, mul_div_cancel_left₀ _ hcu.ne']
    refine side_back hcu (abs_lt.mp hv').1 (abs_lt.mp hv').2.le ?_
    rw [mul_assoc, hrot, hsins]; linear_combination cos u * cos v * had
  have hchi : self.k_pow * W ^ (1 / self.alpha) = chi self.e phi := by
    have e1 : g ^ (1 / self.alpha) = ((1 + self.e * sin phi) / (1 - self.e * sin phi)) ^ (self.e / 2) := by
      rw [hg, ← rpow_mul hq.le]; congr 1; field_simp
    have e2 : ((1 - self.e * sin phi) / (1 + self.e * sin phi)) ^ (self.e / 2) = (g ^ (1 / self.alpha))⁻¹ := by
      rw [e1, ← inv_div, inv_rpow hq.le]
    unfold chi
    rw [e2, hkp, hW, div_rpow (by positivity) hgp.le, mul_rpow hk.le (by positivity), ← rpow_mul tp.le,
      mul_one_div_cancel hal.ne', rpow_one, neg_div, rpow_neg hk.le]
    have : self.k ^ (1 / self.alpha) ≠ 0 := by positivity
    have : g ^ (1 / self.alpha) ≠ 0 := by positivity
    field_simp
  unfold Krovak.inverse
  simp only [hmo]
  num_goal
  by_cases hen : self.easting_northing = true
  · simp only [hen, ite_true, Prod.mk.injEq] at hxy
    simp only [hen, ite_true, hxy.1, hxy.2, hrh, harg, hsn, mul_div_cancel_left₀ _ hn.ne', ite_eq_right hρp.ne', hin,
      hroot, hs3, hu3, hv3, htu, hia, hchi]
    rw [hvd]; congr 2; field_simp
  · simp only [hen, ite_false, Bool.false_eq_true, Prod.mk.injEq] at hxy
    simp only [hen, ite_false, Bool.false_eq_true, hxy.1, hxy.2, hrh, harg, hsn, mul_div_cancel_left₀ _ hn.ne',
      ite_eq_right hρp.ne', hin, hroot, hs3, hu3, hv3, htu, hia, hchi]
    rw [hvd]; congr 2; field_simp

end ProjModel.Gen.projections.krovak

import ProjProofs.LemmasC
import ProjProofs.Core.Frame

/-! # `cart`: geodetic to geocentric and back, `engine.rs` -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.engine

open LotC ellipsoid

/-- What the constructors of `Ellipsoid` build. -/
structure Sane (e : Ellipsoid ℝ) : Prop where
  a : 0 < e.a
  es0 : 0 ≤ e.es
  es1 : e.es < 1
  f : e.f = 1 - √(1 - e.es)
  ra : e.ra = 1 / e.a

theorem try_from_a_es_sane (a es : ℝ) (e : Ellipsoid ℝ) (h : Ellipsoid.try_from_a_es a es = .ok e) :
    Sane e ∧ e.a = a ∧ e.es = es := by
  unfold Ellipsoid.try_from_a_es at h
  simp only [num_isFinite, not_true, or_self, if_false, num_le, zero_lit, one_lit, num_eq, num_sqrt, num_sub, num_div, num_lt,
    except_throw, except_pure] at h
  by_cases h1 : a ≤ 0
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : (decide (0 ≤ es) && decide (es < 1)) = true
  swap
  · rw [if_pos h2] at h; cases h
  rw [if_neg (not_not.mpr h2)] at h
  by_cases h3 : es = 0
  · cases h
    simp at h2
    refine ⟨⟨not_le.mp h1, h2.1, h2.2, ?_, rfl⟩, rfl, rfl⟩
    simp [h3]
  · cases h
    simp at h2
    exact ⟨⟨not_le.mp h1, h2.1, h2.2, if_neg h3, rfl⟩, rfl, rfl⟩

theorem try_new_sane (a inv_f : ℝ) (e : Ellipsoid ℝ) (h : Ellipsoid.try_new a inv_f = .ok e) : Sane e := by
  unfold Ellipsoid.try_new at h
  simp only [num_isFinite, not_true, or_self, if_false, num_le, zero_lit, one_lit, num_sqrt, num_sub, num_mul, num_div,
    except_throw, except_pure] at h
  by_cases h1 : a ≤ 0
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : inv_f ≤ 1
  · rw [if_pos h2] at h; cases h
  · rw [if_neg h2] at h
    cases h
    push Not at h1 h2
    have h3 : 0 < 1 / inv_f := by positivity
    have h4 : 1 / inv_f < 1 := by rw [div_lt_one (by linarith)]; exact h2
    refine ⟨h1, ?_, ?_, ?_, rfl⟩
    · simp only; rw [show (2.0 : ℝ) = 2 by norm_num]; nlinarith
    · simp only; rw [show (2.0 : ℝ) = 2 by norm_num]; nlinarith
    · simp only
      rw [show 1 - 1 / inv_f * ((2.0 : ℝ) - 1 / inv_f) = (1 - 1 / inv_f) ^ 2 by norm_num; ring, Real.sqrt_sq (by linarith)]
      ring

/-- The point of the ellipsoid of latitude `phi`, at height `h`: the closed form of the code. -/
theorem geodetic_to_cartesian_eq (e : Ellipsoid ℝ) (lam phi h : ℝ) :
    let n := e.a / √(1 - e.es * Real.sin phi ^ 2)
    geodetic_to_cartesian e lam phi h =
      ((n + h) * Real.cos phi * Real.cos lam, (n + h) * Real.cos phi * Real.sin lam, (n * (1 - e.es) + h) * Real.sin phi) := by
  simp only [geodetic_to_cartesian, Ellipsoid.es', Ellipsoid.a', num_eq, num_sin, num_cos, num_sqrt, num_mul, num_sub, num_add, num_div,
    zero_lit, one_lit]
  split_ifs with h0
  · simp [h0]
  · rw [show e.es * Real.sin phi * Real.sin phi = e.es * Real.sin phi ^ 2 by ring]

/-- The point is on the ellipsoid when the height is zero. -/
theorem on_ellipsoid (e : Ellipsoid ℝ) (hs : Sane e) (lam phi : ℝ) :
    let p := geodetic_to_cartesian e lam phi 0
    (p.1 ^ 2 + p.2.1 ^ 2) / e.a ^ 2 + p.2.2 ^ 2 / (e.a ^ 2 * (1 - e.es)) = 1 := by
  intro p
  have hp : p = _ := geodetic_to_cartesian_eq e lam phi 0
  rw [hp]
  have s2 := Real.sin_sq_add_cos_sq phi
  have l2 := Real.sin_sq_add_cos_sq lam
  have hw : 0 < 1 - e.es * Real.sin phi ^ 2 := by
    have := hs.es0; have := hs.es1; nlinarith [Real.sin_sq_le_one phi, sq_nonneg (Real.sin phi)]
  have ha := hs.a
  have hb : 0 < 1 - e.es := by linarith [hs.es1]
  simp only [add_zero]
  obtain ⟨w, hwdef⟩ : ∃ w, w = √(1 - e.es * Real.sin phi ^ 2) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hwdef]; exact Real.sqrt_pos.mpr hw
  have hw2 : w ^ 2 = 1 - e.es * Real.sin phi ^ 2 := by rw [hwdef]; exact Real.sq_sqrt hw.le
  rw [← hwdef]
  field_simp
  rw [hw2]
  linear_combination Real.cos phi ^ 2 * l2 + s2

theorem arg_of (r lam : ℝ) (hr : 0 < r) (h : lam ∈ Set.Ioc (-Real.pi) Real.pi) : Complex.arg ⟨r * Real.cos lam, r * Real.sin lam⟩ = lam := by
  have : (⟨r * Real.cos lam, r * Real.sin lam⟩ : ℂ) = r * (Complex.cos lam + Complex.sin lam * Complex.I) := by
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  rw [this, Complex.arg_mul_cos_add_sin_mul_I hr h]

/-- The longitude is found back at every height, wherever the point is not on the axis. -/
theorem cart_longitude (e : Ellipsoid ℝ) (hs : Sane e) (lam phi h : ℝ) (hl : lam ∈ Set.Ioc (-Real.pi) Real.pi)
    (hp : |phi| < Real.pi / 2) (hh : 0 < e.a / √(1 - e.es * Real.sin phi ^ 2) + h) :
    let p := geodetic_to_cartesian e lam phi h
    (cartesian_to_geodetic e p.1 p.2.1 p.2.2).1 = lam := by
  intro p
  have hq : p = _ := geodetic_to_cartesian_eq e lam phi h
  have hc := Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hp).1, (abs_lt.mp hp).2⟩
  have : (cartesian_to_geodetic e p.1 p.2.1 p.2.2).1 = Complex.arg ⟨p.1 * e.ra, p.2.1 * e.ra⟩ := rfl
  rw [this, hq]
  simp only
  have hra : 0 < e.ra := by rw [hs.ra]; have := hs.a; positivity
  convert arg_of ((e.a / √(1 - e.es * Real.sin phi ^ 2) + h) * Real.cos phi * e.ra) lam (by positivity) hl using 3 <;> ring

/-- On the ellipsoid the inverse is exact, up to `cos phi = 1e-6` (0.2 second of arc from the pole): the first
step of Bowring starts from the right parametric latitude. -/
theorem cart_round_trip (e : Ellipsoid ℝ) (hs : Sane e) (lam phi : ℝ) (hl : lam ∈ Set.Ioc (-Real.pi) Real.pi)
    (hp : |phi| < Real.pi / 2) (hc6 : 1.0e-6 ≤ Real.cos phi) :
    let p := geodetic_to_cartesian e lam phi 0
    cartesian_to_geodetic e p.1 p.2.1 p.2.2 = (lam, phi, 0) := by
  intro p
  have hq : p = _ := geodetic_to_cartesian_eq e lam phi 0
  have ha := hs.a
  have h0 := hs.es0
  have h1 := hs.es1
  have hc := Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hp).1, (abs_lt.mp hp).2⟩
  have s2 := Real.sin_sq_add_cos_sq phi
  have l2 := Real.sin_sq_add_cos_sq lam
  have hw : 0 < 1 - e.es * Real.sin phi ^ 2 := by nlinarith [Real.sin_sq_le_one phi, sq_nonneg (Real.sin phi)]
  have hlam : (cartesian_to_geodetic e p.1 p.2.1 p.2.2).1 = lam :=
    cart_longitude e hs lam phi 0 hl hp (by rw [add_zero]; exact div_pos ha (Real.sqrt_pos.mpr hw))
  obtain ⟨w, hwdef⟩ : ∃ w, w = √(1 - e.es * Real.sin phi ^ 2) := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = √(1 - e.es) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hwdef]; exact Real.sqrt_pos.mpr hw
  have hb0 : 0 < b := by rw [hbdef]; exact Real.sqrt_pos.mpr (by linarith)
  have hw2 : w ^ 2 = 1 - e.es * Real.sin phi ^ 2 := by rw [hwdef]; exact Real.sq_sqrt hw.le
  have hb2 : b ^ 2 = 1 - e.es := by rw [hbdef]; exact Real.sq_sqrt (by linarith)
  have hes : e.es = 1 - b ^ 2 := by linarith
  have hf : 1 - e.f = b := by rw [hs.f, hbdef]; ring
  rw [← hwdef] at hq
  have k1 : √(p.1 * e.ra * (p.1 * e.ra) + p.2.1 * e.ra * (p.2.1 * e.ra)) = Real.cos phi / w := by
    rw [show p.1 * e.ra * (p.1 * e.ra) + p.2.1 * e.ra * (p.2.1 * e.ra) = (Real.cos phi / w) ^ 2 by
      rw [hq, hs.ra]; simp only [add_zero]; field_simp; linear_combination l2, Real.sqrt_sq (by positivity)]
  have k2 : p.2.2 * e.ra = b ^ 2 * Real.sin phi / w := by
    rw [hq, hs.ra, hb2]; simp only [add_zero]; field_simp
  have k3 : √(b ^ 2 * Real.sin phi / w * (b ^ 2 * Real.sin phi / w) + Real.cos phi / w * b * (Real.cos phi / w * b)) = b := by
    rw [show b ^ 2 * Real.sin phi / w * (b ^ 2 * Real.sin phi / w) + Real.cos phi / w * b * (Real.cos phi / w * b) = b ^ 2 by
      field_simp; rw [hw2, hes]; linear_combination s2, Real.sqrt_sq hb0.le]
  have yphi : b ^ 2 * Real.sin phi / w + e.es / (1 - e.es) * b * (b ^ 2 * Real.sin phi / w * (1 / b)) * (b ^ 2 * Real.sin phi / w * (1 / b)) *
      (b ^ 2 * Real.sin phi / w * (1 / b)) = b ^ 2 / w ^ 3 * Real.sin phi := by
    rw [← hb2]; field_simp
    rw [hw2]; ring
  have xphi : Real.cos phi / w - e.es * (Real.cos phi / w * b * (1 / b)) * (Real.cos phi / w * b * (1 / b)) * (Real.cos phi / w * b * (1 / b)) =
      b ^ 2 / w ^ 3 * Real.cos phi := by
    field_simp
    rw [hw2, hb2]; linear_combination (-e.es) * s2
  have hk : 0 < b ^ 2 / w ^ 3 := by positivity
  have k4 : √(b ^ 2 / w ^ 3 * Real.sin phi * (b ^ 2 / w ^ 3 * Real.sin phi) + b ^ 2 / w ^ 3 * Real.cos phi * (b ^ 2 / w ^ 3 * Real.cos phi)) = b ^ 2 / w ^ 3 := by
    rw [show b ^ 2 / w ^ 3 * Real.sin phi * (b ^ 2 / w ^ 3 * Real.sin phi) + b ^ 2 / w ^ 3 * Real.cos phi * (b ^ 2 / w ^ 3 * Real.cos phi) = (b ^ 2 / w ^ 3) ^ 2 by
      linear_combination (b ^ 2 / w ^ 3) ^ 2 * s2, Real.sqrt_sq hk.le]
  have hat : Real.arctan (b ^ 2 / w ^ 3 * Real.sin phi / (b ^ 2 / w ^ 3 * Real.cos phi)) = phi := by
    rw [mul_div_mul_left _ _ hk.ne', ← Real.tan_eq_sin_div_cos, Real.arctan_tan (abs_lt.mp hp).1 (abs_lt.mp hp).2]
  have c1 : b ^ 2 / w ^ 3 * Real.cos phi * (1 / (b ^ 2 / w ^ 3)) = Real.cos phi := by field_simp
  have c2 : b ^ 2 / w ^ 3 * Real.sin phi * (1 / (b ^ 2 / w ^ 3)) = Real.sin phi := by field_simp
  have n0 : (if e.es = 0 then e.a else e.a / √(1 - e.es * Real.sin phi * Real.sin phi)) = e.a / w := by
    rw [show e.es * Real.sin phi * Real.sin phi = e.es * Real.sin phi ^ 2 by ring, ← hwdef]
    split_ifs with h3
    · have : w = 1 := by rw [hwdef, h3]; simp
      rw [this, div_one]
    · rfl
  have hxpos : ¬ (b ^ 2 / w ^ 3 * Real.cos phi ≤ 0) := not_le.mpr (by positivity)
  refine Prod.ext hlam ?_
  simp only [cartesian_to_geodetic, Ellipsoid.es', Ellipsoid.a', Ellipsoid.ra', Ellipsoid.flattening, Ellipsoid.e2s, num_eq, num_sqrt,
    num_mul, num_sub, num_add, num_div, num_atan, num_atan2, num_lt, num_le, zero_lit, one_lit, k1, k2, hf, k3, hb0.ne', not_false_eq_true, if_true,
    yphi, xphi, k4, hk.ne', hxpos, if_false, c1, c2, hat, not_lt.mpr hc6, n0]
  congr 1
  field_simp
  ring

/-- At the poles latitude and height are exact at every height; the longitude is lost, and is given as zero. -/
theorem cart_pole (e : Ellipsoid ℝ) (hs : Sane e) (lam h : ℝ) (hh : 0 ≤ e.a * √(1 - e.es) + h) :
    let p := geodetic_to_cartesian e lam (Real.pi / 2) h
    cartesian_to_geodetic e p.1 p.2.1 p.2.2 = (0, Real.pi / 2, h) := by
  intro p
  have hq : p = _ := geodetic_to_cartesian_eq e lam (Real.pi / 2) h
  have ha := hs.a
  obtain ⟨b, hbdef⟩ : ∃ b, b = √(1 - e.es) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hbdef]; exact Real.sqrt_pos.mpr (by linarith [hs.es1])
  have hb2 : b ^ 2 = 1 - e.es := by rw [hbdef]; exact Real.sq_sqrt (by linarith [hs.es1])
  have hf : 1 - e.f = b := by rw [hs.f, hbdef]; ring
  have hz : p = (0, 0, e.a * b + h) := by
    rw [hq]; simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, zero_mul, one_pow, mul_one, ← hbdef, ← hb2, Real.sqrt_sq hb0.le]
    congr 2; field_simp
  rw [hz]
  rw [← hbdef] at hh
  have hes : 0 ≤ e.es := hs.es0
  have geo : √(b * b * (b * b) / (b * b)) = b := by
    rw [show b * b * (b * b) / (b * b) = b ^ 2 by field_simp, Real.sqrt_sq hb0.le]
  simp only [cartesian_to_geodetic, geocentric_radius, Ellipsoid.es', Ellipsoid.a', Ellipsoid.ra', Ellipsoid.flattening, Ellipsoid.e2s, num_eq, num_sqrt,
    num_mul, num_sub, num_add, num_div, num_atan, num_atan2, num_lt, num_le, num_ge, num_abs, zero_lit, one_lit, hf, zero_mul, add_zero, Real.sqrt_zero, fracPi2_real]
  have h6 : (0 : ℝ) < 1.0e-6 := by norm_num
  have harg : Complex.arg ⟨0, 0⟩ = 0 := by
    rw [show (⟨0, 0⟩ : ℂ) = 0 from rfl, Complex.arg_zero]
  have hx1 : 0 - e.es ≤ 0 := by linarith
  generalize √((e.a * b + h) * e.ra * ((e.a * b + h) * e.ra)) = nrm
  by_cases hn : nrm = 0 <;>
    simp only [hn, not_true, not_false_eq_true, if_false, if_true, hx1, mul_one, one_mul, mul_zero, zero_mul, zero_add, sub_zero, sub_self,
      le_refl, hh, h6, geo, abs_of_nonneg hh, harg, add_sub_cancel_left]

end ProjModel.Gen.engine

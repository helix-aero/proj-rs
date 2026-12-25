import ProjProofs.Core.ProjmathSeries
import ProjModel.Gen.tmerc.s00

/-! # `tmerc`: the transverse Mercator projection of Engsager and Poder -/

namespace ProjModel.Gen.tmerc

open Real LemmasB

/-- The spherical part of the forward: with `cn` a conformal latitude, `cn'` and `ce` the transverse coordinates, the
inverse's `atan2` calls give `lam` and `cn` back exactly. -/
theorem gauss_sphere {cn lam : ℝ} (hc : |cn| < π / 2) (h1 : -π < lam) (h2 : lam ≤ π) (cn' ce : ℝ)
    (hn : cn' = Complex.arg ⟨cos cn * cos lam, sin cn⟩)
    (he : ce = arsinh (sin lam * cos cn * (1 / √(sin cn ^ 2 + (cos cn * cos lam) ^ 2))))
    (h0 : 0 < √(sin cn ^ 2 + (cos cn * cos lam) ^ 2)) :
    Complex.arg ⟨cos cn', Real.sinh ce⟩ = lam ∧
      Complex.arg ⟨√(Real.sinh ce ^ 2 + cos cn' ^ 2), sin cn'⟩ = cn := by
  have hcos := cos_pos' hc
  have hm := abs_lt.mp hc
  set R := √(sin cn ^ 2 + (cos cn * cos lam) ^ 2) with hR
  have hz : (⟨cos cn * cos lam, sin cn⟩ : ℂ) ≠ 0 := by
    intro h
    have a := congrArg Complex.re h
    have b := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at a b
    rw [hR, a, b] at h0
    simp at h0
  have hnorm : ‖(⟨cos cn * cos lam, sin cn⟩ : ℂ)‖ = R := by
    rw [Complex.norm_def, Complex.normSq_mk, hR]; congr 1; ring
  have hs : sin cn' = sin cn / R := by rw [hn, Complex.sin_arg, hnorm]
  have hc' : cos cn' = cos cn * cos lam / R := by rw [hn, Complex.cos_arg hz, hnorm]
  have hsh : Real.sinh ce = cos cn * sin lam / R := by rw [he, Real.sinh_arsinh]; ring
  have hmod : √(Real.sinh ce ^ 2 + cos cn' ^ 2) = cos cn / R := by
    rw [hsh, hc', show cos cn * sin lam / R = cos cn / R * sin lam by ring,
      show cos cn * cos lam / R = cos cn / R * cos lam by ring, sqrt_polar (by positivity)]
  constructor
  · exact arg_of (r := cos cn / R) (by positivity) (by rw [hc']; ring) (by rw [hsh]; ring) h1 h2
  · rw [hmod, hs]
    exact arg_of (r := 1 / R) (by positivity) (by ring) (by ring) (by linarith [pi_pos]) (by linarith [pi_pos])

/-- The arguments the forward gives to the complex Clenshaw sum are `sin`, `cos` of `2 cn'` and `sinh`, `cosh` of
`2 ce`, exactly. -/
theorem double_angles {cn lam : ℝ} (cn' ce : ℝ) (hn : cn' = Complex.arg ⟨cos cn * cos lam, sin cn⟩) (inv t : ℝ)
    (hi : inv = 1 / √(sin cn ^ 2 + (cos cn * cos lam) ^ 2)) (ht : t = sin lam * cos cn * inv) (he : ce = arsinh t)
    (h0 : 0 < √(sin cn ^ 2 + (cos cn * cos lam) ^ 2)) :
    sin cn * (cos cn * cos lam * (2 * inv * inv)) = sin (2 * cn') ∧
      cos cn * cos lam * (cos cn * cos lam * (2 * inv * inv)) - 1 = cos (2 * cn') ∧
      t * (2 * inv) = Real.sinh (2 * ce) ∧ 2 * inv * inv - 1 = Real.cosh (2 * ce) := by
  set R := √(sin cn ^ 2 + (cos cn * cos lam) ^ 2) with hR
  have hR2 : R ^ 2 = sin cn ^ 2 + (cos cn * cos lam) ^ 2 := by rw [hR, sq_sqrt (by positivity)]
  have hz : (⟨cos cn * cos lam, sin cn⟩ : ℂ) ≠ 0 := by
    intro h
    have a := congrArg Complex.re h
    have b := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at a b
    rw [a, b] at hR2
    have : R ^ 2 ≠ 0 := by positivity
    simp at hR2
    exact h0.ne' hR2
  have hnorm : ‖(⟨cos cn * cos lam, sin cn⟩ : ℂ)‖ = R := by
    rw [Complex.norm_def, Complex.normSq_mk, hR]; congr 1; ring
  have hs : sin cn' = sin cn * inv := by rw [hn, Complex.sin_arg, hnorm, hi]; ring
  have hc' : cos cn' = cos cn * cos lam * inv := by rw [hn, Complex.cos_arg hz, hnorm, hi]; ring
  have hsh : Real.sinh ce = t := by rw [he, Real.sinh_arsinh]
  have hinv : inv ^ 2 * R ^ 2 = 1 := by rw [hi]; field_simp
  have hch : Real.cosh ce = inv := by
    have h1 : Real.cosh ce ^ 2 = inv ^ 2 := by
      rw [Real.cosh_sq, hsh, ht]
      have : (sin lam * cos cn) ^ 2 + R ^ 2 = 1 := by
        rw [hR2]; linear_combination cos cn ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq cn
      linear_combination inv ^ 2 * this - hinv
    have h2 : 0 < inv := by rw [hi]; positivity
    exact (pow_left_inj₀ (Real.cosh_pos _).le h2.le two_ne_zero).mp h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sin_two_mul, hs, hc']; ring
  · rw [cos_two_mul, hc']; ring
  · rw [Real.sinh_two_mul, hsh, hch]; ring
  · rw [Real.cosh_two_mul, hsh, hch, ht]
    have : (sin lam * cos cn) ^ 2 + R ^ 2 = 1 := by
      rw [hR2]; linear_combination cos cn ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq cn
    linear_combination -inv ^ 2 * this + hinv

theorem order_range : (Rs.rangeI 0 5).reverse.toList = [4, 3, 2, 1, 0] := by
  simp [Rs.rangeI, List.range_succ]

/-- The five rounds of the loop, written out. -/
theorem clenshaw_complex_rounds (a : Array ℝ) (s c sh ch r i x5 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 : ℝ)
    (hr : r = 2 * c * ch) (hi : i = -2 * s * sh) (e5 : x5 = Rs.idx a 5) (e4 : x4 = r * x5 + Rs.idx a 4)
    (f4 : y4 = i * x5) (e3 : x3 = -x5 + r * x4 - i * y4 + Rs.idx a 3) (f3 : y3 = i * x4 + r * y4)
    (e2 : x2 = -x4 + r * x3 - i * y3 + Rs.idx a 2) (f2 : y2 = -y4 + i * x3 + r * y3)
    (e1 : x1 = -x3 + r * x2 - i * y2 + Rs.idx a 1) (f1 : y1 = -y3 + i * x2 + r * y2)
    (e0 : x0 = -x2 + r * x1 - i * y1 + Rs.idx a 0) (f0 : y0 = -y2 + i * x1 + r * y1) :
    clenshaw_complex a s c sh ch = (s * ch * x0 - c * sh * y0, s * ch * y0 + c * sh * x0) := by
  have ho : ORDER (α := ℝ) - 1 = 5 := rfl
  unfold clenshaw_complex
  simp only [Id.run, ← Array.forIn_toList, ho, order_range, List.forIn_cons, List.forIn_nil, bind, pure]
  num_goal
  rw [← hr, ← hi]
  simp only [neg_zero, zero_add, mul_zero, sub_zero, add_zero, ← e5, ← e4, ← f4, ← e3, ← f3, ← e2, ← f2, ← e1, ← f1,
    ← e0, ← f0]

/-- The complex Clenshaw sum is the Krüger series `Σ aₖ sin 2(k+1)(ξ + iη)`, real and imaginary parts: a holomorphic
function of `ξ + iη`, so the map it makes of the spherical transverse coordinates is conformal. -/
theorem clenshaw_complex_eq (a : Array ℝ) (ξ η : ℝ) :
    ((clenshaw_complex a (sin (2 * ξ)) (cos (2 * ξ)) (Real.sinh (2 * η)) (Real.cosh (2 * η))).1 : ℂ) +
        (clenshaw_complex a (sin (2 * ξ)) (cos (2 * ξ)) (Real.sinh (2 * η)) (Real.cosh (2 * η))).2 * Complex.I =
      ∑ k ∈ Finset.range 6, ((Rs.idx a k : ℝ) : ℂ) * Complex.sin (2 * (k + 1) * (ξ + η * Complex.I)) := by
  set w : ℂ := 2 * (ξ + η * Complex.I) with hw
  have hsin : Complex.sin w = (sin (2 * ξ) * Real.cosh (2 * η) : ℝ) + (cos (2 * ξ) * Real.sinh (2 * η) : ℝ) * Complex.I := by
    rw [hw, mul_add, Complex.sin_add, show (2 : ℂ) * (η * Complex.I) = (2 * η) * Complex.I by ring, Complex.sin_mul_I,
      Complex.cos_mul_I]
    push_cast; ring
  have hcos : 2 * Complex.cos w =
      (2 * cos (2 * ξ) * Real.cosh (2 * η) : ℝ) + (-2 * sin (2 * ξ) * Real.sinh (2 * η) : ℝ) * Complex.I := by
    rw [hw, mul_add, Complex.cos_add, show (2 : ℂ) * (η * Complex.I) = (2 * η) * Complex.I by ring, Complex.sin_mul_I,
      Complex.cos_mul_I]
    push_cast; ring_nf
  have rec' : ∀ k : ℕ, Complex.sin ((k + 2) * w) = 2 * Complex.cos w * Complex.sin ((k + 1) * w) - Complex.sin (k * w) := by
    intro k
    rw [show ((k : ℂ) + 2) * w = (k + 1) * w + w by ring, show (k : ℂ) * w = (k + 1) * w - w by ring, Complex.sin_add,
      Complex.sin_sub]
    ring
  set r := 2 * cos (2 * ξ) * Real.cosh (2 * η) with hr
  set i := -2 * sin (2 * ξ) * Real.sinh (2 * η) with hi
  have step : ∀ u v u' v' b : ℝ, ((-u + r * u' - i * v' + b : ℝ) : ℂ) + ((-v + i * u' + r * v' : ℝ) : ℂ) * Complex.I =
      -((u : ℂ) + v * Complex.I) + 2 * Complex.cos w * ((u' : ℂ) + v' * Complex.I) + b := by
    intro u v u' v' b
    rw [hcos]
    apply Complex.ext <;> simp <;> ring
  obtain ⟨x5, e5⟩ : ∃ x, x = Rs.idx a 5 := ⟨_, rfl⟩
  obtain ⟨x4, e4⟩ : ∃ x, x = r * x5 + Rs.idx a 4 := ⟨_, rfl⟩
  obtain ⟨y4, f4⟩ : ∃ x, x = i * x5 := ⟨_, rfl⟩
  obtain ⟨x3, e3⟩ : ∃ x, x = -x5 + r * x4 - i * y4 + Rs.idx a 3 := ⟨_, rfl⟩
  obtain ⟨y3, f3⟩ : ∃ x, x = i * x4 + r * y4 := ⟨_, rfl⟩
  obtain ⟨x2, e2⟩ : ∃ x, x = -x4 + r * x3 - i * y3 + Rs.idx a 2 := ⟨_, rfl⟩
  obtain ⟨y2, f2⟩ : ∃ x, x = -y4 + i * x3 + r * y3 := ⟨_, rfl⟩
  obtain ⟨x1, e1⟩ : ∃ x, x = -x3 + r * x2 - i * y2 + Rs.idx a 1 := ⟨_, rfl⟩
  obtain ⟨y1, f1⟩ : ∃ x, x = -y3 + i * x2 + r * y2 := ⟨_, rfl⟩
  obtain ⟨x0, e0⟩ : ∃ x, x = -x2 + r * x1 - i * y1 + Rs.idx a 0 := ⟨_, rfl⟩
  obtain ⟨y0, f0⟩ : ∃ x, x = -y2 + i * x1 + r * y1 := ⟨_, rfl⟩
  rw [clenshaw_complex_rounds a _ _ _ _ r i x5 x4 y4 x3 y3 x2 y2 x1 y1 x0 y0 hr hi e5 e4 f4 e3 f3 e2 f2 e1 f1 e0 f0]
  have h4 := step 0 0 x5 0 (Rs.idx a 4)
  have h3 := step x5 0 x4 y4 (Rs.idx a 3)
  have h2 := step x4 y4 x3 y3 (Rs.idx a 2)
  have h1 := step x3 y3 x2 y2 (Rs.idx a 1)
  have h0 := step x2 y2 x1 y1 (Rs.idx a 0)
  rw [show -(0 : ℝ) + r * x5 - i * 0 + Rs.idx a 4 = x4 by rw [e4]; ring, show -(0 : ℝ) + i * x5 + r * 0 = y4 by rw [f4]; ring] at h4
  rw [← e3, show -(0 : ℝ) + i * x4 + r * y4 = y3 by rw [f3]; ring] at h3
  rw [← e2, ← f2] at h2
  rw [← e1, ← f1] at h1
  rw [← e0, ← f0] at h0
  have hl : ((sin (2 * ξ) * Real.cosh (2 * η) * x0 - cos (2 * ξ) * Real.sinh (2 * η) * y0 : ℝ) : ℂ) +
      ((sin (2 * ξ) * Real.cosh (2 * η) * y0 + cos (2 * ξ) * Real.sinh (2 * η) * x0 : ℝ) : ℂ) * Complex.I =
      Complex.sin w * ((x0 : ℂ) + y0 * Complex.I) := by
    rw [hsin]
    generalize sin (2 * ξ) * Real.cosh (2 * η) = A
    generalize cos (2 * ξ) * Real.sinh (2 * η) = B
    apply Complex.ext <;> simp <;> ring
  have s2 := rec' 0
  have s3 := rec' 1
  have s4 := rec' 2
  have s5 := rec' 3
  have s6 := rec' 4
  have harg : ∀ k : ℂ, 2 * (k + 1) * (ξ + η * Complex.I) = (k + 1) * w := by intro k; rw [hw]; ring
  simp only [harg]
  rw [hl, h0, h1, h2, h3, h4, e5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast at s2 s3 s4 s5 s6 ⊢
  norm_num at s2 s3 s4 s5 s6 ⊢
  rw [s6, s5, s4, s3, s2]
  ring

/-- What the forward computes: the Krüger series at the transverse coordinates `cn'`, `arsinh t` of the point of
conformal latitude `β`. -/
theorem Tmerc.forward_eq (self : Tmerc ℝ) (lam phi : ℝ) (β cn' t : ℝ)
    (hβ : β = Gen.projmath.auxlat_convert phi self.cbg) (hn : cn' = Complex.arg ⟨cos β * cos lam, sin β⟩)
    (ht : t = sin lam * cos β * (1 / √(sin β ^ 2 + (cos β * cos lam) ^ 2)))
    (h0 : 0 < √(sin β ^ 2 + (cos β * cos lam) ^ 2)) (d : ℝ × ℝ)
    (hd : d = clenshaw_complex self.gtu (sin (2 * cn')) (cos (2 * cn')) (Real.sinh (2 * arsinh t))
      (Real.cosh (2 * arsinh t))) :
    Tmerc.fwd_unit self lam phi = if |Gen.fmath.asinh t + d.2| ≤ CE_LIMIT then
      .ok (self.qn * (Gen.fmath.asinh t + d.2), self.qn * (cn' + d.1) + self.zb)
    else .error .OutsideDomain := by
  obtain ⟨e1, e2, e3, e4⟩ := double_angles cn' (arsinh t) hn _ t rfl ht rfl h0
  unfold Tmerc.fwd_unit
  num_goal
  simp only [fmath_hypot]
  rw [← hβ, ← hn, ← ht, e1, e2, e3, e4, ← hd]

/-- On the sphere: exact wherever `asinh` and `sinh` are not replaced by their short series, that is from a transverse
coordinate of `0.1` up. -/
theorem Tmerc.sphere_round_trip (self : Tmerc ℝ) (hq : self.qn ≠ 0) (z1 : ∀ k, Rs.idx self.cbg k = 0)
    (z2 : ∀ k, Rs.idx self.cgb k = 0) (z3 : ∀ k, Rs.idx self.gtu k = 0) (z4 : ∀ k, Rs.idx self.utg k = 0)
    (lam phi x y : ℝ) (h1 : -π < lam) (h2 : lam ≤ π) (hp : |phi| < π / 2)
    (h0 : 0 < √(sin phi ^ 2 + (cos phi * cos lam) ^ 2))
    (big : 1 / 10 ≤ |arsinh (sin lam * cos phi * (1 / √(sin phi ^ 2 + (cos phi * cos lam) ^ 2)))|)
    (ok : Tmerc.fwd_unit self lam phi = .ok (x, y)) : Tmerc.inv_unit self x y = .ok (lam, phi) := by
  have hcz : ∀ (a : Array ℝ), (∀ k, Rs.idx a k = 0) → ∀ p q r s, clenshaw_complex a p q r s = (0, 0) := by
    intro a ha p q r s
    rw [clenshaw_complex_rounds a p q r s _ _ 0 0 0 0 0 0 0 0 0 0 0 rfl rfl (ha _).symm (by rw [ha]; ring) (by ring)
      (by rw [ha]; ring) (by ring) (by rw [ha]; ring) (by ring) (by rw [ha]; ring) (by ring) (by rw [ha]; ring) (by ring)]
    simp
  have hconv : ∀ (u s c : ℝ) (a : Array ℝ), (∀ k, Rs.idx a k = 0) → Gen.projmath.auxlat_convert_sincos u s c a = u := by
    intro u s c a ha
    unfold Gen.projmath.auxlat_convert_sincos
    num_goal
    rw [Gen.projmath.clenshaw_zero _ _ _ ha, add_zero]
  set t := sin lam * cos phi * (1 / √(sin phi ^ 2 + (cos phi * cos lam) ^ 2)) with ht
  have hlim : (Gen.fmath.SCALAR_SERIES_LIMIT : ℝ) = 1 / 10 := by show (0.1 : ℝ) = 1 / 10; norm_num
  have hsinh : Gen.fmath.sinh (arsinh t) = Real.sinh (arsinh t) := by
    unfold Gen.fmath.sinh
    rw [hlim]
    num_goal
    rw [ite_eq_right (not_lt.mpr big)]
  have hasinh : Gen.fmath.asinh t = arsinh t := by
    have : 1 / 10 ≤ |t| := by
      have h3 := Real.self_le_sinh_iff.mpr (abs_nonneg (arsinh t))
      rw [← Real.abs_sinh, Real.sinh_arsinh] at h3
      exact big.trans h3
    unfold Gen.fmath.asinh
    rw [hlim]
    num_goal
    rw [ite_eq_right (not_lt.mpr this)]
  have hf := Tmerc.forward_eq self lam phi phi _ t (hconv phi _ _ _ z1).symm rfl ht h0 _ rfl
  rw [hcz _ z3, hasinh] at hf
  rw [hf] at ok
  simp only [add_zero] at ok
  split at ok
  · rename_i hce
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨hx, hy⟩ := ok
    obtain ⟨g1, g2⟩ := gauss_sphere hp h1 h2 _ _ rfl rfl h0
    rw [← ht] at g1 g2
    unfold Tmerc.inv_unit
    num_goal
    rw [← hx, ← hy, add_sub_cancel_right, mul_div_cancel_left₀ _ hq, mul_div_cancel_left₀ _ hq,
      ite_eq_right (not_lt.mpr hce)]
    simp only [hcz _ z4, add_zero, fmath_hypot, hsinh, g1, g2, hconv _ _ _ _ z2]
  · cases ok

/-- The inverse refuses exactly the eastings beyond `CE_LIMIT`, the limit the forward never passes. -/
theorem Tmerc.inverse_domain (self : Tmerc ℝ) (x y : ℝ) :
    (∃ p, Tmerc.inv_unit self x y = .ok p) ↔ |x / self.qn| ≤ CE_LIMIT := by
  unfold Tmerc.inv_unit
  num_goal
  constructor
  · rintro ⟨p, h⟩
    split at h
    · cases h
    · rename_i hn; exact not_lt.mp hn
  · intro h
    rw [ite_eq_right (not_lt.mpr h)]
    exact ⟨_, rfl⟩

theorem Tmerc.forward_range (self : Tmerc ℝ) (hq : self.qn ≠ 0) (lam phi x y : ℝ)
    (ok : Tmerc.fwd_unit self lam phi = .ok (x, y)) : |x / self.qn| ≤ CE_LIMIT := by
  unfold Tmerc.fwd_unit at ok
  num_at ok
  split at ok
  · rename_i h
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    rw [← ok.1, mul_div_cancel_left₀ _ hq]
    exact h
  · cases ok

/-- The central meridian of each UTM zone, in radians: `6° zone - 183°`. -/
theorem utm_meridian (z : UtmZone) : (utm_central_meridian z : ℝ) = (6 * z.f0 - 183) * (π / 180) := by
  unfold utm_central_meridian
  num_goal
  norm_num
  ring

/-- `UtmZone` holds `1` to `60` and nothing else. -/
theorem utm_zone (z : Int) : (∃ u, UtmZone.try_new (α := ℝ) z = .ok u ∧ u.f0 = z) ↔ 1 ≤ z ∧ z ≤ 60 := by
  unfold UtmZone.try_new
  by_cases h8 : 0 ≤ z ∧ z ≤ 2 ^ 8 - 1
  · by_cases hz : 1 ≤ z ∧ z ≤ 60
    · have hd : (decide (1 ≤ z) && decide (z ≤ 60)) = true := by simpa using hz
      simp only [ite_eq_left h8, hd, not_true_eq_false, ite_false, hz, and_self, iff_true]
      exact ⟨_, rfl, rfl⟩
    · have hd : ¬ (decide (1 ≤ z) && decide (z ≤ 60)) = true := by simpa using hz
      simp only [ite_eq_left h8, hd, not_false_eq_true, ite_true, hz, iff_false]
      rintro ⟨u, h, -⟩
      cases h
  · have hz : ¬ (1 ≤ z ∧ z ≤ 60) := by
      intro h; exact h8 ⟨by omega, by norm_num; omega⟩
    simp only [ite_eq_right h8, hz, iff_false]
    rintro ⟨u, h, -⟩
    cases h

end ProjModel.Gen.tmerc

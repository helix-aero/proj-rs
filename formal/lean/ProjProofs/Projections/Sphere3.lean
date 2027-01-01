import ProjProofs.Projections.Globe
import ProjProofs.LemmasC
import ProjProofs.LemmasA
import ProjModel.Gen.projections.sphere3.s01
import ProjModel.Gen.projections.sphere3.s02

/-! # `sphere3`: `aitoff` and the simple conics -/

namespace ProjModel.Gen.projections.sphere3

open Real ProjModel.LotA

/-- `aitoff` has a closed inverse (Bildirici and Ipbuker's formula): it is exact over the whole map. -/
theorem Aitoff.round_trip (self : Aitoff ℝ) (lam phi x y : ℝ) (hw : self.wintri = false) (h : |phi| < π / 2)
    (h1 : -π < lam) (h2 : lam < π) (ok : Aitoff.forward self lam phi = .ok (x, y)) :
    Aitoff.inverse self x y = .ok (lam, phi) := by
  have hc := cos_pos_of_abs h
  have hcl : 0 < cos (1 / 2 * lam) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  unfold Aitoff.forward aitoff_forward at ok
  simp only [hw, Bool.false_eq_true, ite_false, num_sin, num_cos, num_hypot, num_eq, num_atan2, lit0, lit1, lit2, litHalf, pure_ok] at ok
  set S := √((cos phi * sin (1 / 2 * lam)) ^ 2 + sin phi ^ 2) with hS
  set C := cos phi * cos (1 / 2 * lam) with hC
  have hC0 : 0 < C := mul_pos hc hcl
  have hS0 : 0 ≤ S := sqrt_nonneg _
  have hS2 : S ^ 2 = (cos phi * sin (1 / 2 * lam)) ^ 2 + sin phi ^ 2 := sq_sqrt (by positivity)
  have hSC : C ^ 2 + S ^ 2 = 1 := by
    rw [hS2, hC]; nlinarith [sin_sq_add_cos_sq phi, sin_sq_add_cos_sq (1 / 2 * lam)]
  have hn : ‖(⟨C, S⟩ : ℂ)‖ = 1 := by rw [Complex.norm_def, Complex.normSq_mk, sqrt_eq_one]; linarith
  have hne : (⟨C, S⟩ : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  set a := Complex.arg ⟨C, S⟩ with ha
  have hcos : cos a = C := by rw [ha, Complex.cos_arg hne, hn, div_one]
  have hsin : sin a = S := by rw [ha, Complex.sin_arg, hn, div_one]
  have ha0 : 0 ≤ a := by rw [ha, Complex.arg_nonneg_iff]; exact hS0
  have hapi : a ≤ π := Complex.arg_le_pi _
  unfold Aitoff.inverse
  simp only [hw, Bool.false_eq_true, not_false_eq_true, ite_true, num_sin, num_cos, num_hypot, num_eq, num_atan2, num_pi, num_asin,
    lit0, lit2, litHalf]
  by_cases hS1 : S = 0
  · rw [ite_eq_left hS1] at ok
    cases ok
    have h3 : cos phi * sin (1 / 2 * lam) = 0 := by
      have := hS2; rw [hS1] at this; nlinarith [sq_nonneg (cos phi * sin (1 / 2 * lam)), sq_nonneg (sin phi)]
    have h4 : sin phi = 0 := by
      have := hS2; rw [hS1] at this; nlinarith [sq_nonneg (cos phi * sin (1 / 2 * lam)), sq_nonneg (sin phi)]
    have h5 : sin (1 / 2 * lam) = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hc.ne'
      · exact h
    have hp : phi = 0 := by rw [← arcsin_sin_abs h.le, h4, arcsin_zero]
    have hl : lam = 0 := by
      have := arcsin_sin (x := 1 / 2 * lam) (by linarith) (by linarith)
      rw [h5, arcsin_zero] at this; linarith
    subst hp; subst hl
    simp only [mul_zero, zero_pow (two_ne_zero), add_zero, sqrt_zero, sin_zero, cos_zero, lt_irrefl, or_false, ite_true, pure_ok, mul_one]
    rw [ite_eq_right (not_lt.mpr pi_pos.le), show Complex.arg ⟨0, 0⟩ = 0 from Complex.arg_zero, mul_zero]
  · rw [ite_eq_right hS1] at ok
    cases ok
    have hSp : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS1)
    have hap : 0 < a := lt_of_le_of_ne ha0 (fun h => hS1 (by rw [← hsin, ← h, sin_zero]))
    have e1 : √((1 / 2 * (2 * cos phi * sin (1 / 2 * lam) * (a / S))) ^ 2 + (sin phi * (a / S)) ^ 2) = a := by
      have : (1 / 2 * (2 * cos phi * sin (1 / 2 * lam) * (a / S))) ^ 2 + (sin phi * (a / S)) ^ 2 =
        ((cos phi * sin (1 / 2 * lam)) ^ 2 + sin phi ^ 2) * (a / S) ^ 2 := by ring
      rw [this, ← hS2, ← mul_pow, mul_div_cancel₀ _ hS1, sqrt_sq ha0]
    rw [e1, hsin, hcos, ite_eq_right (by rw [not_or]; exact ⟨not_lt.mpr hapi, not_lt.mpr hS0⟩), ite_eq_right hap.ne']
    simp only [pure_ok]
    have e2 : sin phi * (a / S) / a * S = sin phi := by field_simp
    have e3 : (⟨a * C, 1 / 2 * (2 * cos phi * sin (1 / 2 * lam) * (a / S)) * S⟩ : ℂ) =
        ⟨(a * cos phi) * cos (1 / 2 * lam), (a * cos phi) * sin (1 / 2 * lam)⟩ := by
      apply Complex.ext
      · simp only [hC]; ring
      · simp only; field_simp
    rw [e2, e3, arcsin_sin_abs h.le, arg_polar (by positivity) (by linarith) (by linarith)]
    congr 2; ring

/-! ## The conics -/

/-- The radius of a parallel, as each conic takes it. -/
theorem sconic_polar (self : Sconic ℝ) (lam rho : ℝ) (hn : self.n ≠ 0) (hr : 0 < rho * self.n) (hl : |lam * self.n| < π) :
    ∃ r, r = (if self.n < 0 then -rho else rho) ∧ 0 < r ∧
      Num.hypot (rho * sin (lam * self.n)) (self.rho_0 - (self.rho_0 - rho * cos (lam * self.n))) = r ∧
      (if self.n < 0 then Complex.arg ⟨-(self.rho_0 - (self.rho_0 - rho * cos (lam * self.n))), -(rho * sin (lam * self.n))⟩
        else Complex.arg ⟨self.rho_0 - (self.rho_0 - rho * cos (lam * self.n)), rho * sin (lam * self.n)⟩) = lam * self.n := by
  have hl := abs_lt.mp hl
  refine ⟨_, rfl, ?_⟩
  simp only [sub_sub_cancel, num_hypot]
  have e : (rho * sin (lam * self.n)) ^ 2 + (rho * cos (lam * self.n)) ^ 2 = rho ^ 2 := by
    linear_combination rho ^ 2 * sin_sq_add_cos_sq (lam * self.n)
  rw [e, sqrt_sq_eq_abs]
  by_cases h : self.n < 0
  · have hr0 : 0 < -rho := by nlinarith
    simp only [h, ite_true, ← neg_mul]
    exact ⟨hr0, abs_of_neg (by linarith), arg_polar hr0 hl.1 hl.2.le⟩
  · have hn0 : 0 < self.n := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hn)
    have hr0 : 0 < rho := by nlinarith
    simp only [h, ite_false]
    exact ⟨hr0, abs_of_pos hr0, arg_polar hr0 hl.1 hl.2.le⟩

/-- `euler`, `murd1`, `murd3`, `vitk1`: exact wherever the parallel is on the side of the apex the cone
opens to. -/
theorem Sconic.round_trip_equidistant (self : Sconic ℝ) (lam phi x y : ℝ) (hn : self.n ≠ 0)
    (hk : self.kind ≠ .Murd2 ∧ self.kind ≠ .Pconic ∧ self.kind ≠ .Tissot) (hr : 0 < (self.rho_c - phi) * self.n) (hl : |lam * self.n| < π)
    (hg : |phi| ≤ π / 2)
    (ok : Sconic.forward self lam phi = .ok (x, y)) : Sconic.inverse self x y = .ok (lam, phi) := by
  have hf : Sconic.forward self lam phi = .ok ((self.rho_c - phi) * sin (lam * self.n), self.rho_0 - (self.rho_c - phi) * cos (lam * self.n)) := by
    unfold Sconic.forward
    rcases hkk : self.kind <;> simp_all
  rw [hf] at ok; cases ok
  obtain ⟨r, hr1, hr2, h1, h2⟩ := sconic_polar self lam (self.rho_c - phi) hn hr hl
  unfold Sconic.inverse
  simp only [h1, lit0, num_atan2]
  by_cases h : self.n < 0
  · simp only [h, ite_true] at hr1 h2 ⊢
    rw [h2, hr1]
    refine Eq.trans ?_ (globe.on_globe_ok hg (mul_div_cancel_right₀ lam hn) (sub_sub_cancel self.rho_c phi))
    rcases hkk : self.kind <;> simp_all
  · simp only [h, ite_false] at hr1 h2 ⊢
    rw [h2, hr1]
    refine Eq.trans ?_ (globe.on_globe_ok hg (mul_div_cancel_right₀ lam hn) (sub_sub_cancel self.rho_c phi))
    rcases hkk : self.kind <;> simp_all

/-- The radius `tissot` gives a parallel, on the side of the apex the cone opens to: `n ρ² = ρc - 2 sin φ`. -/
theorem tissot_radius_ok {n rho_c phi rho : ℝ} (hn : n ≠ 0) (h : rho_c ≠ 2 * sin phi)
    (ok : tissot_radius n rho_c phi = .ok rho) : 0 < rho * n ∧ n * rho * rho = rho_c - 2 * sin phi := by
  unfold tissot_radius at ok
  simp only [lit0, lit2, num_sin, num_sqrt, num_copysign, abs_of_nonneg (sqrt_nonneg _)] at ok
  split at ok
  swap; · cases ok
  next h0 =>
  have e : n * ((rho_c - 2 * sin phi) / n) = rho_c - 2 * sin phi := mul_div_cancel₀ _ hn
  have h1 : 0 < (rho_c - 2 * sin phi) / n := lt_of_le_of_ne h0 (Ne.symm (div_ne_zero (sub_ne_zero.mpr h) hn))
  have s0 := sqrt_pos.mpr h1
  have s1 := mul_self_sqrt h1.le
  cases ok
  split
  · next n0 => exact ⟨mul_pos_of_neg_of_neg (neg_lt_zero.mpr s0) n0, by linear_combination n * s1 + e⟩
  · next n0 =>
    exact ⟨mul_pos s0 (lt_of_le_of_ne (not_lt.mp n0) (Ne.symm hn)), by linear_combination n * s1 + e⟩

/-- `tissot`: exact on every parallel but the one at the apex, poles included. PROJ 9.9.1 reads the radius of the parallels
as `ρc - φ` there, and its map is not Tissot's. -/
theorem Sconic.round_trip_tissot (self : Sconic ℝ) (lam phi x y : ℝ) (hn : self.n ≠ 0) (hk : self.kind = .Tissot)
    (hp : |phi| ≤ π / 2) (ha : self.rho_c ≠ 2 * sin phi) (hl : |lam * self.n| < π)
    (ok : Sconic.forward self lam phi = .ok (x, y)) : Sconic.inverse self x y = .ok (lam, phi) := by
  unfold Sconic.forward at ok
  simp only [hk] at ok
  obtain ⟨rho, hrho, ok⟩ := LotC.bind_eq_ok ok
  simp only [pure_ok, num_sin, num_cos] at ok
  cases ok
  obtain ⟨hr, hq⟩ := tissot_radius_ok hn ha hrho
  obtain ⟨r, hr1, hr2, h1, h2⟩ := sconic_polar self lam rho hn hr hl
  have back : (0.5 : ℝ) * (self.rho_c - self.n * rho * rho) = sin phi := by rw [hq]; ring
  have hs : Gen.projmath.aasin (sin phi) = .ok phi := by rw [aasin_of_le_one (abs_sin_le_one _), arcsin_sin_abs hp]
  unfold Sconic.inverse
  simp only [h1, lit0, num_atan2, hk]
  by_cases h : self.n < 0
  · simp only [h, ite_true] at hr1 h2 ⊢
    rw [h2, hr1]
    simp only [neg_neg, back, hs, Except.mapError, ok_bind, pure_ok]
    exact globe.on_globe_ok hp (mul_div_cancel_right₀ _ hn) rfl
  · simp only [h, ite_false] at hr1 h2 ⊢
    rw [h2, hr1]
    simp only [back, hs, Except.mapError, ok_bind, pure_ok]
    exact globe.on_globe_ok hp (mul_div_cancel_right₀ _ hn) rfl

theorem Sconic.round_trip_murd2 (self : Sconic ℝ) (lam phi x y : ℝ) (hn : self.n ≠ 0)
    (hk : self.kind = .Murd2) (hp : |self.sig - phi| < π / 2) (hr : 0 < (self.rho_c + tan (self.sig - phi)) * self.n)
    (hl : |lam * self.n| < π) (hg : |phi| ≤ π / 2)
    (ok : Sconic.forward self lam phi = .ok (x, y)) : Sconic.inverse self x y = .ok (lam, phi) := by
  have hf : Sconic.forward self lam phi = .ok ((self.rho_c + tan (self.sig - phi)) * sin (lam * self.n),
      self.rho_0 - (self.rho_c + tan (self.sig - phi)) * cos (lam * self.n)) := by
    unfold Sconic.forward; simp [hk]
  rw [hf] at ok; cases ok
  obtain ⟨r, hr1, hr2, h1, h2⟩ := sconic_polar self lam _ hn hr hl
  have hat : arctan (tan (self.sig - phi)) = self.sig - phi := arctan_tan (abs_lt.mp hp).1 (abs_lt.mp hp).2
  unfold Sconic.inverse
  simp only [h1, lit0, num_atan2, hk, num_atan]
  by_cases h : self.n < 0
  · simp only [h, ite_true] at hr1 h2 ⊢
    rw [h2, hr1]
    refine Eq.trans ?_ (globe.on_globe_ok hg rfl rfl)
    simp [hn, hat]
  · simp only [h, ite_false] at hr1 h2 ⊢
    rw [h2, hr1]
    refine Eq.trans ?_ (globe.on_globe_ok hg rfl rfl)
    simp [hn, hat]

theorem Sconic.round_trip_pconic (self : Sconic ℝ) (lam phi x y : ℝ) (hn : self.n ≠ 0) (hc : self.c2 ≠ 0)
    (hk : self.kind = .Pconic) (hp : |phi - self.sig| < π / 2) (hr : 0 < self.c2 * (self.c1 - tan (phi - self.sig)) * self.n)
    (hl : |lam * self.n| < π) (hg : |phi| ≤ π / 2)
    (ok : Sconic.forward self lam phi = .ok (x, y)) : Sconic.inverse self x y = .ok (lam, phi) := by
  have hf : Sconic.forward self lam phi = .ok ((self.c2 * (self.c1 - tan (phi - self.sig))) * sin (lam * self.n),
      self.rho_0 - (self.c2 * (self.c1 - tan (phi - self.sig))) * cos (lam * self.n)) := by
    unfold Sconic.forward; simp [hk]
  rw [hf] at ok; cases ok
  obtain ⟨r, hr1, hr2, h1, h2⟩ := sconic_polar self lam _ hn hr hl
  have hat : arctan (tan (phi - self.sig)) = phi - self.sig := arctan_tan (abs_lt.mp hp).1 (abs_lt.mp hp).2
  unfold Sconic.inverse
  simp only [h1, lit0, num_atan2, hk, num_atan]
  by_cases h : self.n < 0
  · simp only [h, ite_true] at hr1 h2 ⊢
    rw [h2, hr1]
    refine Eq.trans ?_ (globe.on_globe_ok hg rfl rfl)
    simp [hn, hat, hc]
  · simp only [h, ite_false] at hr1 h2 ⊢
    rw [h2, hr1]
    refine Eq.trans ?_ (globe.on_globe_ok hg rfl rfl)
    simp [hn, hat, hc]

/-- Where the origin of the plane goes: `(0, 0)` as soon as `rho_0` is the radius of the parallel `phi0`. -/
theorem Sconic.origin (self : Sconic ℝ) (phi0 : ℝ)
    (hk : self.kind ≠ .Murd2 ∧ self.kind ≠ .Pconic ∧ self.kind ≠ .Tissot) :
    Sconic.forward self 0 phi0 = .ok (0, self.rho_0 - (self.rho_c - phi0)) := by
  unfold Sconic.forward
  rcases hkk : self.kind <;> simp_all

/-- `tissot` puts its origin at `(0, 0)`, which PROJ 9.9.1 does not. -/
theorem Sconic.origin_tissot (self : Sconic ℝ) (phi0 : ℝ) (hk : self.kind = .Tissot)
    (h : tissot_radius self.n self.rho_c phi0 = .ok self.rho_0) : Sconic.forward self 0 phi0 = .ok (0, 0) := by
  unfold Sconic.forward
  simp only [hk, h, ok_bind, pure_ok, num_sin, num_cos, zero_mul, sin_zero, cos_zero, mul_zero, mul_one, sub_self]

end ProjModel.Gen.projections.sphere3

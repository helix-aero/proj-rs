import ProjProofs.Projections.Globe
import ProjProofs.LemmasC
import ProjProofs.Core.HalfTurn
import ProjModel.Gen.projections.sphere2.s01
import ProjModel.Gen.projections.sphere2.s02

/-! # `sphere2`: more projections of the sphere -/

namespace ProjModel.Gen.projections.sphere2

open Real ProjModel.LotA

/-- `asin_or` answers `arcsin` up to `1 + 1e-14`. -/
theorem asin_or_ok {v : ℝ} (h : |v| ≤ 1.00000000000001) : asin_or v = .ok (arcsin v) := by
  unfold asin_or; rw [aasin_ok h]; rfl

theorem asin_or_error {v : ℝ} (h : 1.00000000000001 < |v|) : asin_or v = .error .OutsideDomain := by
  unfold asin_or; rw [aasin_error h]; rfl

theorem asin_or_eq {v a : ℝ} (h : asin_or v = .ok a) : |v| ≤ 1.00000000000001 ∧ a = arcsin v := by
  by_cases hv : |v| ≤ 1.00000000000001
  · rw [asin_or_ok hv] at h; exact ⟨hv, by cases h; rfl⟩
  · rw [asin_or_error (not_le.mp hv)] at h; cases h

/-! ## `gn_sinu` on the sphere: `sinu`, `eck6`, `mbtfps` -/

theorem GnSinu.sinusoidal_round_trip (cx cy lam phi x y : ℝ) (hx : cx ≠ 0) (hy : cy ≠ 0) (h : |phi| < π / 2)
    (ok : GnSinu.forward ⟨.Sphere 0 1 cx cy⟩ lam phi = .ok (x, y)) :
    GnSinu.inverse ⟨.Sphere 0 1 cx cy⟩ x y = .ok (lam, phi) := by
  have hc := cos_pos_of_abs h
  unfold GnSinu.forward at ok
  simp only [num_eq, lit0, lit1, not_true_eq_false, ite_true, ite_false, num_cos, pure_ok, zero_add] at ok
  cases ok
  unfold GnSinu.inverse
  simp only [num_eq, lit0, lit1, not_true_eq_false, ite_false, num_cos, pure_ok, zero_add, ok_bind]
  rw [mul_div_cancel_left₀ _ hy]
  refine globe.on_globe_ok h.le ?_ rfl; field_simp

/-- `m > 0`: the forward iterates eight rounds at most and refuses when it does not settle. When it answers, the
inverse gives the longitude back exactly, and the sine of the latitude within `1e-14`. -/
theorem GnSinu.round_trip (m n cx cy lam phi x y : ℝ) (hm : 0 < m) (hn : 1 ≤ n) (hx : cx ≠ 0) (hy : cy ≠ 0)
    (h : |phi| ≤ π / 2) (ok : GnSinu.forward ⟨.Sphere m n cx cy⟩ lam phi = .ok (x, y)) :
    m + cos (y / cy) = 0 ∨
    ∃ phi', GnSinu.inverse ⟨.Sphere m n cx cy⟩ x y = .ok (lam, phi') ∧ |phi' - phi| ≤ 3e-7 ∧
      (|sin phi| ≤ 0.865 → |phi' - phi| ≤ 2.0e-14) := by
  unfold GnSinu.forward at ok
  simp only [num_eq, lit0, hm.ne', num_cos, num_sin, num_abs, pure_ok, throw_error, ite_false] at ok
  obtain ⟨r, hr, -, hz⟩ := guard_loop (ε := Gen.engine.TransformError) (fun z => (m * z + sin z - n * sin phi) / (m + cos z)) (tol := 1.0e-7)
    (n := 8) (z0 := phi) (fun a s => rfl) (by norm_num) (by norm_num) (I := Set.univ) trivial (fun _ _ => trivial)
  rw [hr] at ok
  simp only [ok_bind] at ok
  split at ok
  · cases ok
  · next h0 =>
    obtain ⟨z, -, e, hz⟩ := hz h0
    cases ok
    rw [mul_div_cancel_left₀ _ hy]
    by_cases hs : m + cos r.1 = 0
    · exact .inl hs
    right
    by_cases hs0 : m + cos z = 0
    · rw [hs0, div_zero, sub_zero] at e; rw [e] at hs; exact absurd hs0 hs
    have hq := newton_quad (G := fun t => m * t + sin t) (G' := fun t => m + cos t) (K := 1)
      (fun t => (((hasDerivAt_id t).const_mul m).add (hasDerivAt_sin t)).congr_deriv (by ring))
      (fun a b => by rw [add_sub_add_left_eq_sub, one_mul]; exact abs_cos_sub_le a b) (z := z) (p := n * sin phi) hs0
    beta_reduce at e hq hz
    rw [← e] at hq
    have hq : |m * r.1 + sin r.1 - n * sin phi| ≤ 1.0e-14 := by
      refine hq.trans ?_
      rw [one_mul, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hz.le 2).trans (by norm_num)
    have hn0 : 0 < n := by linarith
    have hd : |(m * r.1 + sin r.1) / n - sin phi| ≤ 1.0e-14 := by
      have : (m * r.1 + sin r.1) / n - sin phi = (m * r.1 + sin r.1 - n * sin phi) / n := by field_simp
      rw [this, abs_div, abs_of_pos hn0]
      exact (div_le_self (abs_nonneg _) hn).trans hq
    have hv : |(m * r.1 + sin r.1) / n| ≤ 1.00000000000001 := by
      have := abs_add_le ((m * r.1 + sin r.1) / n - sin phi) (sin phi)
      rw [sub_add_cancel] at this
      have := abs_sin_le_one phi
      norm_num at hd ⊢; linarith
    refine ⟨arcsin ((m * r.1 + sin r.1) / n), ?_, lat_of_sin h hd⟩
    unfold GnSinu.inverse
    simp only [num_eq, lit0, hm.ne', num_cos, num_sin, pure_ok, not_false_eq_true, ite_true]
    rw [mul_div_cancel_left₀ _ hy, asin_or_ok hv]
    simp only [ok_bind]
    refine globe.on_globe_ok (abs_le.mpr ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩) ?_ rfl; field_simp

theorem GnSinu.area (m n x y : ℝ) (hm : 0 < m) (hn : 0 < n)
    (h : |(m * (y / √((m + 1) / n)) + sin (y / √((m + 1) / n))) / n| < 1)
    (hc : m + cos (y / √((m + 1) / n)) ≠ 0) :
    InvAreaScale (GnSinu.inverse ⟨gn_sphere m n⟩) x y 1 := by
  have hcy : 0 < √((m + 1) / n) := sqrt_pos.mpr (by positivity)
  have hcy2 : √((m + 1) / n) * √((m + 1) / n) = (m + 1) / n := mul_self_sqrt (by positivity)
  set cy := √((m + 1) / n) with hd
  have hdy : HasDerivAt (fun v : ℝ => v / cy) (1 / cy) y := (hasDerivAt_id y).div_const _
  refine .of_arcsin (g := fun v => 1 / (cy / (m + 1) * (m + cos (v / cy)))) (s := fun v => (m * (v / cy) + sin (v / cy)) / n)
    (fun u => ?_) (((hdy.cos.const_add m).const_mul _).fun_inv ?_ |>.congr_of_eventuallyEq (.of_forall fun _ => one_div _)) (((hdy.const_mul m).add hdy.sin).div_const n) h ?_
  · have : ContinuousAt (fun v : ℝ => (m * (v / cy) + sin (v / cy)) / n) y := by fun_prop
    filter_upwards [eventually_abs_lt this h] with v hv
    unfold GnSinu.inverse gn_sphere
    simp only [num_eq, num_sqrt, num_sin, num_cos, lit0, lit1, hm.ne', not_false_eq_true, ite_true, ← hd]
    rw [asin_or_ok (hv.le.trans (by norm_num))]
    simp only [ok_bind, pure_ok]
    refine globe.on_globe_ok (abs_le.mpr ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩) ?_ rfl; ring
  · positivity
  · field_simp
    rw [sq, hcy2]; field_simp

theorem Urmfps.round_trip (self : Urmfps ℝ) (lam phi x y : ℝ) (hn : 0 < self.n) (hn1 : self.n ≤ 1) (hy : self.c_y ≠ 0)
    (h : |phi| < π / 2) (ok : Urmfps.forward self lam phi = .ok (x, y)) :
    Urmfps.inverse self x y = .ok (lam, phi) := by
  have hs : |self.n * sin phi| < 1 := by
    rw [abs_mul, abs_of_pos hn]; nlinarith [abs_sin_lt_one h, abs_nonneg (sin phi)]
  have hs' := abs_lt.mp hs
  unfold Urmfps.forward URMFPS_CX at ok
  simp only [num_sin, num_cos] at ok
  rw [asin_or_ok (hs.le.trans (by norm_num))] at ok
  simp only [ok_bind, pure_ok] at ok
  cases ok
  have hc : 0 < cos (arcsin (self.n * sin phi)) := cos_pos_of_mem_Ioo
    ⟨neg_pi_div_two_lt_arcsin.mpr hs'.1, arcsin_lt_pi_div_two.mpr hs'.2⟩
  unfold Urmfps.inverse URMFPS_CX
  simp only [num_sin, num_cos]
  rw [mul_div_cancel_left₀ _ hy, sin_arcsin hs'.1.le hs'.2.le, mul_div_cancel_left₀ _ hn.ne',
    asin_or_ok ((abs_sin_le_one _).trans (by norm_num)), arcsin_sin_abs h.le]
  simp only [ok_bind, pure_ok]
  congr 2; field_simp

theorem Putp3.round_trip (self : Putp3 ℝ) (lam phi x y : ℝ) (h : 1 - self.a * phi ^ 2 ≠ 0) (hp : |phi| ≤ π / 2)
    (ok : Putp3.forward self lam phi = .ok (x, y)) : Putp3.inverse self x y = .ok (lam, phi) := by
  cases ok
  unfold Putp3.inverse PUTP3_C
  simp only [lit1]
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  have h : 1 - self.a * phi * phi ≠ 0 := by rw [mul_assoc, ← sq]; exact h
  refine globe.on_globe_ok hp ?_ rfl; field_simp

theorem Putp5.round_trip (self : Putp5 ℝ) (lam phi x y : ℝ) (h : self.a - self.b * √(1 + 1.2158542 * phi ^ 2) ≠ 0) (hp : |phi| ≤ π / 2)
    (ok : Putp5.forward self lam phi = .ok (x, y)) : Putp5.inverse self x y = .ok (lam, phi) := by
  cases ok
  unfold Putp5.inverse PUTP5_C PUTP5_D
  simp only [lit1, num_sqrt]
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  have h : self.a - self.b * √(1 + 1.2158542 * phi * phi) ≠ 0 := by rw [mul_assoc, ← sq]; exact h
  refine globe.on_globe_ok hp ?_ rfl; field_simp

theorem Times.round_trip (self : Times) (lam phi x y : ℝ) (hp : |phi| ≤ π / 2)
    (ok : Times.forward self lam phi = .ok (x, y)) : Times.inverse self x y = .ok (lam, phi) := by
  cases ok
  have h := abs_le.mp hp
  have h0 := pi_pos
  unfold Times.inverse
  simp only [num_powi, num_sin, num_atan, num_tan, lit2, fracPi4_real]
  rw [mul_div_cancel_left₀ _ (by norm_num), arctan_tan (by linarith) (by linarith)]
  have : 0 < 0.74482 - 0.34588 * sin (π / 4 * tan (phi / 2)) ^ (2 : ℤ) := by
    have := sin_sq_le_one (π / 4 * tan (phi / 2))
    rw [zpow_ofNat]; norm_num; linarith
  refine globe.on_globe_ok hp ?_ ?_
  · rw [mul_div_assoc, div_self this.ne', mul_one]
  · ring

theorem Tobmerc.round_trip (self : Tobmerc ℝ) (lam phi x y : ℝ) (hk : self.k0 ≠ 0)
    (ok : Tobmerc.forward self lam phi = .ok (x, y)) : Tobmerc.inverse self x y = .ok (lam, phi) := by
  unfold Tobmerc.forward at ok
  simp only [num_abs, fracPi2_real, num_cos, num_asinh, num_tan] at ok
  split at ok
  · cases ok
  · next h =>
    cases ok
    have h := not_le.mp h
    have hc := cos_pos_of_abs h
    unfold Tobmerc.inverse
    simp only [num_atan, num_sinh, num_cos]
    rw [mul_div_cancel_left₀ _ hk, sinh_arsinh, arctan_tan (abs_lt.mp h).1 (abs_lt.mp h).2]
    congr 2; field_simp

theorem Tobmerc.forward_error_iff (self : Tobmerc ℝ) (lam phi : ℝ) :
    Tobmerc.forward self lam phi = .error .OutsideDomain ↔ π / 2 ≤ |phi| := by
  unfold Tobmerc.forward
  simp only [num_abs, fracPi2_real]
  split
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩
  · next h => exact ⟨fun h' => (by cases h'), fun h' => absurd h' h⟩

theorem Sts.round_trip (self : Sts ℝ) (lam phi x y : ℝ) (hx : self.c_x ≠ 0) (hy : self.c_y ≠ 0) (hp : 0 < self.c_p)
    (hp1 : self.c_p ≤ 1) (h : |phi| < π / 2) (ok : Sts.forward self lam phi = .ok (x, y)) :
    Sts.inverse self x y = .ok (lam, phi) := by
  have hc := cos_pos_of_abs h
  have h2 : |phi * self.c_p| < π / 2 := by
    rw [abs_mul, abs_of_pos hp]; nlinarith [abs_nonneg phi]
  have hc2 := cos_pos_of_abs h2
  unfold Sts.forward at ok
  unfold Sts.inverse
  by_cases ht : self.tan_mode = true
  · simp only [ht, ite_true, num_cos, num_tan, pure_ok] at ok ⊢
    cases ok
    simp only [num_atan, ok_bind]
    rw [mul_div_cancel_left₀ _ hy, arctan_tan (abs_lt.mp h2).1 (abs_lt.mp h2).2, mul_div_cancel_right₀ _ hp.ne']
    refine globe.on_globe_ok h.le ?_ rfl; field_simp
  · simp only [ht, Bool.false_eq_true, ite_false, num_cos, num_sin, pure_ok] at ok ⊢
    cases ok
    rw [mul_div_cancel_left₀ _ hy, asin_or_ok ((abs_sin_le_one _).trans (by norm_num)), arcsin_sin_abs h2.le]
    simp only [ok_bind]
    rw [mul_div_cancel_right₀ _ hp.ne']
    refine globe.on_globe_ok h.le ?_ rfl; field_simp

/-- `kav5`, `qua_aut`, `mbt_s`, `fouc`: the area is exactly that of the sphere, since `sts` sets `c_x c_y c_p = 1`. -/
theorem Sts.area (self : Sts ℝ) (lam phi : ℝ) (h : cos (phi * self.c_p) ≠ 0) :
    AreaScale (Sts.forward self) lam phi (self.c_x * self.c_y * self.c_p) := by
  have hd : HasDerivAt (fun p : ℝ => p * self.c_p) self.c_p phi := by simpa using (hasDerivAt_id phi).mul_const self.c_p
  by_cases ht : self.tan_mode = true
  · refine .of_pseudo (g := fun p => self.c_x * cos p * (cos (p * self.c_p) * cos (p * self.c_p)))
      (h := fun p => self.c_y * tan (p * self.c_p)) (fun l => .of_forall fun p => ?_)
      (((hasDerivAt_cos phi).const_mul _).mul (hd.cos.mul hd.cos)) (((hasDerivAt_tan h).comp phi hd).const_mul _) ?_
    · unfold Sts.forward; simp only [ht, ite_true, num_cos, num_tan, pure_ok]; congr 2; ring
    · field_simp
  · refine .of_pseudo (g := fun p => self.c_x * cos p / cos (p * self.c_p))
      (h := fun p => self.c_y * sin (p * self.c_p)) (fun l => .of_forall fun p => ?_)
      (((hasDerivAt_cos phi).const_mul _).div hd.cos h) (hd.sin.const_mul _) ?_
    · unfold Sts.forward; simp only [ht, Bool.false_eq_true, ite_false, num_cos, num_sin, pure_ok]; congr 2; ring
    · field_simp

theorem NellH.area (self : NellH) (lam phi : ℝ) (h : |phi| < π) : AreaScale (NellH.forward self) lam phi 1 := by
  have hc : 0 < cos (1 / 2 * phi) := by
    apply cos_pos_of_abs; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have hd : HasDerivAt (fun p : ℝ => 1 / 2 * p) (1 / 2) phi := by simpa using (hasDerivAt_id phi).const_mul (1 / 2 : ℝ)
  refine .of_pseudo (g := fun p => 1 / 2 * (1 + cos p)) (h := fun p => 2 * (p - tan (1 / 2 * p)))
    (fun l => .of_forall fun p => ?_) (((hasDerivAt_cos phi).const_add _).const_mul _)
    (((hasDerivAt_id phi).sub ((hasDerivAt_tan hc.ne').comp phi hd)).const_mul _) ?_
  · unfold NellH.forward; simp only [num_cos, num_tan, lit1, lit2, litHalf]; congr 2; ring
  · have : cos phi = 2 * cos (1 / 2 * phi) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
    rw [this]; generalize cos (1 / 2 * phi) = c at hc; field_simp; ring

theorem Loxim.round_trip (self : Loxim ℝ) (lam phi x y : ℝ) (h1 : |self.phi1| < π / 2)
    (h2 : self.tanphi1 = tan (π / 4 + 1 / 2 * self.phi1)) (h3 : self.cosphi1 ≠ 0) (h : |phi| < π / 2 - 2e-8)
    (ok : Loxim.forward self lam phi = .ok (x, y)) : Loxim.inverse self x y = .ok (lam, phi) := by
  cases ok
  have hg : |phi| ≤ π / 2 := h.le.trans (by norm_num)
  have hp := abs_lt.mp h
  have hp1 := abs_lt.mp h1
  unfold Loxim.inverse LOXIM_EPS
  simp only [num_abs, num_ln, num_tan, fracPi2_real, fracPi4_real, lit0, litHalf, sub_add_cancel]
  by_cases h4 : |phi - self.phi1| < 1.0e-8
  · rw [ite_eq_left h4, ite_eq_left h4]; refine globe.on_globe_ok hg ?_ rfl; field_simp
  · rw [ite_eq_right h4, ite_eq_right h4]
    have h5 : ¬ (|π / 4 + 1 / 2 * phi| < 1.0e-8 ∨ |(|π / 4 + 1 / 2 * phi| - π / 2)| < 1.0e-8) := by
      norm_num at hp
      rw [abs_of_pos (by linarith : 0 < π / 4 + 1 / 2 * phi), abs_of_neg (by linarith : π / 4 + 1 / 2 * phi - π / 2 < 0)]
      norm_num
      constructor <;> linarith
    rw [ite_eq_right h5, ite_eq_right h5]
    norm_num at hp
    have hy : phi - self.phi1 ≠ 0 := by
      intro h; rw [h] at h4; norm_num at h4
    have ht1 : 0 < tan (π / 4 + 1 / 2 * self.phi1) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
    have ht : 0 < tan (π / 4 + 1 / 2 * phi) := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
    have hl : log (tan (π / 4 + 1 / 2 * phi) / self.tanphi1) ≠ 0 := by
      rw [h2]
      apply log_ne_zero_of_pos_of_ne_one (by positivity)
      intro he
      rw [div_eq_one_iff_eq ht1.ne'] at he
      have := injOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ he
      exact hy (by linarith)
    generalize log (tan (π / 4 + 1 / 2 * phi) / self.tanphi1) = L at hl
    refine globe.on_globe_ok hg ?_ rfl; field_simp

/-- `hammer`, whatever `W` and `M`: the inverse is exact off the poles, the edge of the map included. PROJ 9.9.1 refuses the
edge, and its inverse is wrong for another `M` than 1. -/
theorem Hammer.round_trip (self : Hammer ℝ) (lam phi x y : ℝ) (hw : 0 < self.w) (hm : self.m ≠ 0) (hrm : self.rm ≠ 0)
    (h : |phi| < π / 2) (h1 : |lam * self.w| < π) (hl : |lam| ≤ π) (h2 : 1.0e-10 ≤ cos phi)
    (ok : Hammer.forward self lam phi = .ok (x, y)) : Hammer.inverse self x y = .ok (lam, phi) := by
  have hc := cos_pos_of_abs h
  have h1' := abs_lt.mp h1
  set C := cos phi * cos (lam * self.w) with hC
  have hD : 0 < 1 + C := by
    have h3 : -1 < cos (lam * self.w) := by
      rw [← cos_pi, ← cos_abs (lam * self.w)]
      exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl h1
    nlinarith [cos_le_one phi]
  unfold Hammer.forward at ok
  simp only [num_eq, num_cos, num_sin, num_sqrt, lit0, lit1, lit2, ← hC, hD.ne', ite_false, pure_ok] at ok
  cases ok
  set d := √(2 / (1 + C)) with hd
  have hd0 : 0 < d := sqrt_pos.mpr (by positivity)
  have hd2 : d * d = 2 / (1 + C) := mul_self_sqrt (by positivity)
  have ex : self.m * d * cos phi * sin (lam * self.w) / self.m = d * (cos phi * sin (lam * self.w)) := by field_simp
  have ey : self.rm * d * sin phi / self.rm = d * sin phi := by field_simp
  have hz : √(1 - 1 / 4 * (d * (cos phi * sin (lam * self.w))) * (d * (cos phi * sin (lam * self.w)))
      - 1 / 4 * (d * sin phi) * (d * sin phi)) = 1 / d := by
    rw [sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    have e1 : (cos phi * sin (lam * self.w)) ^ 2 + sin phi ^ 2 = (1 - C) * (1 + C) := by
      rw [hC]; nlinarith [sin_sq_add_cos_sq phi, sin_sq_add_cos_sq (lam * self.w)]
    have e2 : 1 / d * (1 / d) = (1 + C) / 2 := by rw [one_div_mul_one_div, hd2]; field_simp
    have e3 : 1 - 1 / 4 * (d * (cos phi * sin (lam * self.w))) * (d * (cos phi * sin (lam * self.w)))
      - 1 / 4 * (d * sin phi) * (d * sin phi) = 1 - 1 / 4 * (d * d) * ((cos phi * sin (lam * self.w)) ^ 2 + sin phi ^ 2) := by
      ring
    rw [e2, e3, e1, hd2]; field_simp; ring
  have e2 : 2 * (1 / d) * (1 / d) - 1 = C := by
    have : 2 * (1 / d) * (1 / d) = 2 / (d * d) := by field_simp
    rw [this, hd2]; field_simp; ring
  have e4 : 1 / d * (d * sin phi) = sin phi := by field_simp
  have e5 : d * (cos phi * sin (lam * self.w)) * (1 / d) = cos phi * sin (lam * self.w) := by field_simp
  have e6 : √((cos phi * sin (lam * self.w)) ^ 2 + C ^ 2) = cos phi := by
    rw [hC, show (cos phi * sin (lam * self.w)) ^ 2 + (cos phi * cos (lam * self.w)) ^ 2 =
      cos phi ^ 2 * (sin (lam * self.w) ^ 2 + cos (lam * self.w) ^ 2) by ring, sin_sq_add_cos_sq, mul_one, sqrt_sq hc.le]
  unfold Hammer.inverse
  simp only [num_sqrt, num_isNan, num_hypot, num_atan2, lit1, lit2, litQuarter, ex, ey, hz, e2, e4, e5, e6,
    Bool.false_eq_true, ite_false, not_lt.mpr h2]
  rw [asin_or_ok ((abs_sin_le_one _).trans (by norm_num)), arcsin_sin_abs h.le]
  have e7 : Complex.arg ⟨C, cos phi * sin (lam * self.w)⟩ / self.w = lam := by
    rw [hC, arg_polar hc h1'.1 h1'.2.le]; field_simp
  simp only [ok_bind, e7, Gen.projmath.half_turn_ok hl, Except.mapError, pure_ok]

/-! ## `moll`, `wag4`, `wag5` -/

/-- Outside `[-1, 1]` the arcsine stops at the pole, which is nearer to a sine. -/
theorem sin_arcsin_near {a s d : ℝ} (hs : |s| ≤ 1) (h : |a - s| ≤ d) : |sin (arcsin a) - s| ≤ d := by
  have hs := abs_le.mp hs
  have h' := abs_le.mp h
  rcases le_total 1 a with h1 | h1
  · rw [arcsin_of_one_le h1, sin_pi_div_two, abs_le]; constructor <;> linarith
  · rcases le_total a (-1) with h2 | h2
    · rw [arcsin_of_le_neg_one h2, sin_neg, sin_pi_div_two, abs_le]; constructor <;> linarith
    · rwa [sin_arcsin h2 h1]

/-- What `Moll.forward` leaves, once its iteration is unfolded: the point of the pole, or the auxiliary angle `2 t`
that solves `2 t + sin 2 t = c_p sin phi` within `1e-14`. -/
theorem moll_forward (self : Moll ℝ) (lam phi x y : ℝ) (ok : Moll.forward self lam phi = .ok (x, y)) :
    (x = 0 ∧ |y| = |self.c_y|) ∨ ∃ t, x = self.c_x * lam * cos t ∧ y = self.c_y * sin t ∧
      |2 * t + sin (2 * t) - self.c_p * sin phi| ≤ 1.0e-14 := by
  unfold Moll.forward at ok
  simp only [num_cos, num_sin, num_abs, pure_ok, lit0, lit1, fracPi2_real] at ok
  obtain ⟨r, hr, -, hz⟩ := guard_loop (ε := Gen.engine.TransformError)
    (fun z => (z + sin z - self.c_p * sin phi) / (1 + cos z)) (tol := 1.0e-7)
    (n := 30) (z0 := phi) (fun a s => rfl) (by norm_num) (by norm_num) (I := Set.univ) trivial (fun _ _ => trivial)
  rw [hr] at ok
  simp only [ok_bind] at ok
  split at ok
  · cases ok
    left
    split
    · rw [cos_neg, cos_pi_div_two, sin_neg, sin_pi_div_two]; exact ⟨by ring, by rw [mul_neg, mul_one, abs_neg]⟩
    · rw [cos_pi_div_two, sin_pi_div_two]; exact ⟨by ring, by rw [mul_one]⟩
  · next h0 =>
    obtain ⟨z, -, e, hz⟩ := hz h0
    cases ok
    have e2 : 2 * (r.1 * 0.5) = r.1 := by rw [litHalf]; ring
    by_cases hs0 : 1 + cos z = 0
    · left
      rw [hs0, div_zero, sub_zero] at e
      have h1 : cos (r.1 * 0.5) = 0 := by
        have h2 := cos_sq (r.1 * 0.5)
        have h3 : cos r.1 = -1 := by rw [e]; linarith
        rw [e2, h3] at h2; norm_num at h2 ⊢; exact h2
      have h2 : |sin (r.1 * 0.5)| = 1 := by
        rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sin_sq, h1]; norm_num
      exact ⟨by rw [h1, mul_zero], by rw [abs_mul, h2, mul_one]⟩
    · right
      refine ⟨_, rfl, rfl, ?_⟩
      rw [e2]
      have hq := newton_quad (G := fun t => t + sin t) (G' := fun t => 1 + cos t) (K := 1)
        (fun t => (hasDerivAt_id t).add (hasDerivAt_sin t))
        (fun a b => by rw [add_sub_add_left_eq_sub, one_mul]; exact abs_cos_sub_le a b) (z := z) (p := self.c_p * sin phi) hs0
      beta_reduce at e hq hz
      rw [← e] at hq
      refine hq.trans ?_
      rw [one_mul, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hz.le 2).trans (by norm_num)

/-- Where the forward does not answer the pole, the inverse gives the longitude back exactly and the latitude
within `3e-7`, `2e-14` below 60 degrees. The hypothesis on `c_p` leaves out the last arc second or so for `moll`,
where `c_p = π`; it always holds for `wag4` and `wag5`. The sine of the latitude comes back within `1e-14` everywhere. -/
theorem Moll.round_trip (self : Moll ℝ) (lam phi x y : ℝ) (hx : self.c_x ≠ 0) (hy : self.c_y ≠ 0) (hp : 1 ≤ self.c_p)
    (h : |phi| ≤ π / 2) (hl : |lam| ≤ π) (h1 : self.c_p * |sin phi| ≤ π - 1.0e-14)
    (ok : Moll.forward self lam phi = .ok (x, y)) :
    (x = 0 ∧ |y| = |self.c_y|) ∨ ∃ phi', Moll.inverse self x y = .ok (lam, phi') ∧ |phi' - phi| ≤ 3e-7 ∧
      (|sin phi| ≤ 0.865 → |phi' - phi| ≤ 2.0e-14) ∧ |sin phi' - sin phi| ≤ 1.0e-14 := by
  rcases moll_forward self lam phi x y ok with h0 | ⟨t, rfl, rfl, ht⟩
  · exact .inl h0
  have hp0 : 0 < self.c_p := by linarith
  have ht1 : |2 * t| ≤ π := by
    apply abs_le_pi_of_add_sin
    have := abs_add_le (2 * t + sin (2 * t) - self.c_p * sin phi) (self.c_p * sin phi)
    rw [sub_add_cancel, abs_mul self.c_p, abs_of_pos hp0] at this; linarith
  have ht2 : |t| ≤ π / 2 := by rw [abs_mul, abs_two] at ht1; linarith
  by_cases hc : cos t = 0
  · left
    have : |sin t| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, sin_sq, hc]; norm_num
    exact ⟨by rw [hc, mul_zero], by rw [abs_mul, this, mul_one]⟩
  right
  have hd : |(t + t + sin (t + t)) / self.c_p - sin phi| ≤ 1.0e-14 := by
    have : (t + t + sin (t + t)) / self.c_p - sin phi = (2 * t + sin (2 * t) - self.c_p * sin phi) / self.c_p := by
      rw [← two_mul]; field_simp
    rw [this, abs_div, abs_of_pos hp0]
    exact (div_le_self (abs_nonneg _) hp).trans ht
  have hv : |(t + t + sin (t + t)) / self.c_p| ≤ 1.00000000000001 := by
    have := abs_add_le ((t + t + sin (t + t)) / self.c_p - sin phi) (sin phi)
    rw [sub_add_cancel] at this
    have := abs_sin_le_one phi
    norm_num at hd ⊢; linarith
  refine ⟨_, ?_, (lat_of_sin h hd).1, (lat_of_sin h hd).2, sin_arcsin_near (abs_sin_le_one phi) hd⟩
  unfold Moll.inverse
  simp only [num_sin, num_cos, num_abs, num_pi]
  rw [mul_div_cancel_left₀ _ hy, asin_or_ok ((abs_sin_le_one _).trans (by norm_num)), arcsin_sin_abs ht2]
  have e : self.c_x * lam * cos t / (self.c_x * cos t) = lam := by field_simp
  simp only [ok_bind, e, Gen.projmath.half_turn_ok hl, Except.mapError, asin_or_ok hv]; rfl

/-- Away from the poles by `0.179` radian, a latitude is known as well as its sine. -/
theorem lat_of_near_sin {q r : ℝ} (hr : |r| ≤ 1.391) (h : |q - r| ≤ 3e-7) (hs : |sin q - sin r| ≤ 1.0e-14) : |q - r| ≤ 1.4e-13 := by
  have p1 := pi_gt_d2
  have p2 := pi_lt_d2
  have pp := pi_pos
  have hm : |(q + r) / 2| ≤ 1.3911 := by
    rw [show (q + r) / 2 = r + (q - r) / 2 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]; norm_num at hr h ⊢; linarith
  have hc : 0.1135 ≤ cos ((q + r) / 2) := by
    rw [← cos_abs, ← sin_pi_div_two_sub]
    have := mul_le_sin (x := π / 2 - |(q + r) / 2|) (by linarith) (by linarith [abs_nonneg ((q + r) / 2)])
    refine le_trans ?_ this
    rw [div_mul_eq_mul_div, le_div_iff₀ pp]
    norm_num at hm p1 p2 ⊢; linarith
  have hd : 0.63 * |(q - r) / 2| ≤ |sin ((q - r) / 2)| := by
    have e : |sin ((q - r) / 2)| = sin |(q - r) / 2| := by
      have b : |(q - r) / 2| ≤ π := by rw [abs_div, abs_two]; linarith
      rcases abs_cases ((q - r) / 2) with ⟨m, s⟩ | ⟨m, s⟩ <;> rw [m] at b ⊢
      · exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi s b)
      · rw [sin_neg, abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le s.le (by linarith))]
    rw [e]
    refine le_trans ?_ (mul_le_sin (abs_nonneg _) (by rw [abs_div, abs_two]; linarith))
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [le_div_iff₀ pp]; norm_num at p2 ⊢; linarith
  rw [sin_sub_sin, abs_mul, abs_mul, abs_two, abs_of_nonneg (le_trans (by norm_num) hc)] at hs
  have k := mul_le_mul hd hc (by norm_num) (abs_nonneg _)
  rw [abs_div, abs_two] at k
  norm_num at k hs ⊢
  linarith

/-- Wagner V is the map of Mollweide's equation on the latitude times `0.8855`: the pole is drawn away from the tip, so the longitude
comes back exactly and the latitude within `1.6e-13` up to the poles, which the inverse accepts. -/
theorem WagnerV.round_trip (self : WagnerV ℝ) (lam phi x y : ℝ) (hx : self.moll.c_x ≠ 0) (hy : self.moll.c_y ≠ 0) (hp : 1 ≤ self.moll.c_p)
    (h : |phi| ≤ π / 2) (hl : |lam| ≤ π) (h1 : self.moll.c_p ≤ π - 1.0e-14) (ok : WagnerV.forward self lam phi = .ok (x, y)) :
    (x = 0 ∧ |y| = |self.moll.c_y|) ∨ ∃ phi', WagnerV.inverse self x y = .ok (lam, phi') ∧ |phi' - phi| ≤ 1.6e-13 := by
  have p2 := pi_lt_d4
  have C : (WAGNER_V_LATITUDE : ℝ) = 0.8855 := rfl
  have hr : |WAGNER_V_LATITUDE * phi| ≤ 1.391 := by
    rw [C, abs_mul, abs_of_pos (by norm_num)]; norm_num at h p2 ⊢; linarith
  rcases Moll.round_trip self.moll lam (WAGNER_V_LATITUDE * phi) x y hx hy hp (hr.trans (by linarith [pi_gt_d2])) hl
    ((mul_le_of_le_one_right (by linarith) (abs_sin_le_one _)).trans h1) ok with h0 | ⟨q, hK, b1, -, b3⟩
  · exact .inl h0
  refine .inr ⟨Rs.clampF (q / WAGNER_V_LATITUDE) (-(π / 2)) (π / 2), ?_, ?_⟩
  all_goals
    have b := lat_of_near_sin hr b1 b3
    have e : |q / WAGNER_V_LATITUDE - phi| ≤ 1.6e-13 := by
      rw [show q / (WAGNER_V_LATITUDE : ℝ) - phi = (q - WAGNER_V_LATITUDE * phi) / WAGNER_V_LATITUDE by rw [C]; field_simp, abs_div, C,
        abs_of_pos (by norm_num : (0 : ℝ) < 0.8855), div_le_iff₀ (by norm_num)]
      rw [C] at b; norm_num at b ⊢; linarith
  · have n : ¬ |q / WAGNER_V_LATITUDE| > π / 2 + 1.0e-9 := by
      have := abs_sub_abs_le_abs_sub (q / WAGNER_V_LATITUDE) phi
      norm_num at e this ⊢; linarith
    unfold WagnerV.inverse
    rw [hK]
    simp only [ok_bind, num_abs, LotC.num_div, fracPi2_real, LotC.num_add, LotC.num_neg]
    rw [if_neg n]; rfl
  · have g := abs_le.mp h
    have e' := abs_le.mp e
    simp only [Rs.clampF, LotC.num_lt, LotC.num_gt]
    rw [abs_le]
    split_ifs <;> constructor <;> linarith

/-- The scale of the areas of Wagner V, `x_lam y_phi / cos phi` along the parametric angle `t` of its equation: 1 on the equator to
`1e-5`, and it grows as `cos (0.8855 phi) / cos phi`. PROJ 9.9.1 draws a map whose scale is 1.13 everywhere. -/
theorem WagnerV.area_scale (phi t : ℝ) (hc : cos phi ≠ 0) (ht : 1 + cos (2 * t) ≠ 0) :
    let t' := 3.00896 * (WAGNER_V_LATITUDE * cos (WAGNER_V_LATITUDE * phi)) / (2 * (1 + cos (2 * t)))
    0.90977 * cos t * (1.65014 * (cos t * t')) / cos phi =
      0.90977 * 1.65014 * 3.00896 * 0.8855 / 4 * (cos (WAGNER_V_LATITUDE * phi) / cos phi) ∧
      |0.90977 * 1.65014 * 3.00896 * 0.8855 / 4 - (1 : ℝ)| ≤ 1e-5 := by
  intro t'
  refine ⟨?_, by norm_num [abs_le]⟩
  have k : 1 + cos (2 * t) = 2 * cos t ^ 2 := by rw [cos_two_mul]; ring
  have c0 : cos t ≠ 0 := by rintro c0; rw [k, c0] at ht; simp at ht
  simp only [t', k, show (WAGNER_V_LATITUDE : ℝ) = 0.8855 from rfl]
  field_simp
  ring

/-- Every answer is a longitude of the map. PROJ 9.9.1 refuses its edge, that the forward draws. -/
theorem Moll.inverse_in_map (self : Moll ℝ) (x y lam phi : ℝ) (ok : Moll.inverse self x y = .ok (lam, phi)) :
    |lam| ≤ π := by
  unfold Moll.inverse at ok
  obtain ⟨t, -, ok⟩ := LotC.bind_eq_ok ok
  obtain ⟨l, hl, ok⟩ := LotC.bind_eq_ok ok
  obtain ⟨p, -, ok⟩ := LotC.bind_eq_ok ok
  cases ok
  exact (Gen.projmath.of_half_turn hl).1

theorem Moll.area (self : Moll ℝ) (x y : ℝ) (hx : self.c_x ≠ 0) (hy : self.c_y ≠ 0) (hp : self.c_p ≠ 0)
    (h : |y / self.c_y| < 1) (hl : |x / (self.c_x * cos (arcsin (y / self.c_y)))| < π)
    (h1 : |(arcsin (y / self.c_y) + arcsin (y / self.c_y) + sin (arcsin (y / self.c_y) + arcsin (y / self.c_y))) / self.c_p| < 1) :
    InvAreaScale (Moll.inverse self) x y (4 / (self.c_x * self.c_y * self.c_p)) := by
  have h' := abs_lt.mp h
  have hc : 0 < cos (arcsin (y / self.c_y)) := cos_pos_of_mem_Ioo
    ⟨neg_pi_div_two_lt_arcsin.mpr h'.1, arcsin_lt_pi_div_two.mpr h'.2⟩
  have hdy : HasDerivAt (fun v : ℝ => v / self.c_y) (1 / self.c_y) y := (hasDerivAt_id y).div_const _
  have ht := (hasDerivAt_arcsin h'.1.ne' h'.2.ne).comp y hdy
  have hcc : ContinuousAt (fun v => cos (arcsin (v / self.c_y))) y := by fun_prop
  have key : ∀ u v, |v / self.c_y| < 1 → |u / (self.c_x * cos (arcsin (v / self.c_y)))| < π →
      |(arcsin (v / self.c_y) + arcsin (v / self.c_y) + sin (arcsin (v / self.c_y) + arcsin (v / self.c_y))) / self.c_p| < 1 →
      Moll.inverse self u v = .ok (u * (1 / (self.c_x * cos (arcsin (v / self.c_y)))),
        arcsin ((arcsin (v / self.c_y) + arcsin (v / self.c_y) + sin (arcsin (v / self.c_y) + arcsin (v / self.c_y))) / self.c_p)) := by
    intro u v h1 h2 h3
    unfold Moll.inverse
    simp only [num_sin, num_cos, num_abs, num_pi]
    rw [asin_or_ok (h1.le.trans (by norm_num))]
    simp only [ok_bind, Gen.projmath.half_turn_ok h2.le, Except.mapError, asin_or_ok (h3.le.trans (by norm_num)), pure_ok]
    congr 2; ring
  refine .of_arcsin' (g := fun v => 1 / (self.c_x * cos (arcsin (v / self.c_y))))
    (s := fun v => (arcsin (v / self.c_y) + arcsin (v / self.c_y) + sin (arcsin (v / self.c_y) + arcsin (v / self.c_y))) / self.c_p)
    ?_ ?_ ((ht.cos.const_mul self.c_x).fun_inv (mul_ne_zero hx hc.ne') |>.congr_of_eventuallyEq (.of_forall fun _ => one_div _))
    (((ht.add ht).add (ht.add ht).sin).div_const _) h1 ?_
  · have : ContinuousAt (fun u => u / (self.c_x * cos (arcsin (y / self.c_y)))) x := by fun_prop
    filter_upwards [eventually_abs_lt this hl] with u hu
    exact key u y h hu h1
  · have c1 : ContinuousAt (fun v => v / self.c_y) y := by fun_prop
    have c2 : ContinuousAt (fun v => x / (self.c_x * cos (arcsin (v / self.c_y)))) y :=
      continuousAt_const.div (continuousAt_const.mul hcc) (mul_ne_zero hx hc.ne')
    have c3 : ContinuousAt (fun v => (arcsin (v / self.c_y) + arcsin (v / self.c_y) + sin (arcsin (v / self.c_y) + arcsin (v / self.c_y))) / self.c_p) y := by
      fun_prop
    filter_upwards [eventually_abs_lt c1 h, eventually_abs_lt c2 hl, eventually_abs_lt c3 h1] with v h1 h2 h3
    exact key x v h1 h2 h3
  · have e : √(1 - (y / self.c_y) ^ 2) = cos (arcsin (y / self.c_y)) := (cos_arcsin _).symm
    have e2 : cos (arcsin (y / self.c_y) + arcsin (y / self.c_y)) = 2 * cos (arcsin (y / self.c_y)) ^ 2 - 1 := by
      rw [← two_mul, cos_two_mul]
    simp only [Pi.add_apply, Function.comp_apply, e, e2]
    generalize cos (arcsin (y / self.c_y)) = c at hc
    field_simp; ring

/-! ## `putp4p`, `weren` -/

theorem Putp4.round_trip (self : Putp4 ℝ) (lam phi x y : ℝ) (hx : self.c_x ≠ 0) (hy : self.c_y ≠ 0) (h : |phi| ≤ π / 2)
    (ok : Putp4.forward self lam phi = .ok (x, y)) : Putp4.inverse self x y = .ok (lam, phi) := by
  have hk : (0 : ℝ) < PUTP4_SINE := by unfold PUTP4_SINE; norm_num
  have hs : |PUTP4_SINE * sin phi| < 0.9 := by
    have hs1 := abs_sin_le_one phi
    rw [abs_mul, abs_of_pos hk]
    unfold PUTP4_SINE; norm_num at hs1 ⊢; linarith
  have hs2 := abs_lt.mp hs
  norm_num at hs2
  unfold Putp4.forward at ok
  simp only [num_sin, num_cos] at ok
  rw [asin_or_ok (hs.le.trans (by norm_num))] at ok
  simp only [ok_bind, pure_ok] at ok
  cases ok
  set t := arcsin (PUTP4_SINE * sin phi) with ht
  have hst : sin t = PUTP4_SINE * sin phi := sin_arcsin (by linarith) (by linarith)
  have hct : cos t ≠ 0 := by
    refine (cos_pos_of_abs (abs_lt.mpr ⟨neg_pi_div_two_lt_arcsin.mpr (by linarith), arcsin_lt_pi_div_two.mpr (by linarith)⟩)).ne'
  have h3 : (3.0 : ℝ) = 3 := by norm_num
  have hr1 : |t / 3| < π / 2 := by
    have : |t| ≤ π / 2 := abs_le.mpr ⟨neg_pi_div_two_le_arcsin _, arcsin_le_pi_div_two _⟩
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [pi_pos]
  have hcr := (cos_pos_of_abs hr1).ne'
  unfold Putp4.inverse
  simp only [num_sin, num_cos, h3]
  rw [mul_div_cancel_left₀ _ hy, asin_or_ok ((abs_sin_le_one _).trans (by norm_num)), arcsin_sin_abs hr1.le]
  simp only [ok_bind, div_mul_cancel₀ t (three_ne_zero' ℝ), hst, mul_div_cancel_left₀ _ hk.ne']
  rw [asin_or_ok ((abs_sin_le_one _).trans (by norm_num)), arcsin_sin_abs h]
  simp only [ok_bind, pure_ok]
  congr 2; field_simp

/-! ## `mbtfpp` -/

theorem clamp_asin_ok {v tol : ℝ} (h : |v| ≤ 1) (ht : 1 ≤ tol) : clamp_asin v tol = .ok (arcsin v) := by
  unfold clamp_asin
  simp only [num_abs, lit0, lit1, fracPi2_real, num_asin]
  split
  · next h1 =>
    rw [ite_eq_right (not_lt.mpr (h.trans ht))]
    have h2 : |v| = 1 := le_antisymm h h1
    rcases eq_or_eq_neg_of_abs_eq h2 with rfl | rfl
    · rw [ite_eq_right (by norm_num), arcsin_one]
    · rw [ite_eq_left (by norm_num), arcsin_neg_one]
  · rfl

theorem Mbtfpp.round_trip (self : Mbtfpp) (lam phi x y : ℝ) (h : |phi| ≤ π / 2)
    (ok : Mbtfpp.forward self lam phi = .ok (x, y)) : Mbtfpp.inverse self x y = .ok (lam, phi) := by
  cases ok
  have hs1 := abs_sin_le_one phi
  have hs : |0.95257934441568037152 * sin phi| < 1 := by
    rw [abs_mul]; norm_num [abs_of_pos] at hs1 ⊢; linarith
  have hs' := abs_lt.mp hs
  unfold Mbtfpp.inverse
  simp only [num_sin, num_cos, num_asin, lit1, lit2, lit3]
  set t := arcsin (0.95257934441568037152 * sin phi) with ht
  have ht1 : -(π / 2) < t := neg_pi_div_two_lt_arcsin.mpr hs'.1
  have ht2 : t < π / 2 := arcsin_lt_pi_div_two.mpr hs'.2
  have hpi := pi_pos
  rw [mul_div_cancel_left₀ _ (by norm_num), clamp_asin_ok (abs_sin_le_one _) (by norm_num),
    arcsin_sin (by linarith) (by linarith)]
  simp only [ok_bind]
  rw [div_mul_cancel₀ _ (by norm_num), ht, sin_arcsin hs'.1.le hs'.2.le, ← ht, mul_div_cancel_left₀ _ (by norm_num),
    clamp_asin_ok hs1 (by norm_num), arcsin_sin_abs h]
  simp only [ok_bind, pure_ok]
  have hc : 1 / 2 < cos (2 / 3 * t) := by
    rw [← cos_pi_div_three, ← cos_abs (2 / 3 * t)]
    apply cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
    rw [abs_lt]; constructor <;> linarith
  have : 0 < 2 * cos (2 / 3 * t) - 1 := by linarith
  generalize 2 * cos (2 / 3 * t) - 1 = c at this
  congr 2; field_simp

/-! ## `putp6`, `putp6p` -/

noncomputable def putp6G (a t : ℝ) : ℝ := (a - √(1 + t * t)) * t - log (t + √(1 + t * t))

theorem putp6_root (t : ℝ) : 0 < √(1 + t * t) ∧ √(1 + t * t) * √(1 + t * t) = 1 + t * t ∧ 0 < t + √(1 + t * t) := by
  have h0 : 0 < 1 + t * t := by nlinarith [mul_self_nonneg t]
  have h1 := sqrt_pos.mpr h0
  have h2 := mul_self_sqrt h0.le
  refine ⟨h1, h2, ?_⟩
  by_contra h
  nlinarith [mul_self_nonneg (t + √(1 + t * t))]

theorem hasDerivAt_root (t : ℝ) : HasDerivAt (fun t : ℝ => √(1 + t * t)) (t / √(1 + t * t)) t := by
  have h0 : (1 + t * t) ≠ 0 := by nlinarith [mul_self_nonneg t]
  have h1 := (putp6_root t).1
  refine ((((hasDerivAt_id t).mul (hasDerivAt_id t)).const_add 1).sqrt h0).congr_deriv ?_
  simp only [Pi.mul_apply, id]; field_simp; ring

theorem putp6_deriv (a t : ℝ) : HasDerivAt (putp6G a) (a - 2 * √(1 + t * t)) t := by
  obtain ⟨h1, h2, h3⟩ := putp6_root t
  have hr := hasDerivAt_root t
  refine (((hr.const_sub a).mul (hasDerivAt_id t)).sub (((hasDerivAt_id t).add hr).log h3.ne')).congr_deriv ?_
  have e : (1 + t / √(1 + t * t)) / (t + √(1 + t * t)) = 1 / √(1 + t * t) := by
    rw [div_eq_div_iff h3.ne' h1.ne']; field_simp; ring
  simp only [id, Pi.add_apply] at e ⊢
  rw [e]
  generalize √(1 + t * t) = r at *
  field_simp; nlinarith

theorem root_lipschitz (a b : ℝ) : |√(1 + a * a) - √(1 + b * b)| ≤ |a - b| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) (f := fun t : ℝ => √(1 + t * t)) (s := Set.univ)
    (fun x _ => (hasDerivAt_root x).hasDerivWithinAt) (fun x _ => ?_) (Set.mem_univ b) (Set.mem_univ a)
  · simpa [Real.norm_eq_abs] using this
  · obtain ⟨h1, h2, -⟩ := putp6_root x
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h1, div_le_one h1]
    apply abs_le_of_sq_le_sq _ h1.le; nlinarith

/-- The forward answers its flat pole when it does not settle; else the inverse gives the longitude back exactly
and the latitude within `3e-7`. -/
theorem Putp6.round_trip (self : Putp6 ℝ) (lam phi x y : ℝ) (hx : self.c_x ≠ 0) (hy : self.c_y ≠ 0) (hb : 2 ≤ self.b)
    (h : |phi| ≤ π / 2) (ok : Putp6.forward self lam phi = .ok (x, y)) :
    |y / self.c_y| = PUTP6_POLE ∨ self.a = 2 * √(1 + y / self.c_y * (y / self.c_y)) ∨
      self.d = √(1 + y / self.c_y * (y / self.c_y)) ∨
      ∃ phi', Putp6.inverse self x y = .ok (lam, phi') ∧ |phi' - phi| ≤ 3e-7 ∧
        (|sin phi| ≤ 0.865 → |phi' - phi| ≤ 2.0e-14) := by
  unfold Putp6.forward at ok
  simp only [num_sin, num_abs, num_sqrt, num_ln, pure_ok, lit0, lit1, lit2] at ok
  obtain ⟨r, hr, -, hz⟩ := guard_loop (ε := Gen.engine.TransformError)
    (fun z => (putp6G self.a z - self.b * sin phi) / (self.a - 2 * √(1 + z * z))) (tol := 1.0e-10)
    (n := 10) (z0 := phi * 1.10265779) (fun a s => rfl) (by norm_num) (by norm_num) (I := Set.univ) trivial (fun _ _ => trivial)
  unfold putp6G at hr
  rw [hr] at ok
  simp only [ok_bind] at ok
  split at ok
  · left
    cases ok
    rw [mul_div_cancel_left₀ _ hy]
    have : (0 : ℝ) ≤ PUTP6_POLE := by unfold PUTP6_POLE; norm_num
    split
    · rw [abs_neg, abs_of_nonneg this]
    · rw [abs_of_nonneg this]
  · next h0 =>
    right
    obtain ⟨z, -, e, hz⟩ := hz h0
    cases ok
    rw [mul_div_cancel_left₀ _ hy]
    by_cases hs0 : self.a - 2 * √(1 + z * z) = 0
    · left; rw [hs0, div_zero, sub_zero] at e; rw [e]; linarith
    right
    by_cases hd0 : self.d - √(1 + r.1 * r.1) = 0
    · left; linarith
    right
    have hq := newton_quad (putp6_deriv self.a) (K := 2) (fun a b => by
      rw [show self.a - 2 * √(1 + a * a) - (self.a - 2 * √(1 + b * b)) = -(2 * (√(1 + a * a) - √(1 + b * b))) by ring,
        abs_neg, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (root_lipschitz a b) (by norm_num)) (z := z) (p := self.b * sin phi) hs0
    rw [← e] at hq
    have hb0 : 0 < self.b := by linarith
    have hd : |putp6G self.a r.1 / self.b - sin phi| ≤ 1.0e-14 := by
      have : putp6G self.a r.1 / self.b - sin phi = (putp6G self.a r.1 - self.b * sin phi) / self.b := by field_simp
      rw [this, abs_div, abs_of_pos hb0]
      refine (div_le_self (abs_nonneg _) (by linarith)).trans (hq.trans ?_)
      rw [← sq_abs]
      calc _ ≤ 2 * (1.0e-10 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz.le 2) (by norm_num)
        _ ≤ _ := by norm_num
    have hv : |putp6G self.a r.1 / self.b| ≤ 1.00000000000001 := by
      have := abs_add_le (putp6G self.a r.1 / self.b - sin phi) (sin phi)
      rw [sub_add_cancel] at this
      have := abs_sin_le_one phi
      norm_num at hd ⊢; linarith
    refine ⟨_, ?_, lat_of_sin h hd⟩
    unfold Putp6.inverse
    simp only [num_sqrt, num_ln, lit1]
    rw [mul_div_cancel_left₀ _ hy]
    unfold putp6G at hv ⊢
    rw [asin_or_ok hv]
    simp only [ok_bind, pure_ok]
    generalize self.d - √(1 + r.1 * r.1) = w at hd0
    congr 2; field_simp

theorem Gins8.odd (self : Gins8) (lam phi x y : ℝ) (h : Gins8.forward self lam phi = .ok (x, y)) :
    Gins8.forward self (-lam) (-phi) = .ok (-x, -y) := by
  unfold Gins8.forward at *
  simp only [pure_ok, lit1, Except.ok.injEq, Prod.mk.injEq] at h ⊢
  obtain ⟨rfl, rfl⟩ := h
  constructor <;> ring

/-- `bacon`, `apian`, and the inner hemisphere of `ortel`: a meridian east of the centre is an arc of the circle of
radius `f = (HLFPI2 / lam + lam) / 2` centred on the equator. -/
theorem Bacon.meridian_circle (self : Bacon) (lam phi x y : ℝ) (h0 : 1.0e-10 ≤ lam) (h1 : self.ortl = false ∨ lam < π / 2)
    (ok : Bacon.forward self lam phi = .ok (x, y))
    (hy : y ^ 2 ≤ (1 / 2 * (2.46740110027233965467 / lam + lam)) ^ 2) :
    (x - (lam - 1 / 2 * (2.46740110027233965467 / lam + lam))) ^ 2 + y ^ 2 =
      (1 / 2 * (2.46740110027233965467 / lam + lam)) ^ 2 := by
  have hl : 0 < lam := lt_of_lt_of_le (by norm_num) h0
  unfold Bacon.forward at ok
  simp only [num_abs, abs_of_pos hl, num_sqrt, fracPi2_real, lit0, litHalf, pure_ok] at ok
  rw [ite_eq_right (not_lt.mpr hl.le), ite_eq_left h0, ite_eq_right] at ok
  · cases ok
    rw [add_sub_cancel_left, ← sq, ← sq, sq_sqrt (by linarith)]; ring
  · rintro ⟨h2, h3⟩
    rcases h1 with h | h
    · rw [h] at h2; cases h2
    · linarith

/-- Up to the latitude where the two halves of `goode` meet. -/
theorem Goode.round_trip_low (self : Goode ℝ) (cx cy lam phi x y : ℝ) (hs : self.sinu = ⟨.Sphere 0 1 cx cy⟩) (hx : cx ≠ 0)
    (hy : cy = 1) (h : |phi| ≤ 0.71093078197902358062) (ok : Goode.forward self lam phi = .ok (x, y)) :
    Goode.inverse self x y = .ok (lam, phi) := by
  have hl : |phi| < π / 2 := by have := pi_gt_three; norm_num at h; linarith
  unfold Goode.forward GOODE_LIM at ok
  simp only [num_abs] at ok
  rw [ite_eq_left h, hs] at ok
  have hr := GnSinu.sinusoidal_round_trip cx cy lam phi x y hx (by rw [hy]; norm_num) hl ok
  have hy2 : y = phi := by
    unfold GnSinu.forward at ok
    simp only [num_eq, lit0, lit1, not_true_eq_false, ite_true, ite_false, num_cos, pure_ok, zero_add, hy, one_mul] at ok
    cases ok; rfl
  unfold Goode.inverse GOODE_LIM
  simp only [num_abs]
  rw [hy2] at hr ⊢
  rw [ite_eq_left h, hs, hr]

/-! ## Areas, by the inverse -/

theorem Mbtfpq.area (self : Mbtfpq) (x y : ℝ) (h : |0.53340209679417701685 * y| < 1)
    (h1 : |0.58578643762690495119 * (0.53340209679417701685 * y + sin (2 * arcsin (0.53340209679417701685 * y)))| < 1)
    (h2 : cos (arcsin (0.53340209679417701685 * y)) + 2 * cos (2 * arcsin (0.53340209679417701685 * y)) ≠ 0) :
    ∃ k, InvAreaScale (Mbtfpq.inverse self) x y k ∧ |k - 1| ≤ 1e-18 := by
  refine ⟨3.20041258076506210122 * 0.58578643762690495119 * 0.53340209679417701685, ?_, by norm_num [abs_le]⟩
  have h' := abs_lt.mp h
  have hc : 0 < cos (arcsin (0.53340209679417701685 * y)) := cos_pos_of_mem_Ioo
    ⟨neg_pi_div_two_lt_arcsin.mpr h'.1, arcsin_lt_pi_div_two.mpr h'.2⟩
  have hdy : HasDerivAt (fun v : ℝ => 0.53340209679417701685 * v) 0.53340209679417701685 y := by
    simpa using (hasDerivAt_id y).const_mul (0.53340209679417701685 : ℝ)
  have ht := (hasDerivAt_arcsin h'.1.ne' h'.2.ne).comp y hdy
  have ht2 := ht.const_mul (2 : ℝ)
  have hne : 1 + 2 * cos (2 * arcsin (0.53340209679417701685 * y)) / cos (arcsin (0.53340209679417701685 * y)) ≠ 0 := by
    intro h3; apply h2; field_simp at h3; linarith
  refine .of_arcsin (g := fun v => 3.20041258076506210122 / (1 + 2 * cos (2 * arcsin (0.53340209679417701685 * v)) / cos (arcsin (0.53340209679417701685 * v))))
    (s := fun v => 0.58578643762690495119 * (0.53340209679417701685 * v + sin (2 * arcsin (0.53340209679417701685 * v)))) (fun u => ?_)
    ((hasDerivAt_const y _).div (((ht2.cos.const_mul 2).div ht.cos hc.ne').const_add 1) hne)
    ((hdy.add ht2.sin).const_mul _) h1 ?_
  · have c1 : ContinuousAt (fun v : ℝ => 0.53340209679417701685 * v) y := by fun_prop
    have c2 : ContinuousAt (fun v : ℝ => 0.58578643762690495119 * (0.53340209679417701685 * v + sin (2 * arcsin (0.53340209679417701685 * v)))) y := by fun_prop
    filter_upwards [eventually_abs_lt c1 h, eventually_abs_lt c2 h1] with v h3 h4
    unfold Mbtfpq.inverse
    simp only [num_abs, num_sin, num_cos, num_asin, lit1, lit2, litHalf, pure_ok]
    rw [ite_eq_right (not_lt.mpr h3.le), show 1 / 2 * (2 * arcsin (0.53340209679417701685 * v)) = arcsin (0.53340209679417701685 * v) by ring,
      ite_eq_right (not_lt.mpr h4.le)]
    congr 2; ring
  · have e : √(1 - (0.53340209679417701685 * y) ^ 2) = cos (arcsin (0.53340209679417701685 * y)) := (cos_arcsin _).symm
    rw [e]
    simp only [Function.comp_apply]
    generalize cos (arcsin (0.53340209679417701685 * y)) = c at *
    generalize cos (2 * arcsin (0.53340209679417701685 * y)) = c2 at *
    have : 1 + 2 * c2 / c = (c + 2 * c2) / c := by field_simp
    rw [this]; field_simp

theorem MbtFps.area (self : MbtFps) (x y : ℝ) (h : |y / 1.44492| < 1)
    (h1 : |(0.45503 * sin (arcsin (y / 1.44492)) + sin (1.36509 * arcsin (y / 1.44492))) / 1.41546| < 1)
    (h2 : cos (arcsin (y / 1.44492)) + 3 * cos (1.36509 * arcsin (y / 1.44492)) ≠ 0) :
    ∃ k, InvAreaScale (MbtFps.inverse self) x y k ∧ |k - 1| ≤ 2e-5 := by
  refine ⟨0.45503 / (1.41546 * 0.22248 * 1.44492), ?_, by norm_num [abs_le]⟩
  have h' := abs_lt.mp h
  have hc : 0 < cos (arcsin (y / 1.44492)) := cos_pos_of_mem_Ioo
    ⟨neg_pi_div_two_lt_arcsin.mpr h'.1, arcsin_lt_pi_div_two.mpr h'.2⟩
  have hdy : HasDerivAt (fun v : ℝ => v / 1.44492) (1 / 1.44492) y := (hasDerivAt_id y).div_const _
  have ht := (hasDerivAt_arcsin h'.1.ne' h'.2.ne).comp y hdy
  have ht2 := ht.const_mul (1.36509 : ℝ)
  have hne : 0.22248 * (1 + 3 * cos (1.36509 * arcsin (y / 1.44492)) / cos (arcsin (y / 1.44492))) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    intro h3; apply h2; field_simp at h3; linarith
  refine .of_arcsin (g := fun v => 1 / (0.22248 * (1 + 3 * cos (1.36509 * arcsin (v / 1.44492)) / cos (arcsin (v / 1.44492)))))
    (s := fun v => (0.45503 * sin (arcsin (v / 1.44492)) + sin (1.36509 * arcsin (v / 1.44492))) / 1.41546) (fun u => ?_)
    ((hasDerivAt_const y (1 : ℝ)).div ((((ht2.cos.const_mul 3).div ht.cos hc.ne').const_add 1).const_mul _) hne)
    (((ht.sin.const_mul 0.45503).add ht2.sin).div_const _) h1 ?_
  · have c1 : ContinuousAt (fun v : ℝ => v / 1.44492) y := by fun_prop
    have c2 : ContinuousAt (fun v : ℝ => (0.45503 * sin (arcsin (v / 1.44492)) + sin (1.36509 * arcsin (v / 1.44492))) / 1.41546) y := by fun_prop
    filter_upwards [eventually_abs_lt c1 h, eventually_abs_lt c2 h1] with v h3 h4
    unfold MbtFps.inverse
    simp only [num_sin, num_cos, lit1, lit3, pure_ok]
    rw [asin_or_ok (h3.le.trans (by norm_num))]
    simp only [ok_bind]
    rw [asin_or_ok (h4.le.trans (by norm_num))]
    simp only [ok_bind]
    congr 2; ring
  · have e : √(1 - (y / 1.44492) ^ 2) = cos (arcsin (y / 1.44492)) := (cos_arcsin _).symm
    simp only [Function.comp_apply, e]
    generalize cos (arcsin (y / 1.44492)) = c at *
    generalize cos (1.36509 * arcsin (y / 1.44492)) = c2 at *
    have e1 : 1 + 3 * c2 / c = (c + 3 * c2) / c := by field_simp
    have e2 : (0.45503 * (c * (1 / c * (1 / 1.44492))) + c2 * (1.36509 * (1 / c * (1 / 1.44492)))) / 1.41546 =
      0.45503 * (c + 3 * c2) / (c * 1.44492 * 1.41546) := by field_simp; norm_num; ring
    rw [e1, e2]
    field_simp

/-- North of the equator; `hatano` is not symmetric, its southern constants are others. -/
theorem Hatano.area_north (self : Hatano) (x y : ℝ) (hy : 0 < y) (h : |y * 0.56863737426006061674| < 1)
    (h1 : |(arcsin (y * 0.56863737426006061674) + arcsin (y * 0.56863737426006061674) +
      sin (arcsin (y * 0.56863737426006061674) + arcsin (y * 0.56863737426006061674))) * 0.37369906014686373063| < 1) :
    ∃ k, InvAreaScale (Hatano.inverse self) x y k ∧ |k - 1| ≤ 4e-6 := by
  refine ⟨1.17647058823529411764 * 0.37369906014686373063 * 4 * 0.56863737426006061674, ?_, by norm_num [abs_le]⟩
  have h' := abs_lt.mp h
  have hc : 0 < cos (arcsin (y * 0.56863737426006061674)) := cos_pos_of_mem_Ioo
    ⟨neg_pi_div_two_lt_arcsin.mpr h'.1, arcsin_lt_pi_div_two.mpr h'.2⟩
  have hdy : HasDerivAt (fun v : ℝ => v * 0.56863737426006061674) 0.56863737426006061674 y := by
    simpa using (hasDerivAt_id y).mul_const (0.56863737426006061674 : ℝ)
  have ht := (hasDerivAt_arcsin h'.1.ne' h'.2.ne).comp y hdy
  refine .of_arcsin (g := fun v => 1.17647058823529411764 / cos (arcsin (v * 0.56863737426006061674)))
    (s := fun v => (arcsin (v * 0.56863737426006061674) + arcsin (v * 0.56863737426006061674) +
      sin (arcsin (v * 0.56863737426006061674) + arcsin (v * 0.56863737426006061674))) * 0.37369906014686373063) (fun u => ?_)
    ((hasDerivAt_const y _).div ht.cos hc.ne') (((ht.add ht).add (ht.add ht).sin).mul_const _) h1 ?_
  · have c1 : ContinuousAt (fun v : ℝ => v * 0.56863737426006061674) y := by fun_prop
    have c2 : ContinuousAt (fun v : ℝ => (arcsin (v * 0.56863737426006061674) + arcsin (v * 0.56863737426006061674) +
      sin (arcsin (v * 0.56863737426006061674) + arcsin (v * 0.56863737426006061674))) * 0.37369906014686373063) y := by fun_prop
    filter_upwards [eventually_abs_lt c1 h, eventually_abs_lt c2 h1, lt_mem_nhds hy] with v h3 h4 h5
    unfold Hatano.inverse
    simp only [num_abs, num_sin, num_cos, num_asin, lit0, lit1, pure_ok, not_lt.mpr h5.le, ite_false, not_lt.mpr h3.le, not_lt.mpr h4.le]
    congr 2; ring
  · have e : √(1 - (y * 0.56863737426006061674) ^ 2) = cos (arcsin (y * 0.56863737426006061674)) := (cos_arcsin _).symm
    have e2 : cos (arcsin (y * 0.56863737426006061674) + arcsin (y * 0.56863737426006061674)) =
        2 * cos (arcsin (y * 0.56863737426006061674)) ^ 2 - 1 := by rw [← two_mul, cos_two_mul]
    simp only [Pi.add_apply, Function.comp_apply, e, e2]
    generalize cos (arcsin (y * 0.56863737426006061674)) = c at *
    field_simp; ring

end ProjModel.Gen.projections.sphere2

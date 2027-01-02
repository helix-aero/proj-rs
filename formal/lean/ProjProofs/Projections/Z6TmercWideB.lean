import ProjProofs.Core.ChainUtm
import ProjProofs.Core.EngineSphereTmerc
import ProjProofs.Projections.FullM
import ProjProofs.Projections.Z6Kernel
import ProjProofs.Projections.Z6TmercWide

/-! # The exact kernel of `tmerc` far from the central meridian: forward then inverse, with an error explicit in the point,
then the whole `tmerc`, `etmerc` and `utm` steps for every longitude -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.TmercWide

open Real LemmasB ProjModel.Gen ProjModel.Gen.projmath ProjModel.Gen.tmerc TmercOff

private theorem gentle_small {f : Array ℝ} (h : Gentle f) :
    ∑ k ∈ Finset.range 6, |Rs.idx f k| ≤ 1 / 40 ∧ ∀ x : ℝ, |auxlat_convert x f - x| ≤ 1 / 40 := by
  have s : ∑ j ∈ Finset.range 6, |f.getD j default| ≤ 1 / 40 := by
    have := h.2
    rw [h.1] at this
    have le : ∑ j ∈ Finset.range 6, 2 * |f.getD j default| ≤
        ∑ j ∈ Finset.range 6, 2 * ((j : ℝ) + 1) * |f.getD j default| := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    rw [← Finset.mul_sum] at le
    linarith
  constructor
  · simpa only [Rs.idx, Int.toNat_natCast] using s
  · intro x
    rw [auxlat_eq x f h.fuel, add_sub_cancel_left, h.1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun j _ => ?_) s)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

private theorem series_shift (u : Array ℝ) (hu : ∑ k ∈ Finset.range 6, |Rs.idx u k| ≤ 1 / 40) (w : ℂ) (e : ℝ)
    (hw : |w.im| ≤ 1 / 6) (he : |e| ≤ 1 / 10000000000000000000) :
    ‖series u (w + e * Complex.I) - series u w‖ ≤ 1 / 1000000000000000000 := by
  have c2 : Real.cosh 2 ≤ 8 := by
    refine (Real.cosh_le_exp_half_sq _).trans ?_
    rw [show (2 : ℝ) ^ 2 / 2 = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have term : ∀ k ∈ Finset.range 6, ‖((Rs.idx u k : ℝ) : ℂ) * Complex.sin (2 * (k + 1) * (w + e * Complex.I)) -
      ((Rs.idx u k : ℝ) : ℂ) * Complex.sin (2 * (k + 1) * w)‖ ≤ |Rs.idx u k| * (1 / 25000000000000000) := by
    intro k hk
    have k5 : ((k : ℝ) + 1) ≤ 6 := by
      have : k + 1 ≤ 6 := Finset.mem_range.mp hk
      exact_mod_cast this
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    obtain ⟨a, ha⟩ : ∃ a : ℂ, a = 2 * (k + 1) * w := ⟨_, rfl⟩
    obtain ⟨h, hh⟩ : ∃ h : ℂ, h = 2 * (k + 1) * (e * Complex.I) := ⟨_, rfl⟩
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show 2 * ((k : ℂ) + 1) * (w + e * Complex.I) = a + h by rw [ha, hh]; ring, ← ha]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have ai : |a.im| ≤ 2 := by
      have : a.im = 2 * ((k : ℝ) + 1) * w.im := by rw [ha]; simp
      rw [this, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1))]
      nlinarith [abs_nonneg w.im]
    have nh : ‖h‖ ≤ 12 / 10000000000000000000 := by
      rw [hh, show 2 * ((k : ℂ) + 1) * (e * Complex.I) = ((2 * (k + 1) * e : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1))]
      nlinarith [abs_nonneg e]
    have r := z6_exp_rem h 1 h 2 (by norm_num; linarith [norm_nonneg h]) (by simp [Finset.sum_range_succ])
      (by simp [Finset.sum_range_succ]; try ring)
    have h2 : ‖h‖ ^ 2 ≤ ‖h‖ := by nlinarith [norm_nonneg h]
    have c1 : ‖Complex.cos h - 1‖ ≤ ‖h‖ := by
      have := r.1; norm_num [Nat.factorial] at this; linarith
    have s1 : ‖Complex.sin h‖ ≤ 2 * ‖h‖ := by
      have := r.2; norm_num [Nat.factorial] at this
      have t := norm_sub_norm_le (Complex.sin h) h
      linarith
    have st := z6_strip a 2 ai
    have e' : Complex.sin (a + h) - Complex.sin a =
        Complex.sin a * (Complex.cos h - 1) + Complex.cos a * Complex.sin h := by rw [Complex.sin_add]; ring
    rw [e']
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have m1 := mul_le_mul (st.1.trans c2) (c1.trans nh) (norm_nonneg _) (by norm_num)
    have m2 := mul_le_mul (st.2.trans c2) (s1.trans (mul_le_mul_of_nonneg_left nh two_pos.le)) (norm_nonneg _)
      (by norm_num)
    linarith
  unfold series
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum term).trans ?_)
  rw [← Finset.sum_mul]
  linarith

private theorem arg_close (p q : ℂ) (hp : p ≠ 0) (ha : |Complex.arg p| ≤ 2) (e : ℝ) (h : ‖q - p‖ ≤ e * ‖p‖)
    (he : e ≤ 1 / 1000) : |Complex.arg q - Complex.arg p| ≤ 1001 / 1000 * e := by
  have np : 0 < ‖p‖ := norm_pos_iff.mpr hp
  obtain ⟨w, hw⟩ : ∃ w, w = (q - p) / p := ⟨_, rfl⟩
  have nw : ‖w‖ ≤ e := by rw [hw, norm_div, div_le_iff₀ np]; exact h
  have w1 : ‖w‖ ≤ 1 / 1000 := nw.trans he
  have q' : q = p * (1 + w) := by rw [hw]; field_simp; ring
  have w0 : (1 : ℂ) + w ≠ 0 := by
    intro h0
    have : ‖w‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    linarith
  have l := Complex.norm_log_one_add_le (z := w) (by linarith)
  have i : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have l2 : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ 1 / 1000 * ‖w‖ := by
    have h1 : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ ≤ ‖w‖ ^ 2 * 2 := mul_le_mul_of_nonneg_left i (sq_nonneg _)
    nlinarith [norm_nonneg w]
  have aw : |Complex.arg (1 + w)| ≤ 1001 / 1000 * e := by
    rw [← Complex.log_im]
    exact (Complex.abs_im_le_norm _).trans (l.trans (by linarith))
  have s : Complex.arg p + Complex.arg (1 + w) ∈ Set.Ioc (-π) π := by
    have a := abs_le.mp ha
    have b := abs_le.mp aw
    have := Real.pi_gt_three
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  rw [q', Complex.arg_mul hp w0 s, add_sub_cancel_left]
  exact aw

private theorem sinh_move (a d : ℝ) (hd : |d| ≤ 1 / 1000) :
    |Real.sinh (a + d) - Real.sinh a| ≤ Real.cosh a * (1001 / 1000) * |d| := by
  have s : |Real.sinh a| ≤ Real.cosh a := by
    rw [Real.abs_sinh]; exact (Real.sinh_lt_cosh _).le.trans_eq (Real.cosh_abs a)
  have c1 : 0 ≤ Real.cosh d - 1 := by linarith [Real.one_le_cosh d]
  have e : Real.cosh d + |Real.sinh d| = Real.exp |d| := by rw [Real.abs_sinh, ← Real.cosh_abs d, Real.cosh_add_sinh]
  have x := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := |d|) (by rw [abs_abs]; linarith))).2
  have x2 : |d| ^ 2 ≤ 1 / 1000 * |d| := by nlinarith [abs_nonneg d]
  have cp := (Real.cosh_pos a).le
  rw [Real.sinh_add, show Real.sinh a * Real.cosh d + Real.cosh a * Real.sinh d - Real.sinh a =
    Real.sinh a * (Real.cosh d - 1) + Real.cosh a * Real.sinh d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg c1, abs_of_nonneg cp]
  have h1 := mul_le_mul_of_nonneg_right s c1
  have h2 : Real.cosh a * (Real.cosh d - 1 + |Real.sinh d|) ≤ Real.cosh a * (1001 / 1000 * |d|) :=
    mul_le_mul_of_nonneg_left (by linarith) cp
  linarith

private theorem point_move (x a : ℝ) (E : ℂ) (hE : ‖E‖ ≤ 1 / 1000) (s : ℝ) (hs : |s - Real.sinh (a + E.im)| ≤ 1 / 10000000000000000000) :
    ‖(⟨cos (x + E.re), s⟩ : ℂ) - ⟨cos x, Real.sinh a⟩‖ ≤ Real.cosh a * (1001 / 1000 * ‖E‖ + 1 / 10000000000000000000) := by
  have ca := Real.one_le_cosh a
  obtain ⟨K, hK⟩ : ∃ K, K = Real.cosh a * (1001 / 1000) := ⟨_, rfl⟩
  have K1 : 1 ≤ K := by rw [hK]; linarith
  have h1 : |cos (x + E.re) - cos x| ≤ K * |E.re| := by
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [add_sub_cancel_left]; exact le_mul_of_one_le_left (abs_nonneg _) K1
  have h2 : |Real.sinh (a + E.im) - Real.sinh a| ≤ K * |E.im| := by
    rw [hK]; exact sinh_move a _ ((Complex.abs_im_le_norm E).trans hE)
  have n : ‖(⟨cos (x + E.re) - cos x, Real.sinh (a + E.im) - Real.sinh a⟩ : ℂ)‖ ≤ K * ‖E‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk, Complex.normSq_apply]
    have q1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have q2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [mul_pow, sq_abs, sq_abs] at q1 q2
    linarith
  have e : ∀ c1 c0 b y : ℝ, (⟨c1, s⟩ : ℂ) - ⟨c0, b⟩ = ⟨c1 - c0, y - b⟩ + ((s - y : ℝ) : ℂ) * Complex.I := by
    intro c1 c0 b y
    apply Complex.ext <;> simp
  rw [e _ _ _ (Real.sinh (a + E.im))]
  refine (norm_add_le _ _).trans ?_
  have l : ‖((s - Real.sinh (a + E.im) : ℝ) : ℂ) * Complex.I‖ = |s - Real.sinh (a + E.im)| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [l]
  have : 1 / 10000000000000000000 ≤ Real.cosh a * (1 / 10000000000000000000) := by linarith
  rw [hK] at n
  linarith

private theorem weight (u V : ℝ) (h0 : 1 / 25 ≤ u) (h1 : u ≤ 1) (hV : 0 ≤ V) :
    (1 + 2 * (u ^ 2 * V)) ^ 7 ≤ u * (25 + (1 + 2 * V) ^ 7) := by
  have u0 : 0 ≤ u := by linarith
  have a : 1 + 2 * (u ^ 2 * V) ≤ (1 - u) * 1 + u * (1 + 2 * V) := by
    have : u ^ 2 * V ≤ u * V := mul_le_mul_of_nonneg_right (by nlinarith) hV
    linarith
  have c := (convexOn_pow (𝕜 := ℝ) 7).2 (x := 1) (y := 1 + 2 * V) (by simp) (by show (0 : ℝ) ≤ _; linarith) (by linarith : 0 ≤ 1 - u) u0
    (by ring)
  simp only [smul_eq_mul] at c
  refine (pow_le_pow_left₀ (by positivity) a 7).trans (c.trans ?_)
  norm_num
  linarith

private theorem asinh_error (t : ℝ) : |Gen.fmath.asinh t - arsinh t| ≤ 1 / 10000000000000000000 ∧
    (Gen.fmath.asinh t - arsinh t = 0 ∨ |t| ≤ 1 / 10) := by
  by_cases h : |t| ≤ 1 / 10
  · exact ⟨asinh_close t h, Or.inr h⟩
  · have hlim : (Gen.fmath.SCALAR_SERIES_LIMIT : ℝ) = 1 / 10 := by show (0.1 : ℝ) = 1 / 10; norm_num
    have e : Gen.fmath.asinh t - arsinh t = 0 := by
      unfold Gen.fmath.asinh
      rw [hlim]
      num_goal
      rw [if_neg (by push Not at h ⊢; exact h.le)]
      simp
    exact ⟨by rw [e]; norm_num, Or.inl e⟩

private theorem small_easting (a : ℝ) (h : |Real.sinh a| ≤ 6) : |a| ≤ 5 / 2 := by
  have s : 6 ≤ Real.sinh (5 / 2) := by
    have e5 : Real.exp (5 / 2) ^ 2 = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have b : (2.718 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
    have g : (12.1 : ℝ) ≤ Real.exp (5 / 2) := by
      refine abs_le_of_sq_le_sq' ?_ (Real.exp_pos _).le |>.2
      rw [e5]; refine le_trans ?_ b; norm_num
    have i : Real.exp (-(5 / 2)) ≤ 1 / 12.1 := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) g
    rw [Real.sinh_eq]
    norm_num at i g ⊢
    linarith
  rw [Real.abs_sinh] at h
  exact Real.sinh_le_sinh.mp (h.trans s)

/-- Where the exact kernel is proved to come back: less than a quarter turn from the central meridian, `|tan lam| ≤ 6` (80.5°, the code
refuses a little further on the equator), and `|n| (1 + 2 tan² lam) ≤ 1/20` (73.9° when `|n| = 1/500`). -/
def Z6Domain (n lam : ℝ) : Prop := |lam| < π / 2 ∧ |tan lam| ≤ 6 ∧ |n| * (1 + 2 * tan lam ^ 2) ≤ 1 / 20

/-- The bound on the longitude that comes back, in radians. -/
noncomputable def z6_lam_tol (n lam : ℝ) : ℝ := 465 * (25 * |n| ^ 7 + (|n| * (1 + 2 * tan lam ^ 2)) ^ 7) + 1 / 10000000000000000

/-- The bound on the latitude that comes back, in radians. -/
noncomputable def z6_phi_tol (n lam : ℝ) : ℝ := 975 * (|n| * (1 + 2 * tan lam ^ 2)) ^ 7 + 31600 * |n| ^ 7 + 1 / 10000000000000000

set_option maxHeartbeats 2000000 in
/-- The exact (Poder and Engsager) kernel far from the central meridian. For `|n| ≤ 1/100`, `|phi| ≤ 1.5` rad and `lam` in `Z6Domain`, the
forward answers, the inverse answers on that answer, the longitude comes back within
`465 (25 |n|⁷ + (|n| (1 + 2 tan² lam))⁷) + 1e-16` rad and the latitude within `975 (|n| (1 + 2 tan² lam))⁷ + 31600 |n|⁷ + 1e-16` rad. -/
theorem z6_exact_kernel (ell : Gen.ellipsoid.Ellipsoid ℝ) (lam0 phi0 k0 x0 y0 : ℝ) (hk : k0 ≠ 0)
    (hn : |ell.n'| ≤ 1 / 100) (lam phi : ℝ) (hl : Z6Domain ell.n' lam) (hp : |phi| ≤ 3 / 2) :
    ∃ x y lam' phi', Tmerc.fwd_unit (Tmerc.from_radians ell lam0 phi0 k0 x0 y0) lam phi = .ok (x, y) ∧
      Tmerc.inv_unit (Tmerc.from_radians ell lam0 phi0 k0 x0 y0) x y = .ok (lam', phi') ∧
      |lam' - lam| ≤ z6_lam_tol ell.n' lam ∧ |phi' - phi| ≤ z6_phi_tol ell.n' lam := by
  obtain ⟨hl1, hl6, hX⟩ := hl
  obtain ⟨self, hself⟩ : ∃ s, s = Tmerc.from_radians ell lam0 phi0 k0 x0 y0 := ⟨_, rfl⟩
  rw [← hself]
  have ecbg : self.cbg = (auxlat_coeffs ell.n' .Geographic .Conformal).getD default := by rw [hself]; rfl
  have ecgb : self.cgb = (auxlat_coeffs ell.n' .Conformal .Geographic).getD default := by rw [hself]; rfl
  have egtu : self.gtu = (auxlat_coeffs ell.n' .Conformal .Rectifying).getD default := by rw [hself]; rfl
  have eutg : self.utg = (auxlat_coeffs ell.n' .Rectifying .Conformal).getD default := by rw [hself]; rfl
  have eqn : self.qn = k0 * rectifying_radius ell.n' := by rw [hself]; rfl
  have hq : self.qn ≠ 0 := by
    have : 0 < 1 + ell.n' := by linarith [(abs_le.mp hn).1]
    rw [eqn]
    refine mul_ne_zero hk ?_
    rw [rectifying_radius_eq]; positivity
  have gb : Gentle self.cbg := ecbg ▸ gentle_phi_to_chi hn
  have gc : Gentle self.cgb := ecgb ▸ gentle_chi_to_phi hn
  have gu : Gentle self.utg := eutg ▸ gentle_mu_to_chi hn
  have hpi := Real.pi_gt_d4
  obtain ⟨β, hβ⟩ : ∃ β, β = auxlat_convert phi self.cbg := ⟨_, rfl⟩
  have bphi : |β - phi| ≤ 1 / 40 := hβ ▸ (gentle_small gb).2 phi
  have bβ : |β| ≤ 61 / 40 := by
    have := abs_add_le (β - phi) phi
    rw [sub_add_cancel] at this; linarith
  have cβ : 1 / 25 ≤ cos β := by
    have s : 1 / 25 ≤ sin (π / 2 - 61 / 40) := by
      have h1 : 0 < π / 2 - 61 / 40 := by linarith
      have h3 := Real.sin_gt_sub_cube h1
      have h4 : π / 2 - 61 / 40 ≤ 47 / 1000 := by linarith [Real.pi_lt_d4]
      have h5 : (π / 2 - 61 / 40) ^ 3 ≤ (47 / 1000) ^ 3 := pow_le_pow_left₀ h1.le h4 3
      linarith
    rw [Real.sin_pi_div_two_sub] at s
    rw [← Real.cos_abs β]
    refine s.trans (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) bβ)
  have cl : 0 < cos lam := Real.cos_pos_of_mem_Ioo (abs_lt.mp hl1)
  have c0 : 0 < cos β * cos lam := mul_pos (by linarith) cl
  obtain ⟨R, hR⟩ : ∃ R, R = √(sin β ^ 2 + (cos β * cos lam) ^ 2) := ⟨_, rfl⟩
  have Rge : cos β * cos lam ≤ R := by
    rw [hR]; exact (Real.le_sqrt c0.le (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
  have R0 : 0 < R := lt_of_lt_of_le c0 Rge
  have R1 : R ≤ 1 := by
    rw [hR, Real.sqrt_le_one, mul_pow]
    nlinarith [sin_sq_add_cos_sq β, Real.cos_sq_le_one lam, sq_nonneg (cos β)]
  have R2 : R ^ 2 = sin β ^ 2 + (cos β * cos lam) ^ 2 := by rw [hR]; exact Real.sq_sqrt (by positivity)
  have sb := sin_sq_add_cos_sq β
  have sl := sin_sq_add_cos_sq lam
  have cβ1 := Real.cos_le_one β
  have cR : cos lam ≤ R := by
    refine abs_le_of_sq_le_sq' ?_ R0.le |>.2
    rw [R2]
    nlinarith [mul_nonneg (sq_nonneg (sin β)) (sq_nonneg (sin lam))]
  obtain ⟨t, ht⟩ : ∃ t, t = sin lam * cos β * (1 / R) := ⟨_, rfl⟩
  have bt : |t| ≤ cos β * |tan lam| := by
    have : |t| = |sin lam| * cos β / R := by
      rw [ht, mul_one_div, abs_div, abs_mul, abs_of_pos R0, abs_of_pos (by linarith : 0 < cos β)]
    rw [this, Real.tan_eq_sin_div_cos, abs_div, abs_of_pos cl, mul_comm (|sin lam|), mul_div_assoc]
    gcongr
  have bt6 : |t| ≤ 6 := bt.trans ((mul_le_of_le_one_left (abs_nonneg _) cβ1).trans hl6)
  obtain ⟨a, ha⟩ : ∃ a, a = arsinh t := ⟨_, rfl⟩
  have sa : Real.sinh a = t := by rw [ha, Real.sinh_arsinh]
  have ba : |a| ≤ 5 / 2 := small_easting a (sa ▸ bt6)
  have ba1 : |t| ≤ 1 / 10 → |a| ≤ 1 / 10 := by
    intro hb
    have h := Real.self_le_sinh_iff.mpr (abs_nonneg a)
    rw [← Real.abs_sinh, sa] at h
    exact h.trans hb
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 + 2 * tan lam ^ 2 := ⟨_, rfl⟩
  obtain ⟨q7, hq7⟩ : ∃ q, q = 1 + 2 * (cos β ^ 2 * tan lam ^ 2) := ⟨_, rfl⟩
  have cq : Real.cosh (2 * a) ≤ q7 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) bt 2
    rw [mul_pow, sq_abs, sq_abs] at h1
    rw [Real.cosh_two_mul, Real.cosh_sq, sa, hq7]; linarith
  have qQ : q7 ≤ Q := by
    have : cos β ^ 2 * tan lam ^ 2 ≤ 1 * tan lam ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    rw [hq7, hQ]; linarith
  have q70 : 0 ≤ q7 := by rw [hq7]; positivity
  have wq : q7 ^ 7 ≤ cos β * (25 + Q ^ 7) := by
    rw [hq7, hQ]; exact weight _ _ cβ cβ1 (sq_nonneg _)
  rw [← hQ] at hX
  have hXq : |ell.n'| * q7 ≤ 1 / 20 := (mul_le_mul_of_nonneg_left qQ (abs_nonneg _)).trans hX
  obtain ⟨cn, hcn⟩ : ∃ c, c = Complex.arg ⟨cos β * cos lam, sin β⟩ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (cn : ℂ) + a * Complex.I := ⟨_, rfl⟩
  have zi : z.im = a := by rw [hz]; simp
  have zr : z.re = cn := by rw [hz]; simp
  have sc := z6_series_cancel hn z (by rw [zi]; exact cq) hXq self.gtu self.utg egtu eutg
  obtain ⟨d, hd⟩ : ∃ d, d = clenshaw_complex self.gtu (sin (2 * cn)) (cos (2 * cn)) (Real.sinh (2 * a))
      (Real.cosh (2 * a)) := ⟨_, rfl⟩
  have dS : (d.1 : ℂ) + d.2 * Complex.I = series self.gtu z := by
    rw [hd, clenshaw_complex_eq, hz]; rfl
  have d1 : d.1 = (series self.gtu z).re := by rw [← dS]; simp
  have d2 : d.2 = (series self.gtu z).im := by rw [← dS]; simp
  have bd2 : |d.2| ≤ 11 / 400 := by rw [d2]; exact (Complex.abs_im_le_norm _).trans (sc.2.trans (by linarith))
  obtain ⟨e1, he1⟩ : ∃ e, e = Gen.fmath.asinh t - a := ⟨_, rfl⟩
  have be1 : |e1| ≤ 1 / 10000000000000000000 := by rw [he1, ha]; exact (asinh_error t).1
  obtain ⟨b, hb⟩ : ∃ b, b = Gen.fmath.asinh t + d.2 := ⟨_, rfl⟩
  have bb : |b| ≤ 2.6 := by
    have e : b = a + e1 + d.2 := by rw [hb, he1]; ring
    have h1 := abs_add_le (a + e1) d.2
    have h2 := abs_add_le a e1
    rw [e]; norm_num; linarith
  have lim : |b| ≤ CE_LIMIT := by
    show |b| ≤ (2.623395162778 : ℝ)
    exact bb.trans (by norm_num)
  have fw := Tmerc.forward_eq self lam phi β cn t hβ hcn (by rw [ht, hR]) (hR ▸ R0) d (by rw [hd, ha])
  rw [← hb, ite_eq_left lim] at fw
  obtain ⟨u, hu⟩ : ∃ u, u = clenshaw_complex self.utg (sin (2 * (cn + d.1))) (cos (2 * (cn + d.1))) (Real.sinh (2 * b))
      (Real.cosh (2 * b)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = z + series self.gtu z := ⟨_, rfl⟩
  have wb : ((cn + d.1 : ℝ) : ℂ) + b * Complex.I = w + e1 * Complex.I := by
    rw [hw, ← dS, hz, hb, he1]; push_cast; ring
  have uS : (u.1 : ℂ) + u.2 * Complex.I = series self.utg (w + e1 * Complex.I) := by
    rw [hu, clenshaw_complex_eq, ← wb]; rfl
  have shift : ‖series self.utg (w + e1 * Complex.I) - series self.utg w‖ ≤ 1 / 1000000000000000000 := by
    have ae := (asinh_error t).2
    rw [← ha, ← he1] at ae
    rcases ae with h | h
    · rw [h]; simp
    · have wi : |w.im| ≤ 1 / 6 := by
        have : w.im = a + d.2 := by rw [hw, Complex.add_im, zi, d2]
        rw [this]; exact (abs_add_le _ _).trans (by linarith [ba1 h])
      exact series_shift self.utg (gentle_small gu).1 w e1 wi be1
  obtain ⟨E, hE⟩ : ∃ E : ℂ, E = (w + e1 * Complex.I) + series self.utg (w + e1 * Complex.I) - z := ⟨_, rfl⟩
  have bE : ‖E‖ ≤ 460 * (|ell.n'| * q7) ^ 7 + 2 / 1000000000000000000 := by
    have split : E = (series self.gtu z + series self.utg w) + e1 * Complex.I +
        (series self.utg (w + e1 * Complex.I) - series self.utg w) := by rw [hE, hw]; ring
    have h1 := sc.1
    rw [← hw] at h1
    have h2 : ‖(e1 : ℂ) * Complex.I‖ = |e1| := by simp
    rw [split]
    refine norm_add₃_le.trans ?_
    rw [h2]
    linarith
  obtain ⟨cn2, hc2⟩ : ∃ c, c = cn + d.1 + u.1 := ⟨_, rfl⟩
  obtain ⟨ce2, hs2⟩ : ∃ c, c = b + u.2 := ⟨_, rfl⟩
  have Ev : E = ((cn2 - cn : ℝ) : ℂ) + ((ce2 - a : ℝ) : ℂ) * Complex.I := by
    rw [hE, ← uS, ← wb, hz, hc2, hs2]; push_cast; ring
  have er : E.re = cn2 - cn := by rw [Ev]; simp
  have ei : E.im = ce2 - a := by rw [Ev]; simp
  have E3 : ‖E‖ ≤ 1 / 1000000 := by
    have := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) q70) hXq 7
    norm_num at this
    linarith
  obtain ⟨s, hs⟩ : ∃ s, s = Gen.fmath.sinh ce2 := ⟨_, rfl⟩
  have pm := point_move cn a E (by linarith) s (by rw [ei, add_sub_cancel, hs]; exact sinh_close ce2)
  rw [er, add_sub_cancel] at pm
  have bsn : |sin cn2 - sin cn| ≤ ‖E‖ := (Real.abs_sin_sub_sin_le _ _).trans (er ▸ Complex.abs_re_le_norm E)
  have hz0 : (⟨cos β * cos lam, sin β⟩ : ℂ) ≠ 0 := fun h => c0.ne' (congrArg Complex.re h)
  have hnorm : ‖(⟨cos β * cos lam, sin β⟩ : ℂ)‖ = R := by
    rw [Complex.norm_def, Complex.normSq_mk, hR]; congr 1; ring
  have sn : sin cn = sin β / R := by rw [hcn, Complex.sin_arg, hnorm]
  have cs : cos cn = cos β * cos lam / R := by rw [hcn, Complex.cos_arg hz0, hnorm]
  have sh : Real.sinh a = cos β * sin lam / R := by rw [ha, Real.sinh_arsinh, ht]; ring
  have iR0 : 0 < 1 / R := by positivity
  have iR : 1 ≤ 1 / R := by rw [le_div_iff₀ R0]; linarith
  have ch : Real.cosh a = 1 / R := by
    have h1 : Real.cosh a ^ 2 = (1 / R) ^ 2 := by
      rw [Real.cosh_sq, sh, div_pow, div_pow, one_pow, ← sub_eq_zero]
      field_simp
      rw [R2]
      nlinarith
    exact (pow_left_inj₀ (Real.cosh_pos a).le iR0.le (by norm_num)).mp h1
  obtain ⟨r, hr⟩ : ∃ r, r = cos β / R := ⟨_, rfl⟩
  have rge : 1 / 25 ≤ r := by
    rw [hr, le_div_iff₀ R0]; linarith
  have r0 : 0 < r := by linarith
  obtain ⟨p, hpd⟩ : ∃ p : ℂ, p = ⟨cos cn, Real.sinh a⟩ := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q : ℂ, q = ⟨cos cn2, s⟩ := ⟨_, rfl⟩
  have pr : p = (r : ℂ) * (Complex.cos lam + Complex.sin lam * Complex.I) := by
    rw [hpd, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [cs, sh, hr, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
  have np : ‖p‖ = r := by
    rw [pr, norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le, Complex.norm_cos_add_sin_mul_I, mul_one]
  have ap : Complex.arg p = lam := by
    have := abs_lt.mp hl1
    rw [pr]
    exact Complex.arg_mul_cos_add_sin_mul_I r0 ⟨by linarith, by linarith⟩
  have p0 : p ≠ 0 := norm_pos_iff.mp (np ▸ r0)
  obtain ⟨e, he⟩ : ∃ e, e = 1001 / 1000 * ‖E‖ + 1 / 10000000000000000000 := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; positivity
  rw [← he, ch, ← hpd, ← hqd] at pm
  have cβ0 : 0 < cos β := by linarith
  have ec3 : e / cos β ≤ 1 / 1000 := by rw [div_le_iff₀ cβ0]; linarith
  have lamc := arg_close p q p0 (by rw [ap]; exact hl1.le.trans (by linarith [Real.pi_lt_d4])) (e / cos β)
    (pm.trans_eq (by rw [np, hr]; field_simp)) ec3
  rw [ap] at lamc
  have lamt : 1001 / 1000 * (e / cos β) ≤ z6_lam_tol ell.n' lam := by
    unfold z6_lam_tol
    rw [← hQ, ← mul_div_assoc, div_le_iff₀ cβ0]
    have n0 : 0 ≤ |ell.n'| ^ 7 := by positivity
    have h1 := mul_le_mul_of_nonneg_left wq n0
    have h2 : 0 ≤ cos β * (25 * |ell.n'| ^ 7 + |ell.n'| ^ 7 * Q ^ 7) := by rw [hQ]; positivity
    rw [mul_pow] at bE ⊢
    have h3 : e ≤ 1001 / 1000 * (460 * (cos β * (25 * |ell.n'| ^ 7 + |ell.n'| ^ 7 * Q ^ 7))) + 22 / 10000000000000000000 := by
      rw [he]; linarith
    linarith
  have p2 : (⟨r, sin cn⟩ : ℂ) = ((1 / R : ℝ) : ℂ) * (Complex.cos β + Complex.sin β * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [sn, hr, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
  have ap2 : Complex.arg ⟨r, sin cn⟩ = β := by
    have := abs_le.mp bβ
    rw [p2]
    exact Complex.arg_mul_cos_add_sin_mul_I iR0 ⟨by linarith, by linarith⟩
  have np2 : ‖(⟨r, sin cn⟩ : ℂ)‖ = 1 / R := by
    rw [p2, norm_mul, Complex.norm_real, Real.norm_of_nonneg iR0.le, Complex.norm_cos_add_sin_mul_I, mul_one]
  have p20 : (⟨r, sin cn⟩ : ℂ) ≠ 0 := norm_pos_iff.mp (np2 ▸ iR0)
  obtain ⟨q2, hq2⟩ : ∃ m : ℂ, m = ⟨‖q‖, sin cn2⟩ := ⟨_, rfl⟩
  have Ee : ‖E‖ ≤ e := by rw [he]; linarith [norm_nonneg E]
  have qp2 : ‖q2 - ⟨r, sin cn⟩‖ ≤ 2 * e * (1 / R) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hq2]
    simp only [Complex.sub_re, Complex.sub_im]
    have h1 := (abs_norm_sub_norm_le q p).trans pm
    rw [np] at h1
    have h2 := le_mul_of_one_le_left e0 iR
    linarith
  have e6 : e ≤ 1 / 100000 := by rw [he]; linarith
  have phic := arg_close _ q2 p20 (by rw [ap2]; exact bβ.trans (by norm_num)) (2 * e) (qp2.trans_eq (by rw [np2])) (by linarith)
  rw [ap2] at phic
  obtain ⟨g, hg⟩ : ∃ g, g = Complex.arg q2 := ⟨_, rfl⟩
  rw [← hg] at phic
  have q20 : q2 ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, np2] at qp2
    have := mul_le_mul_of_nonneg_right e6 iR0.le
    linarith
  have nq2 : ‖q2‖ = √(sin cn2 ^ 2 + ‖q‖ ^ 2) := by
    rw [hq2, Complex.norm_def, Complex.normSq_mk]; congr 1; ring
  have nq : √(s ^ 2 + cos cn2 ^ 2) = ‖q‖ := by
    rw [hqd, Complex.norm_def, Complex.normSq_mk]; congr 1; ring
  have sg : sin g = sin cn2 / √(sin cn2 ^ 2 + ‖q‖ ^ 2) := by rw [hg, Complex.sin_arg, nq2, hq2]
  have cg : cos g = ‖q‖ / √(sin cn2 ^ 2 + ‖q‖ ^ 2) := by rw [hg, Complex.cos_arg q20, nq2, hq2]
  refine ⟨_, _, Complex.arg q, auxlat_convert g self.cgb, fw, ?_, lamc.trans lamt, ?_⟩
  · unfold Tmerc.inv_unit
    num_goal
    have x1 : (self.qn * (cn + d.1) + self.zb - self.zb) / self.qn = cn + d.1 := by
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hq]
    have x2 : self.qn * b / self.qn = b := mul_div_cancel_left₀ _ hq
    have e1' : (1 : ℝ) / 2 * Real.exp (2 * b) - 1 / 2 / Real.exp (2 * b) = Real.sinh (2 * b) := by
      rw [Real.sinh_eq, Real.exp_neg]; ring
    have e2' : (1 : ℝ) / 2 * Real.exp (2 * b) + 1 / 2 / Real.exp (2 * b) = Real.cosh (2 * b) := by
      rw [Real.cosh_eq, Real.exp_neg]; ring
    simp only [x1, x2, ite_eq_right (not_lt.mpr lim), e1', e2', ← hu, ← hc2, ← hs2, ← hs, fmath_hypot, nq]
    have a1 : Complex.arg ⟨cos cn2, s⟩ = Complex.arg q := by rw [hqd]
    have a2 : Complex.arg ⟨‖q‖, sin cn2⟩ = g := by rw [hg, hq2]
    rw [a1, a2]
    unfold auxlat_convert
    num_goal
    rw [← sg, ← cg]
  · have r1 := conformal_round_trip hn phi
    rw [phi_to_chi, chi_to_phi] at r1
    simp only [Option.map_some, Option.getD_some] at r1
    have ec := ecbg
    have eg := ecgb
    rw [phi_to_chi, Option.getD_some] at ec
    rw [chi_to_phi, Option.getD_some] at eg
    rw [← ec, ← eg, ← hβ] at r1
    have sl := gc.slope g β
    have h1 := abs_sub_abs_le_abs_sub (auxlat_convert g self.cgb - auxlat_convert β self.cgb) (g - β)
    have h2 := abs_sub_le (auxlat_convert g self.cgb) (auxlat_convert β self.cgb) phi
    have h3 : (|ell.n'| * q7) ^ 7 ≤ (|ell.n'| * Q) ^ 7 := by gcongr
    unfold z6_phi_tol
    rw [← hQ]
    have h4 : 0 ≤ (|ell.n'| * Q) ^ 7 := by rw [hQ]; positivity
    linarith

private theorem domain_of (n lam c Q : ℝ) (hn : |n| ≤ 1 / 500) (c0 : 0 < c) (hc : c ≤ cos lam) (hl : |lam| < π / 2) (hQ : 2 / c ^ 2 - 1 ≤ Q)
    (Q25 : Q ≤ 25) : Z6Domain n lam ∧ |n| * (1 + 2 * tan lam ^ 2) ≤ Q / 500 := by
  have cl : 0 < cos lam := c0.trans_le hc
  have e : 1 + 2 * tan lam ^ 2 = 2 / cos lam ^ 2 - 1 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq]; field_simp; ring
  have h1 : 2 / cos lam ^ 2 ≤ 2 / c ^ 2 := by gcongr
  have h2 : 1 + 2 * tan lam ^ 2 ≤ Q := by rw [e]; linarith
  have h3 : |n| * (1 + 2 * tan lam ^ 2) ≤ Q / 500 := by
    refine (mul_le_mul hn h2 (by positivity) (by norm_num)).trans_eq (by ring)
  refine ⟨⟨hl, ?_, h3.trans (by linarith)⟩, h3⟩
  exact abs_le_of_sq_le_sq (by nlinarith) (by norm_num)

private theorem cos_low (x a b c d : ℝ) (L : ℝ) (hL : |x| ≤ L) (L2 : L ≤ π) (h0 : a ≤ 1 - (L / 8) ^ 2 / 2) (a0 : 0 ≤ a) (h1 : b ≤ 2 * a ^ 2 - 1)
    (b0 : 0 ≤ b) (h2 : c ≤ 2 * b ^ 2 - 1) (c0 : 0 ≤ c) (h3 : d ≤ 2 * c ^ 2 - 1) : d ≤ cos x := by
  have s0 := h0.trans (Real.one_sub_sq_div_two_le_cos (x := L / 8))
  have s1 : b ≤ cos (L / 4) := by
    rw [show L / 4 = 2 * (L / 8) by ring, Real.cos_two_mul]
    exact h1.trans (by have := pow_le_pow_left₀ a0 s0 2; linarith)
  have s2 : c ≤ cos (L / 2) := by
    rw [show L / 2 = 2 * (L / 4) by ring, Real.cos_two_mul]
    exact h2.trans (by have := pow_le_pow_left₀ b0 s1 2; linarith)
  have s3 : d ≤ cos L := by
    rw [show L = 2 * (L / 2) by ring, Real.cos_two_mul]
    exact h3.trans (by have := pow_le_pow_left₀ c0 s2 2; linarith)
  rw [← Real.cos_abs x]
  exact s3.trans (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) L2 hL)

/-- The reaches with round numbers, for `|n| ≤ 1/500`: how far from the central meridian, and how well the point comes back, in radians. -/
inductive Z6Reach : ℝ → ℝ → Prop
  | r050 : Z6Reach (1 / 2) (1 / 100000000000000)
  | r070 : Z6Reach (7 / 10) (1 / 10000000000000)
  | r100 : Z6Reach 1 (4 / 100000000000)
  | r120 : Z6Reach (6 / 5) (2 / 100000000)

/-- On an ellipsoid with `|n| ≤ 1/500` the two bounds of the exact kernel are under `1e-14` rad when `|lam| ≤ 0.5` rad (28.6°), `1e-13` rad when
`|lam| ≤ 0.7` rad (40.1°), `4e-11` rad when `|lam| ≤ 1` rad (57.3°), `2e-8` rad when `|lam| ≤ 1.2` rad (68.8°). -/
theorem z6_reach {L T : ℝ} (h : Z6Reach L T) (n lam : ℝ) (hn : |n| ≤ 1 / 500) (hl : |lam| ≤ L) :
    Z6Domain n lam ∧ z6_lam_tol n lam ≤ T ∧ z6_phi_tol n lam ≤ T := by
  have hpi := Real.pi_gt_d4
  have n7 := pow_le_pow_left₀ (abs_nonneg _) hn 7
  have fin : ∀ Q : ℝ, |n| * (1 + 2 * tan lam ^ 2) ≤ Q / 500 → 465 * (25 * (1 / 500) ^ 7 + (Q / 500) ^ 7) + 1 / 10000000000000000 ≤ T →
      975 * (Q / 500) ^ 7 + 31600 * (1 / 500) ^ 7 + 1 / 10000000000000000 ≤ T → z6_lam_tol n lam ≤ T ∧ z6_phi_tol n lam ≤ T := by
    intro Q h1 h2 h3
    have := pow_le_pow_left₀ (by positivity) h1 7
    unfold z6_lam_tol z6_phi_tol
    constructor <;> linarith
  cases h with
  | r050 =>
    have c := cos_low lam 0.998 0.992 0.968 0.874 _ hl (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num)
      (by norm_num)
    obtain ⟨d, e⟩ := domain_of n lam _ 1.62 hn (by norm_num) c (hl.trans_lt (by linarith)) (by norm_num) (by norm_num)
    exact ⟨d, fin _ e (by norm_num) (by norm_num)⟩
  | r070 =>
    have c := cos_low lam 0.99617 0.9847 0.9392 0.764 _ hl (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    obtain ⟨d, e⟩ := domain_of n lam _ 2.43 hn (by norm_num) c (hl.trans_lt (by linarith)) (by norm_num) (by norm_num)
    exact ⟨d, fin _ e (by norm_num) (by norm_num)⟩
  | r100 =>
    have c := cos_low lam 0.99218 0.9688 0.8771 0.538 _ hl (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    obtain ⟨d, e⟩ := domain_of n lam _ 5.92 hn (by norm_num) c (hl.trans_lt (by linarith)) (by norm_num) (by norm_num)
    exact ⟨d, fin _ e (by norm_num) (by norm_num)⟩
  | r120 =>
    have c := cos_low lam 0.98875 0.95525 0.825 0.361 _ hl (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    obtain ⟨d, e⟩ := domain_of n lam _ 14.4 hn (by norm_num) c (hl.trans_lt (by linarith)) (by norm_num) (by norm_num)
    exact ⟨d, fin _ e (by norm_num) (by norm_num)⟩

/-- The exact kernel, `|n| ≤ 1/500`, `|phi| ≤ 1.5` rad: `lam` and `phi` come back within `T` rad when `|lam| ≤ L`, for
`(L, T) = (0.5, 1e-14), (0.7, 1e-13), (1, 4e-11), (1.2, 2e-8)`. -/
theorem z6_exact_round_trip {L T : ℝ} (h : Z6Reach L T) (ell : Gen.ellipsoid.Ellipsoid ℝ) (lam0 phi0 k0 x0 y0 : ℝ) (hk : k0 ≠ 0)
    (hn : |ell.n'| ≤ 1 / 500) (lam phi : ℝ) (hl : |lam| ≤ L) (hp : |phi| ≤ 3 / 2) :
    ∃ x y lam' phi', Tmerc.fwd_unit (Tmerc.from_radians ell lam0 phi0 k0 x0 y0) lam phi = .ok (x, y) ∧
      Tmerc.inv_unit (Tmerc.from_radians ell lam0 phi0 k0 x0 y0) x y = .ok (lam', phi') ∧
      |lam' - lam| ≤ T ∧ |phi' - phi| ≤ T := by
  obtain ⟨d, a, b⟩ := z6_reach h ell.n' lam hn hl
  obtain ⟨x, y, lam', phi', f1, f2, e1, e2⟩ := z6_exact_kernel ell lam0 phi0 k0 x0 y0 hk (hn.trans (by norm_num)) lam phi d hp
  exact ⟨x, y, lam', phi', f1, f2, e1.trans a, e2.trans b⟩

end ProjModel.TmercWide

namespace ProjModel

open LotC Real Gen Gen.engine TmercWide

/-- The height and the time come back exactly, the latitude within `Tphi`, the longitude within `Tlam` of itself up to `k` whole turns (both in
radians). With `+over`, `k = 0`; without it, what comes back is in the turn around 0. -/
def Z6TmercNear (st : Step ℝ) (f : Frame ℝ) (c d : Coord ℝ) (Tlam Tphi : ℝ) : Prop :=
  ∃ (x' phi' : ℝ) (k : ℤ), st.inverse d = .ok { c with x := x', y := phi' } ∧ |x' - (c.x + 2 * π * k)| ≤ Tlam ∧
    |phi' - c.y| ≤ Tphi ∧ (f.over = true → k = 0) ∧ (f.over = false → |x'| < π + 1.0e-12)

/-- The step that the exact algorithm gives, in any frame without `+geoc` (any `+lon_0`, `+pm`, `+lon_wrap`, with or without `+over`), for
`|n| ≤ 1/100`, `|latitude| ≤ 1.5` rad and a longitude from the central meridian in `Z6Domain`: what it drew comes back within the two bounds
`z6_lam_tol` and `z6_phi_tol` taken at that longitude. -/
theorem z6_classic_tmerc_at (f : Frame ℝ) (ha : f.earth.a * f.earth.ra = 1) (hn : |f.earth.n'| ≤ 1 / 100) (hk : f.k0 ≠ 0)
    (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run) (hg : f.geoc = false)
    (c d : Coord ℝ) (hy : |c.y| ≤ 3 / 2) (hl : Z6Domain f.earth.n' (z3_lam f c.x)) (ok : (classic_tmerc f).forward c = .ok d) :
    Z6TmercNear (classic_tmerc f) f c d (z6_lam_tol f.earth.n' (z3_lam f c.x)) (z6_phi_tol f.earth.n' (z3_lam f c.x)) := by
  have hpi := Real.pi_gt_d4
  obtain ⟨X, Y, lam', phi', f1, f2, e1, e2⟩ := z6_exact_kernel f.earth 0.0 f.phi0 f.k0 0.0 0.0 hk hn (z3_lam f c.x) c.y hl hy
  obtain ⟨K, hK⟩ : ∃ K, K = tmerc.Tmerc.from_radians f.earth 0.0 f.phi0 f.k0 0.0 0.0 := ⟨_, rfl⟩
  have st : classic_tmerc f = classic_step f K.toKernel := by rw [hK]; rfl
  rw [← hK] at f1 f2
  rw [st] at ok ⊢
  have kf : K.toKernel.forward (z3_lam f c.x) c.y = .ok (X, Y) := by
    show Except.mapError _ (tmerc.Tmerc.fwd_unit K _ c.y) = _
    rw [f1]; rfl
  have ki : K.toKernel.inverse X Y = .ok (lam', phi') := by
    show Except.mapError _ (tmerc.Tmerc.inv_unit K X Y) = _
    rw [f2]; rfl
  obtain ⟨x', k, inv, e, o1, o2⟩ := z6_back f ha hu hv hr hg K.toKernel c d (hy.trans (by linarith)) ok lam' phi' (by
    intro x y h
    rw [kf] at h
    cases h
    exact ki)
  exact ⟨x', phi', k, inv, by rw [e]; exact e1, e2, o1, o2⟩

/-- The same step with round numbers: on an ellipsoid with `|n| ≤ 1/500`, a point of latitude at most `1.5` rad (85.9°) and at most `L` rad from
the central meridian comes back within `T` rad, for `(L, T) = (0.5, 1e-14), (0.7, 1e-13), (1, 4e-11), (1.2, 2e-8)`. -/
theorem z6_classic_tmerc {L T : ℝ} (h : Z6Reach L T) (f : Frame ℝ) (ha : f.earth.a * f.earth.ra = 1) (hn : |f.earth.n'| ≤ 1 / 500)
    (hk : f.k0 ≠ 0) (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run) (hg : f.geoc = false)
    (c d : Coord ℝ) (hy : |c.y| ≤ 3 / 2) (hl : |z3_lam f c.x| ≤ L) (ok : (classic_tmerc f).forward c = .ok d) :
    Z6TmercNear (classic_tmerc f) f c d T T := by
  obtain ⟨D, a, b⟩ := z6_reach h f.earth.n' _ hn hl
  obtain ⟨x', phi', k, inv, e1, e2, o1, o2⟩ := z6_classic_tmerc_at f ha (hn.trans (by norm_num)) hk hu hv hr hg c d hy D ok
  exact ⟨x', phi', k, inv, e1.trans a, e2.trans b, o1, o2⟩

/-- `+proj=etmerc` from the parameters: `|n| ≤ 1/500`, no `+geoc`, latitude at most `1.5` rad, at most `L` rad from the central meridian; what the
step drew comes back within `T` rad, for the pairs `(L, T)` of `Z6Reach`. -/
theorem z6_etmerc {L T : ℝ} (h : Z6Reach L T) (params : Params) (f : Frame ℝ) (st : Step ℝ) (hf : Frame.from_params params = .ok f)
    (hb : build_etmerc params f = .ok st) (hn : |f.earth.n'| ≤ 1 / 500) (hg : f.geoc = false) (c d : Coord ℝ) (hy : |c.y| ≤ 3 / 2)
    (hl : |z3_lam f c.x| ≤ L) (ok : st.forward c = .ok d) : Z6TmercNear st f c d T T := by
  obtain ⟨v, hk, -, -, hu, hv, -, -, hr⟩ := Frame.from_params_sound params f hf
  unfold build_etmerc at hb
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
  split at hb
  · cases hb
  cases hb
  exact z6_classic_tmerc h f (by rw [mul_comm]; exact v.ra) hn (ne_of_gt hk) hu hv hr hg c d hy hl ok

/-- `+proj=tmerc +algo=exact` on an ellipsoid, from the parameters, under the same conditions and with the same pairs `(L, T)`. -/
theorem z6_tmerc {L T : ℝ} (h : Z6Reach L T) (params : Params) (f : Frame ℝ) (st : Step ℝ) (hf : Frame.from_params params = .ok f)
    (hb : build_tmerc params f = .ok st) (ha : tmerc_algo (α := ℝ) params = .ok .Exact) (hes : f.earth.es ≠ 0)
    (hn : |f.earth.n'| ≤ 1 / 500) (hg : f.geoc = false) (c d : Coord ℝ) (hy : |c.y| ≤ 3 / 2) (hl : |z3_lam f c.x| ≤ L)
    (ok : st.forward c = .ok d) : Z6TmercNear st f c d T T := by
  obtain ⟨v, hk, -, -, hu, hv, -, -, hr⟩ := Frame.from_params_sound params f hf
  have z : ¬ Num.eq (ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ) := by
    rw [num_eq]; show ¬ f.earth.es = 0.0
    rw [show (0.0 : ℝ) = 0 by norm_num]; exact hes
  unfold build_tmerc at hb
  simp only [ha, bind, Except.bind, pure, Except.pure] at hb
  erw [if_neg z] at hb
  cases hb
  exact z6_classic_tmerc h f (by rw [mul_comm]; exact v.ra) hn (ne_of_gt hk) hu hv hr hg c d hy hl ok

/-- `+proj=utm +algo=exact` from the parameters, under the same conditions and with the same pairs `(L, T)`: `lam0` and `y0` are the central
meridian and the false northing of the zone, and a point up to `L` rad from that meridian, far outside the zone, comes back within `T` rad. -/
theorem z6_utm (params : Params) (f : Frame ℝ) (st : Step ℝ) (hf : Frame.from_params params = .ok f)
    (hb : build_utm params f = .ok st) (ha : tmerc_algo (α := ℝ) params = .ok .Exact) (hn : |f.earth.n'| ≤ 1 / 500)
    (hg : f.geoc = false) :
    ∃ lam0 y0 : ℝ, st = classic_tmerc { f with lam0 := lam0, phi0 := 0, k0 := 0.9996, x0 := 500000.0, y0 := y0 } ∧
      ∀ {L T : ℝ}, Z6Reach L T → ∀ c d : Coord ℝ, |c.y| ≤ 3 / 2 → |z3_lam { f with lam0 := lam0 } c.x| ≤ L → st.forward c = .ok d →
        Z6TmercNear st { f with lam0 := lam0 } c d T T := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Frame.from_params_sound params f hf
  obtain ⟨lam0, y0, rfl⟩ := projections.FullM.utm_build params f st hb ha
  exact ⟨lam0, y0, rfl, fun h c d hy hl ok => z6_classic_tmerc h
    { f with lam0 := lam0, phi0 := 0, k0 := 0.9996, x0 := 500000.0, y0 := y0 }
    (by rw [mul_comm]; exact v.ra) hn (by norm_num) hu hv hr hg c d hy hl ok⟩

end ProjModel

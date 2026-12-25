import ProjProofs.Core.Tmerc
import ProjProofs.Core.ConformalRoundTrip
import ProjProofs.Core.TransverseRoundTrip

/-! # `tmerc` on an ellipsoid: the round trip along the central meridian -/

namespace ProjModel.Gen.projmath

open Real LemmasB

/-- A series moves the gap between two latitudes by at most `Σ 2(j+1)|fⱼ|` of itself. -/
theorem auxlat_slope (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) (x y : ℝ) :
    |auxlat_convert x f - auxlat_convert y f - (x - y)| ≤
      (∑ j ∈ Finset.range f.size, 2 * ((j : ℝ) + 1) * |f.getD j default|) * |x - y| := by
  rw [auxlat_eq x f hf, auxlat_eq y f hf, add_sub_add_comm, add_sub_cancel_left, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul]
  have h1 := abs_sin_sub_sin_le (2 * ((j : ℝ) + 1) * x) (2 * ((j : ℝ) + 1) * y)
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((j : ℝ) + 1))] at h1
  calc |f.getD j default| * |sin (2 * ((j : ℝ) + 1) * x) - sin (2 * ((j : ℝ) + 1) * y)| ≤
      |f.getD j default| * (2 * ((j : ℝ) + 1) * |x - y|) := by gcongr
    _ = _ := by ring

/-- A series of six terms whose slope stays under `1/20`. -/
def Gentle (f : Array ℝ) : Prop :=
  f.size = 6 ∧ ∑ j ∈ Finset.range f.size, 2 * ((j : ℝ) + 1) * |f.getD j default| ≤ 1 / 20

theorem Gentle.fuel {f : Array ℝ} (h : Gentle f) : f.size ≤ Rs.loopFuel := by rw [h.1]; simp [Rs.loopFuel]

theorem Gentle.slope {f : Array ℝ} (h : Gentle f) (x y : ℝ) :
    |auxlat_convert x f - auxlat_convert y f - (x - y)| ≤ 1 / 20 * |x - y| :=
  (auxlat_slope f h.fuel x y).trans (mul_le_mul_of_nonneg_right h.2 (abs_nonneg _))

/-- Between the poles it stays between the poles. -/
theorem Gentle.inside {f : Array ℝ} (h : Gentle f) {x : ℝ} (hx : |x| < π / 2) : |auxlat_convert x f| < π / 2 := by
  have hx' := abs_lt.mp hx
  have a := h.slope (π / 2) x
  have b := h.slope x (-(π / 2))
  rw [auxlat_pole f h.fuel, abs_of_pos (by linarith : 0 < π / 2 - x)] at a
  rw [auxlat_odd _ f h.fuel, auxlat_pole f h.fuel, abs_of_pos (by linarith : 0 < x - -(π / 2))] at b
  have a' := abs_le.mp a
  have b' := abs_le.mp b
  rw [abs_lt]
  constructor <;> linarith [a'.1, b'.1]

theorem gentle_six (f1 f2 f3 f4 f5 f6 : ℝ) (h : 2 * |f1| + 4 * |f2| + 6 * |f3| + 8 * |f4| + 10 * |f5| + 12 * |f6| ≤ 1 / 20) :
    Gentle #[f1, f2, f3, f4, f5, f6] := by
  refine ⟨rfl, le_trans (le_of_eq ?_) h⟩
  simp only [List.size_toArray, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Array.getD]

set_option maxHeartbeats 1000000 in
theorem gentle_phi_to_chi {n : ℝ} (hn : |n| ≤ 1 / 100) : Gentle ((auxlat_coeffs n .Geographic .Conformal).getD default) := by
  rw [phi_to_chi, Option.getD_some]
  have f1 := coef_bound [(-9450, 0, 0), (3150, 1, 0), (6300, 2, 0), (-8610, 3, 0), (3360, 4, 0), (4642, 5, 0)] 4725 (by norm_num) ((201 / 100)) (by decide +kernel) hn (n ^ 1 * ((-(2)) + n * ((2 / 3) + n * ((4 / 3) + n * ((-(82 / 45)) + n * ((32 / 45) + n * (4642 / 4725))))))) 1 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f2 := coef_bound [(1575, 0, 0), (-1008, 1, 0), (-1365, 2, 0), (2712, 3, 0), (-1522, 4, 0)] 945 (by norm_num) ((42 / 25)) (by decide +kernel) hn (n ^ 2 * ((5 / 3) + n * ((-(16 / 15)) + n * ((-(13 / 9)) + n * ((904 / 315) + n * (-(1522 / 945))))))) 2 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f3 := coef_bound [(-4914, 0, 0), (4590, 1, 0), (4536, 2, 0), (-12686, 3, 0)] 2835 (by norm_num) ((7 / 4)) (by decide +kernel) hn (n ^ 3 * ((-(26 / 15)) + n * ((34 / 21) + n * ((8 / 5) + n * (-(12686 / 2835)))))) 3 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f4 := coef_bound [(55665, 0, 0), (-68040, 1, 0), (-49664, 2, 0)] 28350 (by norm_num) ((199 / 100)) (by decide +kernel) hn (n ^ 4 * ((1237 / 630) + n * ((-(12 / 5)) + n * (-(24832 / 14175))))) 4 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f5 := coef_bound [(-72666, 0, 0), (109598, 1, 0)] 31185 (by norm_num) ((237 / 100)) (by decide +kernel) hn (n ^ 5 * ((-(734 / 315)) + n * (109598 / 31185))) 5 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f6 := coef_bound [(444337, 0, 0)] 155925 (by norm_num) ((57 / 20)) (by decide +kernel) hn (n ^ 6 * (444337 / 155925)) 6 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  push_cast at f1 f2 f3 f4 f5 f6
  have pw : ∀ k : ℕ, |n| ^ k ≤ (1 / 100) ^ k := fun k => pow_le_pow_left₀ (abs_nonneg _) hn k
  have p1 := pw 1
  have p2 := pw 2
  have p3 := pw 3
  have p4 := pw 4
  have p5 := pw 5
  have p6 := pw 6
  norm_num only at p1 p2 p3 p4 p5 p6
  exact gentle_six _ _ _ _ _ _ (by linarith)

set_option maxHeartbeats 1000000 in
theorem gentle_chi_to_phi {n : ℝ} (hn : |n| ≤ 1 / 100) : Gentle ((auxlat_coeffs n .Conformal .Geographic).getD default) := by
  rw [chi_to_phi, Option.getD_some]
  have f1 := coef_bound [(1350, 0, 0), (-450, 1, 0), (-1350, 2, 0), (1740, 3, 0), (390, 4, 0), (-2854, 5, 0)] 675 (by norm_num) ((201 / 100)) (by decide +kernel) hn (n ^ 1 * ((2) + n * ((-(2 / 3)) + n * ((-(2)) + n * ((116 / 45) + n * ((26 / 45) + n * (-(2854 / 675)))))))) 1 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f2 := coef_bound [(2205, 0, 0), (-1512, 1, 0), (-4767, 2, 0), (8112, 3, 0), (2323, 4, 0)] 945 (by norm_num) ((47 / 20)) (by decide +kernel) hn (n ^ 2 * ((7 / 3) + n * ((-(8 / 5)) + n * ((-(227 / 45)) + n * ((2704 / 315) + n * (2323 / 945)))))) 2 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f3 := coef_bound [(10584, 0, 0), (-11016, 1, 0), (-34074, 2, 0), (73814, 3, 0)] 2835 (by norm_num) ((189 / 50)) (by decide +kernel) hn (n ^ 3 * ((56 / 15) + n * ((-(136 / 35)) + n * ((-(1262 / 105)) + n * (73814 / 2835))))) 3 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f4 := coef_bound [(192555, 0, 0), (-268920, 1, 0), (-799144, 2, 0)] 28350 (by norm_num) ((689 / 100)) (by decide +kernel) hn (n ^ 4 * ((4279 / 630) + n * ((-(332 / 35)) + n * (-(399572 / 14175))))) 4 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f5 := coef_bound [(413226, 0, 0), (-724190, 1, 0)] 31185 (by norm_num) ((1349 / 100)) (by decide +kernel) hn (n ^ 5 * ((4174 / 315) + n * (-(144838 / 6237)))) 5 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f6 := coef_bound [(601676, 0, 0)] 22275 (by norm_num) ((1351 / 50)) (by decide +kernel) hn (n ^ 6 * (601676 / 22275)) 6 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  push_cast at f1 f2 f3 f4 f5 f6
  have pw : ∀ k : ℕ, |n| ^ k ≤ (1 / 100) ^ k := fun k => pow_le_pow_left₀ (abs_nonneg _) hn k
  have p1 := pw 1
  have p2 := pw 2
  have p3 := pw 3
  have p4 := pw 4
  have p5 := pw 5
  have p6 := pw 6
  norm_num only at p1 p2 p3 p4 p5 p6
  exact gentle_six _ _ _ _ _ _ (by linarith)

set_option maxHeartbeats 1000000 in
theorem gentle_chi_to_mu {n : ℝ} (hn : |n| ≤ 1 / 100) : Gentle ((auxlat_coeffs n .Conformal .Rectifying).getD default) := by
  rw [chi_to_mu, Option.getD_some]
  have f1 := coef_bound [(75600, 0, 0), (-100800, 1, 0), (47250, 2, 0), (34440, 3, 0), (-66675, 4, 0), (31564, 5, 0)] 151200 (by norm_num) ((51 / 100)) (by decide +kernel) hn (n ^ 1 * ((1 / 2) + n * ((-(2 / 3)) + n * ((5 / 16) + n * ((41 / 180) + n * ((-(127 / 288)) + n * (7891 / 37800))))))) 1 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f2 := coef_bound [(524160, 0, 0), (-1161216, 1, 0), (748608, 2, 0), (863232, 3, 0), (-1983433, 4, 0)] 1935360 (by norm_num) ((7 / 25)) (by decide +kernel) hn (n ^ 2 * ((13 / 48) + n * ((-(3 / 5)) + n * ((557 / 1440) + n * ((281 / 630) + n * (-(1983433 / 1935360))))))) 2 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f3 := coef_bound [(184464, 0, 0), (-533952, 1, 0), (406647, 2, 0), (670412, 3, 0)] 725760 (by norm_num) ((27 / 100)) (by decide +kernel) hn (n ^ 3 * ((61 / 240) + n * ((-(103 / 140)) + n * ((15061 / 26880) + n * (167603 / 181440))))) 3 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f4 := coef_bound [(2230245, 0, 0), (-7732800, 1, 0), (6601661, 2, 0)] 7257600 (by norm_num) ((8 / 25)) (by decide +kernel) hn (n ^ 4 * ((49561 / 161280) + n * ((-(179 / 168)) + n * (6601661 / 7257600)))) 4 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f5 := coef_bound [(3438171, 0, 0), (-13675556, 1, 0)] 7983360 (by norm_num) ((9 / 20)) (by decide +kernel) hn (n ^ 5 * ((34729 / 80640) + n * (-(3418889 / 1995840)))) 5 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f6 := coef_bound [(212378941, 0, 0)] 319334400 (by norm_num) ((67 / 100)) (by decide +kernel) hn (n ^ 6 * (212378941 / 319334400)) 6 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  push_cast at f1 f2 f3 f4 f5 f6
  have pw : ∀ k : ℕ, |n| ^ k ≤ (1 / 100) ^ k := fun k => pow_le_pow_left₀ (abs_nonneg _) hn k
  have p1 := pw 1
  have p2 := pw 2
  have p3 := pw 3
  have p4 := pw 4
  have p5 := pw 5
  have p6 := pw 6
  norm_num only at p1 p2 p3 p4 p5 p6
  exact gentle_six _ _ _ _ _ _ (by linarith)

set_option maxHeartbeats 1000000 in
theorem gentle_mu_to_chi {n : ℝ} (hn : |n| ≤ 1 / 100) : Gentle ((auxlat_coeffs n .Rectifying .Conformal).getD default) := by
  rw [mu_to_chi, Option.getD_some]
  have f1 := coef_bound [(-1209600, 0, 0), (1612800, 1, 0), (-932400, 2, 0), (6720, 3, 0), (382725, 4, 0), (-384796, 5, 0)] 2419200 (by norm_num) ((51 / 100)) (by decide +kernel) hn (n ^ 1 * ((-(1 / 2)) + n * ((2 / 3) + n * ((-(37 / 96)) + n * ((1 / 360) + n * ((81 / 512) + n * (-(96199 / 604800)))))))) 1 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f2 := coef_bound [(-80640, 0, 0), (-258048, 1, 0), (1174656, 2, 0), (-1695744, 3, 0), (1118711, 4, 0)] 3870720 (by norm_num) ((3 / 100)) (by decide +kernel) hn (n ^ 2 * ((-(1 / 48)) + n * ((-(1 / 15)) + n * ((437 / 1440) + n * ((-(46 / 105)) + n * (1118711 / 3870720)))))) 2 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f3 := coef_bound [(-12852, 0, 0), (15984, 1, 0), (16929, 2, 0), (-22276, 3, 0)] 362880 (by norm_num) ((1 / 25)) (by decide +kernel) hn (n ^ 3 * ((-(17 / 480)) + n * ((37 / 840) + n * ((209 / 4480) + n * (-(5569 / 90720)))))) 3 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f4 := coef_bound [(-197865, 0, 0), (158400, 1, 0), (830251, 2, 0)] 7257600 (by norm_num) ((3 / 100)) (by decide +kernel) hn (n ^ 4 * ((-(4397 / 161280)) + n * ((11 / 504) + n * (830251 / 7257600)))) 4 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f5 := coef_bound [(-453717, 0, 0), (435388, 1, 0)] 15966720 (by norm_num) ((3 / 100)) (by decide +kernel) hn (n ^ 5 * ((-(4583 / 161280)) + n * (108847 / 3991680))) 5 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  have f6 := coef_bound [(-20648693, 0, 0)] 638668800 (by norm_num) ((1 / 25)) (by decide +kernel) hn (n ^ 6 * (-(20648693 / 638668800))) 6 (by
    simp only [evalList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring)
  push_cast at f1 f2 f3 f4 f5 f6
  have pw : ∀ k : ℕ, |n| ^ k ≤ (1 / 100) ^ k := fun k => pow_le_pow_left₀ (abs_nonneg _) hn k
  have p1 := pw 1
  have p2 := pw 2
  have p3 := pw 3
  have p4 := pw 4
  have p5 := pw 5
  have p6 := pw 6
  norm_num only at p1 p2 p3 p4 p5 p6
  exact gentle_six _ _ _ _ _ _ (by linarith)

end ProjModel.Gen.projmath

namespace ProjModel.Gen.tmerc

open Real LemmasB Gen.projmath

/-- On the central meridian the complex sum is the real series. -/
theorem clenshaw_real {a : Array ℝ} (h : Gentle a) (ξ : ℝ) :
    clenshaw_complex a (sin (2 * ξ)) (cos (2 * ξ)) 0 1 = (auxlat_convert ξ a - ξ, 0) := by
  have key := clenshaw_complex_eq a ξ 0
  rw [mul_zero, Real.sinh_zero, Real.cosh_zero] at key
  have e : ∑ k ∈ Finset.range 6, ((Rs.idx a k : ℝ) : ℂ) * Complex.sin (2 * (k + 1) * (ξ + (0 : ℝ) * Complex.I)) =
      ((auxlat_convert ξ a - ξ : ℝ) : ℂ) := by
    rw [auxlat_eq ξ a h.fuel, add_sub_cancel_left, h.1]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [zero_mul, add_zero, Rs.idx, Int.toNat_natCast]
  rw [e] at key
  have hr := congrArg Complex.re key
  have hi := congrArg Complex.im key
  simp at hr hi
  exact Prod.ext hr hi

theorem Tmerc.meridian (self : Tmerc ℝ) (hq : self.qn ≠ 0) (g1 : Gentle self.cbg)
    (g3 : Gentle self.gtu) (g4 : Gentle self.utg) {phi : ℝ} (hp : |phi| < π / 2) :
    ∃ y, Tmerc.fwd_unit self 0 phi = .ok (0, y) ∧ Tmerc.inv_unit self 0 y =
      .ok (0, auxlat_convert (auxlat_convert (auxlat_convert (auxlat_convert phi self.cbg) self.gtu) self.utg) self.cgb) := by
  have hpi := pi_pos
  obtain ⟨β, hβ⟩ : ∃ β, β = auxlat_convert phi self.cbg := ⟨_, rfl⟩
  have b1 : |β| < π / 2 := hβ ▸ g1.inside hp
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = auxlat_convert β self.gtu := ⟨_, rfl⟩
  have b2 : |μ| < π / 2 := hμ ▸ g3.inside b1
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = auxlat_convert μ self.utg := ⟨_, rfl⟩
  have b3 : |γ| < π / 2 := hγ ▸ g4.inside b2
  have one : ∀ a : ℝ, √(sin a ^ 2 + (cos a * cos 0) ^ 2) = 1 := by
    intro a; rw [cos_zero, mul_one, sin_sq_add_cos_sq, sqrt_one]
  have ang : ∀ a : ℝ, |a| < π / 2 → Complex.arg ⟨cos a, sin a⟩ = a := by
    intro a h
    have h := abs_lt.mp h
    exact arg_of one_pos (one_mul _).symm (one_mul _).symm (by linarith) (by linarith)
  have as0 : Gen.fmath.asinh (0 : ℝ) = 0 := by unfold Gen.fmath.asinh; num_goal; simp
  have sh0 : Gen.fmath.sinh (0 : ℝ) = 0 := by unfold Gen.fmath.sinh; num_goal; simp
  have ce : (0 : ℝ) ≤ CE_LIMIT := by show (0 : ℝ) ≤ 2.623395162778; norm_num
  have fw := Tmerc.forward_eq self 0 phi β β 0 hβ (by rw [cos_zero, mul_one, ang β b1]) (by simp) (by rw [one]; norm_num)
    (μ - β, 0) (by rw [arsinh_zero, mul_zero, Real.sinh_zero, Real.cosh_zero, clenshaw_real g3, ← hμ])
  simp only [as0, add_zero, abs_zero, mul_zero, ite_eq_left ce, add_sub_cancel] at fw
  refine ⟨_, fw, ?_⟩
  have c3 : 0 < cos γ := cos_pos_of_mem_Ioo (abs_lt.mp b3)
  unfold Tmerc.inv_unit
  num_goal
  have h05 : (1 : ℝ) / 2 - 1 / 2 = 0 := by norm_num
  have h1 : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
  have mo : √(0 ^ 2 + cos γ ^ 2) = cos γ := by rw [zero_pow two_ne_zero, zero_add, sqrt_sq c3.le]
  have rr : √(sin γ ^ 2 + cos γ ^ 2) = 1 := by rw [sin_sq_add_cos_sq, sqrt_one]
  have a0 : Complex.arg ⟨cos γ, 0⟩ = 0 := Complex.arg_ofReal_of_nonneg c3.le
  simp only [zero_div, abs_zero, add_sub_cancel_right, mul_div_cancel_left₀ _ hq, mul_zero, exp_zero, mul_one, div_one,
    ite_eq_right (not_lt.mpr ce), h05, h1, clenshaw_real g4, ← hγ, add_sub_cancel, add_zero, sh0, fmath_hypot, mo, rr, a0,
    ang γ b3]
  rw [← hβ, ← hμ, ← hγ]
  unfold auxlat_convert
  num_goal

/-- `tmerc` and `utm` on an ellipsoid, along the central meridian: the easting is zero, and the latitude comes back to
`32100 n⁷`, under `2e-15` rad on the ellipsoids of the Earth. -/
theorem Tmerc.meridian_round_trip (ell : Gen.ellipsoid.Ellipsoid ℝ) (lam0 phi0 k0 x0 y0 : ℝ) (hk : k0 ≠ 0)
    (hn : |ell.n'| ≤ 1 / 100) {phi : ℝ} (hp : |phi| < π / 2) :
    ∃ y p, Tmerc.fwd_unit (Tmerc.from_radians ell lam0 phi0 k0 x0 y0) 0 phi = .ok (0, y) ∧
      Tmerc.inv_unit (Tmerc.from_radians ell lam0 phi0 k0 x0 y0) 0 y = .ok (0, p) ∧ |p - phi| ≤ 32100 * |ell.n'| ^ 7 := by
  have hb := abs_le.mp hn
  have hr : k0 * rectifying_radius ell.n' ≠ 0 := by
    have : 0 < 1 + ell.n' := by linarith
    refine mul_ne_zero hk ?_
    rw [rectifying_radius_eq]; positivity
  obtain ⟨y, h1, h2⟩ := Tmerc.meridian (Tmerc.from_radians ell lam0 phi0 k0 x0 y0) hr (gentle_phi_to_chi hn)
    (gentle_chi_to_mu hn) (gentle_mu_to_chi hn) hp
  refine ⟨y, _, h1, h2, ?_⟩
  have r1 := conformal_round_trip hn phi
  have g := gentle_chi_to_phi hn
  have r2 := fun β => transverse_round_trip hn β
  show |auxlat_convert (auxlat_convert (auxlat_convert (auxlat_convert phi
    ((auxlat_coeffs ell.n' .Geographic .Conformal).getD default)) ((auxlat_coeffs ell.n' .Conformal .Rectifying).getD default))
    ((auxlat_coeffs ell.n' .Rectifying .Conformal).getD default)) ((auxlat_coeffs ell.n' .Conformal .Geographic).getD default) -
    phi| ≤ _
  rw [phi_to_chi, chi_to_phi] at r1
  rw [chi_to_phi] at g
  simp only [chi_to_mu, mu_to_chi, Option.map_some, Option.getD_some] at r2
  rw [phi_to_chi, chi_to_phi, chi_to_mu, mu_to_chi]
  simp only [Option.map_some, Option.getD_some] at r1 g ⊢
  generalize auxlat_convert phi _ = β at r1 ⊢
  have r3 := r2 β
  generalize auxlat_convert (auxlat_convert β _) _ = β' at r3 ⊢
  have s := g.slope β' β
  generalize auxlat_convert β' _ = p at s ⊢
  generalize auxlat_convert β _ = p' at s r1
  have s' := abs_le.mp s
  have r1' := abs_le.mp r1
  have r3' := abs_le.mp r3
  have h7 : 0 ≤ |ell.n'| ^ 7 := by positivity
  rw [abs_le]
  constructor <;> linarith [s'.1, s'.2, r1'.1, r1'.2, r3'.1, r3'.2, r3]

end ProjModel.Gen.tmerc

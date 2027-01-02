import ProjProofs.LemmasB
import ProjModel.Gen.projmath
import ProjModel.Gen.lcc.s00

/-! # `projmath`, `fmath`: the auxiliary latitudes and their functions -/

namespace ProjModel.Gen.projmath

open Real LemmasB

/-! ## The short series of `fmath` -/

theorem estrin_atanh (z : ℝ) : Gen.fmath.estrin9 z (Rs.slice (Gen.fmath.ATANH_TAIL (α := ℝ)) 0 9) =
    1/3 + z*(1/5 + z*(1/7+z*(1/9+z*(1/11+z*(1/13+z*(1/15+z*(1/17+z*(1/19)))))))) := by
  simp only [Gen.fmath.estrin9, Gen.fmath.ATANH_TAIL, Rs.slice, Rs.idx]
  simp [Array.getD]
  norm_num
  ring

theorem estrin_sinh (z : ℝ) : Gen.fmath.estrin6 z (Rs.slice (Gen.fmath.SINH_COEFFS (α := ℝ)) 0 6) =
    1/6 + z*(1/120 + z*(1/5040+z*(1/362880+z*(1/39916800+z*(1/6227020800))))) := by
  simp only [Gen.fmath.estrin6, Gen.fmath.SINH_COEFFS, Rs.slice, Rs.idx]
  simp [Array.getD]
  norm_num
  ring

theorem limit_real : (Gen.fmath.SCALAR_SERIES_LIMIT : ℝ) = 1 / 10 := by
  show (0.1 : ℝ) = 1 / 10
  norm_num

theorem hasDerivAt_artanh {x : ℝ} (h : |x| < 1) : HasDerivAt artanh (1 / (1 - x ^ 2)) x := by
  have := abs_lt.mp h
  have h1 : (1 : ℝ) + x ≠ 0 := by linarith
  have h2 : (1 : ℝ) - x ≠ 0 := by linarith
  have hd : HasDerivAt (fun x : ℝ => 1 / 2 * (log (1 + x) - log (1 - x))) (1 / 2 * (1 / (1 + x) - -1 / (1 - x))) x :=
    (((((hasDerivAt_id x).const_add 1).log h1).sub (((hasDerivAt_id x).const_sub 1).log h2)).const_mul (1 / 2))
  have he : (fun x : ℝ => 1 / 2 * (log (1 + x) - log (1 - x))) =ᶠ[nhds x] artanh := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Set.Ioo (-1 : ℝ) 1 from this)] with t ht
    rw [artanh_eq_half_log ⟨ht.1.le, ht.2.le⟩, log_div (by linarith [ht.1]) (by linarith [ht.2])]
  refine (hd.congr_of_eventuallyEq he.symm).congr_deriv ?_
  rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring]
  field_simp
  ring

/-- The series kept for `|x| < 0.1` is within `2e-21` of the inverse hyperbolic tangent. -/
theorem atanh_small_near {x : ℝ} (h : |x| < 1 / 10) :
    |x * (x * x) * Gen.fmath.estrin9 (x * x) (Rs.slice (Gen.fmath.ATANH_TAIL (α := ℝ)) 0 9) + x - artanh x| ≤ 2e-21 := by
  rw [estrin_atanh]
  set P : ℝ → ℝ := fun x => x * (x * x) * (1/3 + (x*x)*(1/5 + (x*x)*(1/7+(x*x)*(1/9+(x*x)*(1/11+(x*x)*(1/13+(x*x)*
    (1/15+(x*x)*(1/17+(x*x)*(1/19)))))))))+ x with hP
  have hder : ∀ t ∈ Set.Ioo (-(1 / 10) : ℝ) (1 / 10),
      HasDerivWithinAt (fun t => P t - artanh t) (-(t ^ 20 / (1 - t ^ 2))) (Set.Ioo (-(1 / 10) : ℝ) (1 / 10)) t := by
    intro t ht
    have ht1 : |t| < 1 := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have hpoly : HasDerivAt P (1 + t^2 + t^4 + t^6 + t^8 + t^10 + t^12 + t^14 + t^16 + t^18) t := by
      have e : P = fun x => x + x^3/3 + x^5/5 + x^7/7 + x^9/9 + x^11/11 + x^13/13 + x^15/15 + x^17/17 + x^19/19 := by
        funext x; rw [hP]; ring
      rw [e]
      have p : ∀ n : ℕ, HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n : ℝ) + 1)) (t ^ n) t := by
        intro n
        have := (hasDerivAt_pow (n + 1) t).div_const ((n : ℝ) + 1)
        refine this.congr_deriv ?_
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp
      have := ((((((((((hasDerivAt_id t).add (p 2)).add (p 4)).add (p 6)).add (p 8)).add (p 10)).add (p 12)).add (p 14)).add (p 16)).add (p 18))
      refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv rfl
      simp only [Pi.add_apply, id]
      norm_num
    refine ((hpoly.sub (hasDerivAt_artanh ht1)).congr_deriv ?_).hasDerivWithinAt
    have : 1 - t ^ 2 ≠ 0 := by
      have := abs_lt.mp ht1
      nlinarith
    field_simp
    ring
  have hb : ∀ t ∈ Set.Ioo (-(1 / 10) : ℝ) (1 / 10), ‖-(t ^ 20 / (1 - t ^ 2))‖ ≤ 2e-20 := by
    intro t ht
    have ht1 : |t| ≤ 1 / 10 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h2 : t ^ 2 ≤ 1 / 100 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    have h20 : t ^ 20 ≤ (1 / 100) ^ 10 := by
      rw [show t ^ 20 = (t ^ 2) ^ 10 by ring]
      exact pow_le_pow_left₀ (sq_nonneg t) h2 10
    have h200 : 0 ≤ t ^ 20 := by positivity
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h200 (by linarith)), div_le_iff₀ (by linarith)]
    norm_num at h20 ⊢
    nlinarith
  have hx := abs_lt.mp h
  have := (convex_Ioo (-(1 / 10) : ℝ) (1 / 10)).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb
    (show (0 : ℝ) ∈ Set.Ioo (-(1 / 10) : ℝ) (1 / 10) by constructor <;> norm_num) (show x ∈ _ from ⟨hx.1, hx.2⟩)
  have hP0 : P 0 = 0 := by rw [hP]; ring
  rw [hP0, artanh_zero, sub_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
  refine this.trans ?_
  nlinarith [abs_nonneg x]

/-- From `0.1` up `atanh` is exact. -/
theorem atanh_exact {x : ℝ} (h0 : 1 / 10 ≤ |x|) (h : |x| < 1) : Gen.projmath.atanh x = artanh x := by
  have hs : Gen.fmath.atanh_small x = none := by
    unfold Gen.fmath.atanh_small
    rw [limit_real]
    num_goal
    rw [ite_eq_right (not_lt.mpr h0)]
  have h1 : 0 < 1 - |x| := by linarith
  have hT : ¬ |x| < 3725290298461914e-24 := by
    rw [not_lt]
    exact le_trans (by norm_num) h0
  have hval : |1 / 2 * log ((1 + |x|) / (1 - |x|))| = 1 / 2 * log ((1 + |x|) / (1 - |x|)) := by
    apply abs_of_nonneg
    have : 0 ≤ log ((1 + |x|) / (1 - |x|)) := log_nonneg (by rw [le_div_iff₀ h1]; linarith)
    linarith
  have hsign : (if x < 0 then -|1 / 2 * log ((1 + |x|) / (1 - |x|))| else |1 / 2 * log ((1 + |x|) / (1 - |x|))|) =
      artanh x := by
    rw [hval]
    have hm := abs_lt.mp h
    rw [artanh_eq_half_log ⟨hm.1.le, hm.2.le⟩]
    split
    · rename_i hn
      rw [abs_of_neg hn, ← mul_neg, ← log_inv, inv_div]
      congr 3 <;> ring
    · rename_i hn
      rw [abs_of_nonneg (not_lt.mp hn)]
  have e1 : 1 + (|x| + |x| + (|x| + |x|) * |x| / (1 - |x|)) = (1 + |x|) / (1 - |x|) := by
    field_simp
    ring
  have e2 : 1 + (|x| + |x|) / (1 - |x|) = (1 + |x|) / (1 - |x|) := by
    field_simp
    ring
  unfold Gen.projmath.atanh
  rw [hs, Option.getD_none]
  unfold Gen.fmath.atanh_libm
  simp only [Id.run]
  num_goal
  rw [ite_eq_right hT, ite_eq_left h, e1, e2, ite_self]
  exact hsign

/-- `atanh` over `(-1, 1)` is the inverse hyperbolic tangent, but for the cut series under `0.1`: `2e-21` at most. -/
theorem atanh_near {x : ℝ} (h : |x| < 1) : |Gen.projmath.atanh x - artanh x| ≤ 2e-21 := by
  by_cases h0 : |x| < 1 / 10
  · have hs : Gen.projmath.atanh x =
        x * (x * x) * Gen.fmath.estrin9 (x * x) (Rs.slice (Gen.fmath.ATANH_TAIL (α := ℝ)) 0 9) + x := by
      unfold Gen.projmath.atanh Gen.fmath.atanh_small
      rw [limit_real]
      num_goal
      rw [ite_eq_left h0, Option.getD_some]
    rw [hs]
    exact atanh_small_near h0
  · rw [atanh_exact (not_lt.mp h0) h, sub_self, abs_zero]
    norm_num

theorem atanh_zero : Gen.projmath.atanh (0 : ℝ) = 0 := by
  unfold Gen.projmath.atanh Gen.fmath.atanh_small
  rw [limit_real]
  num_goal
  norm_num

/-- `sinh` is the hyperbolic sine, but for the cut series under `0.1`: `2e-27` at most. -/
theorem sinh_near (x : ℝ) : |Gen.fmath.sinh x - Real.sinh x| ≤ 2e-27 := by
  unfold Gen.fmath.sinh
  rw [limit_real]
  num_goal
  split
  · rename_i h
    rw [estrin_sinh, sinh_eq]
    have a := exp_bound (x := x) (by linarith) (n := 15) (by norm_num)
    have b := exp_bound (x := -x) (by rw [abs_neg]; linarith) (n := 15) (by norm_num)
    rw [abs_neg] at b
    have hx : |x| ^ 15 ≤ (1 / 10) ^ 15 := pow_le_pow_left₀ (abs_nonneg x) h.le 15
    have hc : |x| ^ 15 * ((Nat.succ 15 : ℕ) / ((Nat.factorial 15 : ℕ) * (15 : ℕ)) : ℝ) ≤ 2e-27 := by
      norm_num [Nat.factorial] at hx ⊢
      nlinarith
    have a' := abs_le.mp (a.trans hc)
    have b' := abs_le.mp (b.trans hc)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at a' b'
    norm_num at a' b'
    rw [abs_le]
    constructor <;> ring_nf at a' b' ⊢ <;> linarith [a'.1, a'.2, b'.1, b'.2]
  · norm_num

/-! ## The isometric latitude

`iso e φ = artanh (sin φ) - e artanh (e sin φ)`, the ordinate of the Mercator projection. -/

noncomputable def shift (e φ : ℝ) : ℝ := e * artanh (e * sin φ)
noncomputable def iso (e φ : ℝ) : ℝ := artanh (sin φ) - shift e φ

theorem e_sin_lt {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (φ : ℝ) : |e * sin φ| < 1 := by
  rw [abs_mul, abs_of_nonneg h0]
  nlinarith [abs_sin_le_one φ, abs_nonneg (sin φ)]

theorem abs_sin_lt_one {φ : ℝ} (h : |φ| < π / 2) : |sin φ| < 1 := not_le.mp (abs_sin_lt h)

/-- What the program adds to the latitude function instead of `shift`. -/
theorem shift_near {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (φ : ℝ) :
    |e * Gen.projmath.atanh (e * sin φ) - shift e φ| ≤ 2e-21 := by
  unfold shift
  rw [← mul_sub, abs_mul, abs_of_nonneg h0]
  nlinarith [atanh_near (e_sin_lt h0 h1 φ), abs_nonneg (Gen.projmath.atanh (e * sin φ) - artanh (e * sin φ))]

theorem hasDerivAt_shift {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (φ : ℝ) :
    HasDerivAt (shift e) (e ^ 2 * cos φ / (1 - e ^ 2 * sin φ ^ 2)) φ := by
  have := ((hasDerivAt_artanh (e_sin_lt h0 h1 φ)).comp φ ((hasDerivAt_sin φ).const_mul e)).const_mul e
  refine this.congr_deriv ?_
  rw [mul_pow]
  ring

theorem denom_pos {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (φ : ℝ) :
    0 < 1 - e ^ 2 ∧ 1 - e ^ 2 ≤ 1 - e ^ 2 * sin φ ^ 2 := by
  constructor <;> nlinarith [sin_sq_le_one φ, sq_nonneg e]

/-- One round of the fixed-point iterations moves the latitude by at most `e²/(1-e²)` of the error it had. -/
theorem shift_lipschitz {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (a b : ℝ) :
    |shift e a - shift e b| ≤ e ^ 2 / (1 - e ^ 2) * |a - b| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := e ^ 2 / (1 - e ^ 2))
    (fun t _ => (hasDerivAt_shift h0 h1 t).hasDerivWithinAt) (fun t _ => ?_) (Set.mem_univ b) (Set.mem_univ a)
  · simpa only [Real.norm_eq_abs] using this
  · obtain ⟨p, q⟩ := denom_pos h0 h1 t
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (p.trans_le q), abs_of_nonneg (sq_nonneg e)]
    apply div_le_div₀ (sq_nonneg e) _ p q
    nlinarith [abs_cos_le_one t, sq_nonneg e]

theorem hasDerivAt_iso {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) {φ : ℝ} (h : |φ| < π / 2) :
    HasDerivAt (iso e) ((1 - e ^ 2) / (cos φ * (1 - e ^ 2 * sin φ ^ 2))) φ := by
  have hc := cos_pos' h
  obtain ⟨p, q⟩ := denom_pos h0 h1 φ
  have hd := p.trans_le q
  have := ((hasDerivAt_artanh (abs_sin_lt_one h)).comp φ (hasDerivAt_sin φ)).sub (hasDerivAt_shift h0 h1 φ)
  refine this.congr_deriv ?_
  have hs : sin φ ^ 2 = 1 - cos φ ^ 2 := by linarith [sin_sq_add_cos_sq φ]
  rw [hs] at hd ⊢
  have h2 : 1 - (1 - cos φ ^ 2) = cos φ ^ 2 := by ring
  rw [h2]
  field_simp
  ring

/-- Two latitudes are at most `1 / (1 - e²)` times as far as their isometric latitudes. -/
theorem iso_expands {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) {a b : ℝ} (ha : |a| < π / 2) (hb : |b| < π / 2) :
    (1 - e ^ 2) * |a - b| ≤ |iso e a - iso e b| := by
  have mono : MonotoneOn (fun t => iso e t - (1 - e ^ 2) * t) (Set.Ioo (-(π / 2)) (π / 2)) := by
    have hd : ∀ t ∈ Set.Ioo (-(π / 2)) (π / 2), HasDerivAt (fun t => iso e t - (1 - e ^ 2) * t)
        ((1 - e ^ 2) / (cos t * (1 - e ^ 2 * sin t ^ 2)) - (1 - e ^ 2) * 1) t := fun t ht =>
      (hasDerivAt_iso h0 h1 (abs_lt.mpr ht)).sub ((hasDerivAt_id t).const_mul _)
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hd t ht).deriv, mul_one, sub_nonneg]
      obtain ⟨p, q⟩ := denom_pos h0 h1 t
      have hc := cos_pos' (abs_lt.mpr ht)
      rw [le_div_iff₀ (mul_pos hc (p.trans_le q))]
      have : cos t * (1 - e ^ 2 * sin t ^ 2) ≤ 1 := by
        nlinarith [cos_le_one t, p.trans_le q, mul_nonneg (sq_nonneg e) (sq_nonneg (sin t))]
      nlinarith
  obtain ⟨p, -⟩ := denom_pos h0 h1 0
  rcases le_total a b with h | h
  · have := mono (abs_lt.mp ha) (abs_lt.mp hb) h
    simp only at this
    rw [abs_sub_comm a, abs_sub_comm (iso e a), abs_of_nonneg (sub_nonneg.mpr h)]
    exact le_trans (by linarith) (le_abs_self _)
  · have := mono (abs_lt.mp hb) (abs_lt.mp ha) h
    simp only at this
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact le_trans (by linarith) (le_abs_self _)

/-! ## `tsfn` -/

theorem tan_quarter {φ : ℝ} (h : |φ| < π / 2) : tan (π / 4 - φ / 2) = exp (-artanh (sin φ)) := by
  have hc := cos_pos' h
  have hs := abs_lt.mp (abs_sin_lt_one h)
  rw [exp_neg, exp_artanh hs, ← sqrt_inv, inv_div,
    show (1 - sin φ) / (1 + sin φ) = (cos φ / (1 + sin φ)) ^ 2 by
      have : 1 + sin φ ≠ 0 := by linarith
      field_simp; linarith [sin_sq_add_cos_sq φ],
    sqrt_sq (div_nonneg hc.le (by linarith))]
  have h1 : cos φ = sin (2 * (π / 4 - φ / 2)) := by rw [← sin_pi_div_two_sub]; congr 1; ring
  have h2 : 1 + sin φ = 2 * cos (π / 4 - φ / 2) ^ 2 := by
    rw [← cos_pi_div_two_sub, show π / 2 - φ = 2 * (π / 4 - φ / 2) by ring, cos_two_mul]; ring
  have := abs_lt.mp h
  have h3 : 0 < cos (π / 4 - φ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [h1, h2, sin_two_mul, tan_eq_sin_div_cos]
  field_simp

/-- `tsfn`, over `ℝ`, is `tan(π/4 - φ/2) exp(e atanh(e sin φ))`: its two branches agree. -/
theorem tsfn_eq {e φ : ℝ} (h : |φ| < π / 2) :
    Gen.projmath.tsfn φ (sin φ) e = exp (e * Gen.projmath.atanh (e * sin φ)) * tan (π / 4 - φ / 2) := by
  have hc := cos_pos' h
  have hs := abs_lt.mp (abs_sin_lt_one h)
  have h1 : tan (π / 4 - φ / 2) = cos φ / (1 + sin φ) := by
    rw [tan_quarter h, exp_neg, exp_artanh hs, ← sqrt_inv, inv_div,
      show (1 - sin φ) / (1 + sin φ) = (cos φ / (1 + sin φ)) ^ 2 by
        have : 1 + sin φ ≠ 0 := by linarith
        field_simp; linarith [sin_sq_add_cos_sq φ],
      sqrt_sq (div_nonneg hc.le (by linarith))]
  unfold Gen.projmath.tsfn
  num_goal
  rw [h1]
  split
  · rfl
  · congr 1
    have : 1 + sin φ ≠ 0 := by linarith
    field_simp
    linarith [sin_sq_add_cos_sq φ]

/-- `ln tsfn` is minus the isometric latitude, to `2e-21`: `tsfn` is the radius of the conformal cones. -/
theorem log_tsfn {e φ : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (h : |φ| < π / 2) :
    0 < Gen.projmath.tsfn φ (sin φ) e ∧ |log (Gen.projmath.tsfn φ (sin φ) e) + iso e φ| ≤ 2e-21 := by
  rw [tsfn_eq h, tan_quarter h, ← exp_add, log_exp]
  refine ⟨exp_pos _, ?_⟩
  have := shift_near h0 h1 φ
  unfold iso
  rwa [show e * Gen.projmath.atanh (e * sin φ) + -artanh (sin φ) + (artanh (sin φ) - shift e φ) =
    e * Gen.projmath.atanh (e * sin φ) - shift e φ by ring]

/-- The copy of `tsfn` in `lcc.rs` is the same function. -/
theorem lcc_tsfn (φ s e : ℝ) : Gen.lcc.tsfn φ s e = Gen.projmath.tsfn φ s e := rfl

theorem lcc_msfn (s c es : ℝ) : Gen.lcc.msfn s c es = Gen.projmath.msfn s c es := rfl

/-- `msfn` is the radius of the parallel over the semi-major axis: `cos φ / √(1 - e² sin² φ)`, between `0` and `1`. -/
theorem msfn_mem {e φ : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (h : |φ| < π / 2) :
    0 < Gen.projmath.msfn (sin φ) (cos φ) (e ^ 2) ∧ Gen.projmath.msfn (sin φ) (cos φ) (e ^ 2) ≤ 1 := by
  obtain ⟨p, q⟩ := denom_pos h0 h1 φ
  have hc := cos_pos' h
  unfold Gen.projmath.msfn
  num_goal
  rw [mul_assoc, ← sq]
  have hd : 0 < 1 - e ^ 2 * sin φ ^ 2 := p.trans_le q
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  apply le_sqrt_of_sq_le
  nlinarith [sin_sq_add_cos_sq φ, sq_nonneg (sin φ)]

/-! ## `sinhpsi2tanphi` and `phi2`: Newton's method for the latitude -/

/-- The value the loop compares with `taup`, and its step. -/
noncomputable def taupa (e τ : ℝ) : ℝ :=
  √(1 + Gen.fmath.sinh (e * Gen.projmath.atanh (e * τ / √(1 + τ * τ))) *
    Gen.fmath.sinh (e * Gen.projmath.atanh (e * τ / √(1 + τ * τ)))) * τ -
  Gen.fmath.sinh (e * Gen.projmath.atanh (e * τ / √(1 + τ * τ))) * √(1 + τ * τ)

noncomputable def dtau (taup e τ : ℝ) : ℝ :=
  (taup - taupa e τ) * (1 + (1 - e * e) * (τ * τ)) / ((1 - e * e) * √(1 + τ * τ) * √(1 + taupa e τ * taupa e τ))

/-- `1.5e-9`, the precision asked, over the larger of `1` and `|taup|`. -/
theorem tol_real : √(Num.epsilon : ℝ) / 10.0 = 2 ^ (-27 : ℤ) / 5 ∧ 2 / √(Num.epsilon : ℝ) = 2 ^ 27 := by
  have h : √(Num.epsilon : ℝ) = 2 ^ (-26 : ℤ) := by
    show √((2 : ℝ) ^ (-52 : ℤ)) = 2 ^ (-26 : ℤ)
    rw [show (2 : ℝ) ^ (-52 : ℤ) = (2 ^ (-26 : ℤ)) ^ 2 by norm_num]
    exact sqrt_sq (by positivity)
  rw [h]
  constructor <;> norm_num

/-- `sinhpsi2tanphi` answers only after a Newton step under the tolerance: never by running out of its five
rounds, which is an error. -/
theorem sinhpsi_exit {taup e r : ℝ} (hbig : |if 70 < |taup| then taup * exp (e * Gen.projmath.atanh e) else
      taup / (1 - e * e)| < 2 ^ 27) (h : sinhpsi2tanphi taup e = .ok r) :
    ∃ τ, r = τ + dtau taup e τ ∧ |dtau taup e τ| < 2 ^ (-27 : ℤ) / 5 * max 1 |taup| := by
  unfold sinhpsi2tanphi at h
  num_at h
  rw [show (70.0 : ℝ) = 70 by norm_num, tol_real.1, tol_real.2] at h
  rw [ite_eq_right (not_not.mpr hbig)] at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size] at h
  split at h
  · cases h
  rename_i v hv
  simp only [Except.ok.injEq] at h
  subst h
  refine forIn_rule _ (fun n b => (n : ℤ) = Rs.loopFuel - 5 + b.2 ∧ 0 ≤ b.2)
    (fun b => ∃ τ, b.1 = τ + dtau taup e τ ∧ |dtau taup e τ| < 2 ^ (-27 : ℤ) / 5 * max 1 |taup|) ?_ ?_ ?_ _ _ _ ?_ hv
  · intro n a b b' hI hf
    split at hf
    · cases hf
    rename_i hi
    split at hf
    · cases hf
    simp only [Except.ok.injEq, ForInStep.yield.injEq] at hf
    subst hf
    simp only
    push_cast at hI
    omega
  · intro n a b b' hI hf
    split at hf
    · cases hf
    split at hf
    · rename_i hs
      simp only [Except.ok.injEq, ForInStep.done.injEq] at hf
      subst hf
      exact ⟨b.1, rfl, not_le.mp hs⟩
    · cases hf
  · intro b hI
    simp only [Rs.loopFuel] at hI
    omega
  · simp [Rs.loopFuel]

theorem arsinh_lipschitz (a b : ℝ) : |arsinh a - arsinh b| ≤ |a - b| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun t _ => (hasDerivAt_arsinh t).hasDerivWithinAt) (fun t _ => ?_) (Set.mem_univ b) (Set.mem_univ a)
  · simpa only [Real.norm_eq_abs, one_mul] using this
  · rw [norm_inv, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
    exact inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by nlinarith [sq_nonneg t]))

/-- `taupa` is `sinh` of the isometric latitude of `atan τ`, to `3e-21`. -/
theorem taupa_iso {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (τ : ℝ) :
    ∃ σ, taupa e τ = Real.sinh (artanh (sin (arctan τ)) - σ) ∧ |σ - shift e (arctan τ)| ≤ 3e-21 ∧
      Real.cosh (artanh (sin (arctan τ))) = √(1 + τ * τ) := by
  have hs : sin (arctan τ) = τ / √(1 + τ * τ) := by rw [sin_arctan, sq]
  have hφ : |arctan τ| < π / 2 := abs_lt.mpr ⟨neg_pi_div_two_lt_arctan τ, arctan_lt_pi_div_two τ⟩
  have hm := abs_lt.mp (abs_sin_lt_one hφ)
  have hq : 0 < √(1 + τ * τ) := sqrt_pos.mpr (by nlinarith [mul_self_nonneg τ])
  have hc : cos (arctan τ) = 1 / √(1 + τ * τ) := by rw [cos_arctan, sq]
  have h2 : √(1 - sin (arctan τ) ^ 2) = 1 / √(1 + τ * τ) := by
    rw [show 1 - sin (arctan τ) ^ 2 = cos (arctan τ) ^ 2 by linarith [sin_sq_add_cos_sq (arctan τ)], hc]
    exact sqrt_sq (by positivity)
  have hsi : Real.sinh (artanh (sin (arctan τ))) = τ := by
    rw [sinh_artanh hm, h2, hs]; field_simp
  have hco : Real.cosh (artanh (sin (arctan τ))) = √(1 + τ * τ) := by
    rw [cosh_artanh hm, h2]; field_simp
  refine ⟨arsinh (Gen.fmath.sinh (e * Gen.projmath.atanh (e * sin (arctan τ)))), ?_, ?_, hco⟩
  · unfold taupa
    rw [Real.sinh_sub, hsi, hco, Real.sinh_arsinh, Real.cosh_arsinh, hs]
    simp only [mul_div_assoc, sq]
    ring
  · have a := shift_near h0 h1 (arctan τ)
    have b := arsinh_lipschitz (Gen.fmath.sinh (e * Gen.projmath.atanh (e * sin (arctan τ))))
      (Real.sinh (e * Gen.projmath.atanh (e * sin (arctan τ))))
    rw [arsinh_sinh] at b
    have c := b.trans (sinh_near _)
    have := abs_add_le (arsinh (Gen.fmath.sinh (e * Gen.projmath.atanh (e * sin (arctan τ)))) -
      e * Gen.projmath.atanh (e * sin (arctan τ))) (e * Gen.projmath.atanh (e * sin (arctan τ)) - shift e (arctan τ))
    rw [sub_add_sub_cancel] at this
    refine this.trans ((add_le_add c a).trans ?_)
    norm_num

theorem shift_le {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (φ : ℝ) : |shift e φ| ≤ e * artanh e := by
  have h := abs_lt.mp (e_sin_lt h0 h1 φ)
  have hs := abs_le.mp (abs_sin_le_one φ)
  have hodd : artanh (-e) = -artanh e := by
    rw [artanh_eq_half_log ⟨by linarith, by linarith⟩, artanh_eq_half_log ⟨by linarith, by linarith⟩, ← mul_neg,
      ← log_inv, inv_div]
    congr 3
    ring
  unfold shift
  rw [abs_mul, abs_of_nonneg h0]
  apply mul_le_mul_of_nonneg_left _ h0
  rw [abs_le, ← hodd]
  exact ⟨artanh_le_artanh (by linarith) h.2 (by nlinarith), artanh_le_artanh h.1 h1 (by nlinarith)⟩

/-- A latitude at which the step is `d` is within `(|d| exp(e artanh e) + 5e-21) / (1 - e²)` of the true one, up to a
factor `1 + 1e-20`. -/
theorem residual {taup e τ φ : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (hφ : |φ| < π / 2) (ht : |arsinh taup - iso e φ| ≤ 2e-21) :
    (1 - e ^ 2) * |arctan τ - φ| ≤ |dtau taup e τ| * exp (e * artanh e + 3e-21) + 5e-21 := by
  have hτ : |arctan τ| < π / 2 := abs_lt.mpr ⟨neg_pi_div_two_lt_arctan τ, arctan_lt_pi_div_two τ⟩
  obtain ⟨σ, hT, hσ, hco⟩ := taupa_iso h0 h1 τ
  refine (iso_expands h0 h1 hτ hφ).trans ?_
  obtain ⟨p, -⟩ := denom_pos h0 h1 0
  have hq : 0 < √(1 + τ * τ) := sqrt_pos.mpr (by nlinarith [mul_self_nonneg τ])
  have hq2 : √(1 + τ * τ) ^ 2 = 1 + τ * τ := sq_sqrt (by nlinarith [mul_self_nonneg τ])
  have hr : 0 < √(1 + taupa e τ * taupa e τ) := sqrt_pos.mpr (by nlinarith [mul_self_nonneg (taupa e τ)])
  have hd : 0 < 1 + (1 - e ^ 2) * (τ * τ) := by nlinarith [mul_self_nonneg τ, mul_nonneg p.le (mul_self_nonneg τ)]
  -- the residual, from the step
  have h2 : |taup - taupa e τ| =
      |dtau taup e τ| * ((1 - e ^ 2) * √(1 + τ * τ) * √(1 + taupa e τ * taupa e τ) / (1 + (1 - e ^ 2) * (τ * τ))) := by
    have : taup - taupa e τ = dtau taup e τ *
        ((1 - e ^ 2) * √(1 + τ * τ) * √(1 + taupa e τ * taupa e τ) / (1 + (1 - e ^ 2) * (τ * τ))) := by
      unfold dtau
      rw [← sq e]
      field_simp
    conv_lhs => rw [this]
    rw [abs_mul, abs_of_nonneg (a := _ / _) (by positivity)]
  -- `√(1 + taupa²) ≤ √(1 + τ²) exp |σ|`
  have h3 : √(1 + taupa e τ * taupa e τ) ≤ √(1 + τ * τ) * exp (e * artanh e + 3e-21) := by
    have hc : √(1 + taupa e τ * taupa e τ) = Real.cosh (artanh (sin (arctan τ)) - σ) := by
      rw [hT, ← sq, ← Real.cosh_sq', sqrt_sq (Real.cosh_pos _).le]
    have hσ2 : |σ| ≤ e * artanh e + 3e-21 := by
      have := abs_add_le (σ - shift e (arctan τ)) (shift e (arctan τ))
      rw [sub_add_cancel] at this
      linarith [shift_le h0 h1 (arctan τ)]
    rw [hc, ← hco, Real.cosh_eq, Real.cosh_eq, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [add_mul]
    have := abs_le.mp hσ2
    apply add_le_add
    · rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    · rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have h4 : (1 - e ^ 2) * √(1 + τ * τ) * √(1 + taupa e τ * taupa e τ) / (1 + (1 - e ^ 2) * (τ * τ)) ≤
      exp (e * artanh e + 3e-21) := by
    rw [div_le_iff₀ hd]
    calc (1 - e ^ 2) * √(1 + τ * τ) * √(1 + taupa e τ * taupa e τ)
        ≤ (1 - e ^ 2) * √(1 + τ * τ) * (√(1 + τ * τ) * exp (e * artanh e + 3e-21)) := by gcongr
      _ = (1 - e ^ 2) * √(1 + τ * τ) ^ 2 * exp (e * artanh e + 3e-21) := by ring
      _ ≤ exp (e * artanh e + 3e-21) * (1 + (1 - e ^ 2) * (τ * τ)) := by
          rw [hq2, mul_comm]
          apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
          nlinarith [sq_nonneg e]
  have h5 : |iso e (arctan τ) - iso e φ| ≤ |taup - taupa e τ| + 5e-21 := by
    have a := arsinh_lipschitz (taupa e τ) taup
    rw [hT, arsinh_sinh, ← hT, abs_sub_comm (taupa e τ)] at a
    have b := abs_add_le (artanh (sin (arctan τ)) - σ - arsinh taup) (σ - shift e (arctan τ))
    rw [show artanh (sin (arctan τ)) - σ - arsinh taup + (σ - shift e (arctan τ)) = iso e (arctan τ) - arsinh taup by
      unfold iso; ring] at b
    have c := abs_add_le (iso e (arctan τ) - arsinh taup) (arsinh taup - iso e φ)
    rw [sub_add_sub_cancel] at c
    linarith
  rw [h2] at h5
  have := mul_le_mul_of_nonneg_left h4 (abs_nonneg (dtau taup e τ))
  linarith

theorem arctan_lipschitz (a b : ℝ) : |arctan a - arctan b| ≤ |a - b| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun t _ => (hasDerivAt_arctan t).hasDerivWithinAt) (fun t _ => ?_) (Set.mem_univ b) (Set.mem_univ a)
  · simpa only [Real.norm_eq_abs, one_mul] using this
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    nlinarith [sq_nonneg t]

/-- When `sinhpsi2tanphi` answers `r` for `sinh ψ`, `atan r` is the latitude whose isometric latitude is `ψ`, to
`stol (1 + exp(e artanh e + 3e-21) / (1 - e²)) + 5e-21 / (1 - e²)`, with `stol = 1.5e-9 max(1, |sinh ψ|)`. -/
theorem sinhpsi_close {taup e r φ : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (hφ : |φ| < π / 2) (ht : |arsinh taup - iso e φ| ≤ 2e-21)
    (hbig : |if 70 < |taup| then taup * exp (e * Gen.projmath.atanh e) else taup / (1 - e * e)| < 2 ^ 27)
    (h : sinhpsi2tanphi taup e = .ok r) :
    |arctan r - φ| ≤ 2 ^ (-27 : ℤ) / 5 * max 1 |taup| * (1 + exp (e * artanh e + 3e-21) / (1 - e ^ 2)) +
      5e-21 / (1 - e ^ 2) := by
  obtain ⟨τ, rfl, hd⟩ := sinhpsi_exit hbig h
  obtain ⟨p, -⟩ := denom_pos h0 h1 0
  have a := arctan_lipschitz (τ + dtau taup e τ) τ
  rw [add_sub_cancel_left] at a
  have b := residual (τ := τ) h0 h1 hφ ht
  have b' : |arctan τ - φ| ≤ (|dtau taup e τ| * exp (e * artanh e + 3e-21) + 5e-21) / (1 - e ^ 2) := by
    rw [le_div_iff₀ p]; linarith
  have c := abs_add_le (arctan (τ + dtau taup e τ) - arctan τ) (arctan τ - φ)
  rw [sub_add_sub_cancel] at c
  have d : (|dtau taup e τ| * exp (e * artanh e + 3e-21) + 5e-21) / (1 - e ^ 2) ≤
      (2 ^ (-27 : ℤ) / 5 * max 1 |taup| * exp (e * artanh e + 3e-21) + 5e-21) / (1 - e ^ 2) := by gcongr
  have f : 2 ^ (-27 : ℤ) / 5 * max 1 |taup| * (1 + exp (e * artanh e + 3e-21) / (1 - e ^ 2)) + 5e-21 / (1 - e ^ 2) =
      2 ^ (-27 : ℤ) / 5 * max 1 |taup| +
        (2 ^ (-27 : ℤ) / 5 * max 1 |taup| * exp (e * artanh e + 3e-21) + 5e-21) / (1 - e ^ 2) := by ring
  rw [f]
  linarith

/-- On the sphere the first value is the answer. -/
theorem sinhpsi_sphere {taup : ℝ} (h : |taup| < 2 ^ 27) : sinhpsi2tanphi taup 0 = .ok taup := by
  have h0 : (if 70 < |taup| then taup * exp (0 * Gen.projmath.atanh 0) else taup / (1 - 0 * 0)) = taup := by
    simp
  have hT : taupa 0 taup = taup := by
    unfold taupa
    have : Gen.fmath.sinh (0 : ℝ) = 0 := by
      unfold Gen.fmath.sinh
      rw [limit_real]
      num_goal
      norm_num
    simp [this]
  have hd : dtau taup 0 taup = 0 := by
    unfold dtau
    rw [hT]
    simp
  have hs : ¬ 2 ^ (-27 : ℤ) / 5 * max 1 |taup| ≤ |dtau taup 0 taup| := by
    rw [hd, abs_zero, not_le]
    positivity
  unfold sinhpsi2tanphi
  num_goal
  rw [show (70.0 : ℝ) = 70 by norm_num, tol_real.1, tol_real.2, h0, ite_eq_right (not_not.mpr h)]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [show (Rs.loopFuel - 0 + 1 - 1) / 1 = 999999 + 1 by rfl, List.range'_succ, List.forIn_cons]
  simp only [bind, Except.bind, pure, Except.pure, OfNat.ofNat_ne_zero, ite_false]
  unfold dtau taupa at hs
  rw [ite_eq_left hs]
  exact congrArg Except.ok (show taup + dtau taup 0 taup = taup by rw [hd, add_zero])

/-- `phi2` inverts `tsfn` on the sphere, exactly. -/
theorem phi2_sphere {φ : ℝ} (h : |φ| < π / 2) (hb : |tan φ| < 2 ^ 27) :
    Gen.projmath.phi2 (Gen.projmath.tsfn φ (sin φ) 0) 0 = .ok φ := by
  have hm := abs_lt.mp h
  have e : (1 / Gen.projmath.tsfn φ (sin φ) 0 - Gen.projmath.tsfn φ (sin φ) 0) / 2 = tan φ := by
    rw [tsfn_eq h, zero_mul, exp_zero, one_mul, tan_quarter h, one_div, ← exp_neg, neg_neg, ← Real.sinh_eq,
      sinh_artanh (abs_lt.mp (abs_sin_lt_one h)), show 1 - sin φ ^ 2 = cos φ ^ 2 by linarith [sin_sq_add_cos_sq φ],
      sqrt_sq (cos_pos' h).le, tan_eq_sin_div_cos]
  unfold Gen.projmath.phi2
  num_goal
  rw [e, sinhpsi_sphere hb]
  simp only
  rw [arctan_tan (by linarith) (by linarith)]

/-- The size of the first Newton value, for `e ≤ 0.9` and `|sinh ψ| ≤ 1e7`, that is up to `89.99999°`. -/
theorem start_small {taup e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 0.9) (h : |taup| ≤ 1e7) :
    |if 70 < |taup| then taup * exp (e * Gen.projmath.atanh e) else taup / (1 - e * e)| < 2 ^ 27 := by
  split
  · have ha := (abs_le.mp (atanh_near (x := e) (by rw [abs_of_nonneg h0]; linarith))).2
    have hb : artanh e ≤ artanh (9 / 10) := artanh_le_artanh (by linarith) (by norm_num) (by linarith)
    have hc : exp (artanh (9 / 10 : ℝ)) ≤ 5 := by
      rw [exp_artanh ⟨by norm_num, by norm_num⟩]
      exact sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hd : (0 : ℝ) ≤ artanh (9 / 10) := artanh_nonneg (by norm_num)
    have hx : exp (e * Gen.projmath.atanh e) ≤ 10 := by
      have h2 : e * Gen.projmath.atanh e ≤ artanh (9 / 10) + 2e-21 := by nlinarith
      refine (exp_le_exp.mpr h2).trans ?_
      rw [exp_add]
      have : exp (2e-21 : ℝ) ≤ 2 := by
        have := exp_bound_div_one_sub_of_interval (x := (2e-21 : ℝ)) (by norm_num) (by norm_num)
        refine this.trans ?_
        norm_num
      nlinarith [exp_pos (artanh (9 / 10 : ℝ)), exp_pos (2e-21 : ℝ)]
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have := mul_le_mul h hx (exp_pos _).le (by norm_num)
    refine this.trans_lt (by norm_num)
  · rename_i hs
    have : (19 / 100 : ℝ) ≤ 1 - e * e := by nlinarith
    have hp : 0 < 1 - e * e := by linarith
    rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    nlinarith [not_lt.mp hs]

/-- When `phi2` answers `φ'` for a `ts` whose logarithm is minus the isometric latitude of `φ`, which `tsfn` gives,
`φ'` is `φ` to `stol (1 + exp(e artanh e + 3e-21) / (1 - e²)) + 5e-21 / (1 - e²)`, with `stol = 1.5e-9 max(1, |sinh ψ|)`. -/
theorem phi2_close {ts e φ φ' : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 0.9) (hφ : |φ| < π / 2) (ht : 0 < ts)
    (hl : |log ts + iso e φ| ≤ 2e-21) (hs : |(1 / ts - ts) / 2| ≤ 1e7) (h : Gen.projmath.phi2 ts e = .ok φ') :
    |φ' - φ| ≤ 2 ^ (-27 : ℤ) / 5 * max 1 |(1 / ts - ts) / 2| *
      (1 + exp (e * artanh e + 3e-21) / (1 - e ^ 2)) + 5e-21 / (1 - e ^ 2) := by
  have e1 : arsinh ((1 / ts - ts) / 2) = -log ts := by
    rw [← arsinh_sinh (-log ts), Real.sinh_eq, neg_neg, exp_neg, exp_log ht, one_div]
  unfold Gen.projmath.phi2 at h
  num_at h
  split at h
  · cases h
  rename_i r hr
  simp only [Except.ok.injEq] at h
  rw [← h]
  refine sinhpsi_close h0 (by norm_num at h1; linarith) hφ ?_ (start_small h0 h1 hs) hr
  rwa [e1, ← abs_neg, neg_sub, sub_neg_eq_add, add_comm]

/-- `phi2` brings the latitude of `tsfn` back, to that bound. -/
theorem phi2_tsfn {e φ φ' : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 0.9) (hφ : |φ| < π / 2)
    (hs : |(1 / Gen.projmath.tsfn φ (sin φ) e - Gen.projmath.tsfn φ (sin φ) e) / 2| ≤ 1e7)
    (h : Gen.projmath.phi2 (Gen.projmath.tsfn φ (sin φ) e) e = .ok φ') :
    |φ' - φ| ≤ 2 ^ (-27 : ℤ) / 5 * max 1 |(1 / Gen.projmath.tsfn φ (sin φ) e - Gen.projmath.tsfn φ (sin φ) e) / 2| *
      (1 + exp (e * artanh e + 3e-21) / (1 - e ^ 2)) + 5e-21 / (1 - e ^ 2) :=
  have := log_tsfn h0 (by norm_num at h1; linarith) hφ
  phi2_close h0 h1 hφ this.1 this.2 hs h

end ProjModel.Gen.projmath

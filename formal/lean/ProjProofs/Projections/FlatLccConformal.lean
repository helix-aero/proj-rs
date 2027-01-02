import ProjProofs.Core.Lcc
import ProjProofs.Core.Merc

/-! # `lcc` on the ellipsoid: conformality of the forward step

The derivatives of the generated `Lcc.fwd_unit`, and the two scales: the meridian and the parallel stay
perpendicular, and their scales differ only by what the cut series of `atanh` leaves (`e^22 / (1 - e^2)`). -/

namespace ProjModel.Gen.lcc

open Real LemmasB projmath Filter Topology

namespace FlatJ5

/-- Derivative of the series kept by `projmath.atanh` under `0.1`. -/
theorem hasDerivAt_atanh {y : ℝ} (h : |y| < 1 / 10) :
    HasDerivAt (fun y : ℝ => Gen.projmath.atanh y) ((1 - y ^ 20) / (1 - y ^ 2)) y := by
  set P : ℝ → ℝ := fun x => x + x^3/3 + x^5/5 + x^7/7 + x^9/9 + x^11/11 + x^13/13 + x^15/15 + x^17/17 + x^19/19 with hP
  have hpoly : HasDerivAt P (1 + y^2 + y^4 + y^6 + y^8 + y^10 + y^12 + y^14 + y^16 + y^18) y := by
    have p : ∀ n : ℕ, HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n : ℝ) + 1)) (y ^ n) y := by
      intro n
      have := (hasDerivAt_pow (n + 1) y).div_const ((n : ℝ) + 1)
      refine this.congr_deriv ?_
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
    have := ((((((((((hasDerivAt_id y).add (p 2)).add (p 4)).add (p 6)).add (p 8)).add (p 10)).add (p 12)).add (p 14)).add (p 16)).add (p 18))
    refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv rfl
    simp only [hP, Pi.add_apply, id]
    norm_num
  have hev : (fun y : ℝ => Gen.projmath.atanh y) =ᶠ[𝓝 y] P := by
    have : ∀ᶠ z : ℝ in 𝓝 y, |z| < 1 / 10 :=
      (continuous_abs.tendsto y).eventually (gt_mem_nhds h)
    filter_upwards [this] with z hz
    have hs : Gen.projmath.atanh z =
        z * (z * z) * Gen.fmath.estrin9 (z * z) (Rs.slice (Gen.fmath.ATANH_TAIL (α := ℝ)) 0 9) + z := by
      unfold Gen.projmath.atanh Gen.fmath.atanh_small
      rw [limit_real]
      num_goal
      rw [ite_eq_left hz, Option.getD_some]
    rw [hs, estrin_atanh]
    simp only [hP]
    ring
  refine (hpoly.congr_of_eventuallyEq hev).congr_deriv ?_
  have : 1 - y ^ 2 ≠ 0 := by
    have := abs_lt.mp h
    nlinarith
  field_simp
  ring

/-- `d ln tsfn / dφ`. -/
noncomputable def dlt (e φ : ℝ) : ℝ :=
  -(1 - e ^ 2 + e ^ 2 * cos φ ^ 2 * (e * sin φ) ^ 20) / (cos φ * (1 - (e * sin φ) ^ 2))

theorem abs_es_lt {e φ : ℝ} (h0 : 0 ≤ e) (h1 : e < 1 / 10) : |e * sin φ| < 1 / 10 := by
  rw [abs_mul, abs_of_nonneg h0]
  exact lt_of_le_of_lt (mul_le_of_le_one_right h0 (abs_sin_le_one φ)) h1

theorem hasDerivAt_tsfn {e φ : ℝ} (h0 : 0 ≤ e) (h1 : e < 1 / 10) (h : |φ| < π / 2) :
    HasDerivAt (fun p => Gen.projmath.tsfn p (sin p) e) (Gen.projmath.tsfn φ (sin φ) e * dlt e φ) φ := by
  have hc := cos_pos' h
  have hs := abs_lt.mp (abs_sin_lt_one h)
  have hx := abs_es_lt (φ := φ) h0 h1
  have hev : (fun p => Gen.projmath.tsfn p (sin p) e) =ᶠ[𝓝 φ]
      fun p => exp (e * Gen.projmath.atanh (e * sin p) - artanh (sin p)) := by
    have : ∀ᶠ z : ℝ in 𝓝 φ, |z| < π / 2 := (continuous_abs.tendsto φ).eventually (gt_mem_nhds h)
    filter_upwards [this] with z hz
    rw [tsfn_eq hz, tan_quarter hz, ← exp_add]
    ring_nf
  have hA := (hasDerivAt_atanh hx).comp φ ((hasDerivAt_sin φ).const_mul e)
  have hB := (hasDerivAt_artanh (abs_sin_lt_one h)).comp φ (hasDerivAt_sin φ)
  have := ((hA.const_mul e).sub hB).exp
  refine (this.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show Gen.projmath.tsfn φ (sin φ) e = exp (e * Gen.projmath.atanh (e * sin φ) - artanh (sin φ)) from
    hev.self_of_nhds]
  simp only [Function.comp_apply, Pi.sub_apply]
  congr 1
  unfold dlt
  have h2 : 1 - sin φ ^ 2 = cos φ ^ 2 := by linarith [sin_sq_add_cos_sq φ]
  have h3 : 1 - (e * sin φ) ^ 2 ≠ 0 := by
    have := abs_lt.mp hx
    nlinarith
  have h4 : cos φ ≠ 0 := hc.ne'
  generalize hw : (e * sin φ) ^ 20 = w
  rw [h2]
  have h5 : 1 - e ^ 2 * sin φ ^ 2 ≠ 0 := by rwa [mul_pow] at h3
  rw [mul_pow]
  field_simp
  rw [show cos φ ^ 2 = 1 - sin φ ^ 2 by linarith [sin_sq_add_cos_sq φ]]
  ring

/-- The easting and the northing of the generated step, in units of `a`. -/
noncomputable def fx (o : Lcc ℝ) (lam phi : ℝ) : ℝ := ((Lcc.fwd_unit o lam phi).toOption.getD (0, 0)).1
noncomputable def fy (o : Lcc ℝ) (lam phi : ℝ) : ℝ := ((Lcc.fwd_unit o lam phi).toOption.getD (0, 0)).2

/-- The radius of the parallel `φ` on the cone. -/
noncomputable def rad (o : Lcc ℝ) (phi : ℝ) : ℝ := o.c * Gen.projmath.tsfn phi (sin phi) o.e ^ o.n

theorem fwd_formula (o : Lcc ℝ) (lam phi : ℝ) (h : |phi| < π / 2 - EPS10) :
    Lcc.fwd_unit o lam phi =
      .ok (o.k0 * (rad o phi * sin (lam * o.n)), o.k0 * (o.rho0 - rad o phi * cos (lam * o.n))) := by
  have off : ¬ |(|phi| - π / 2)| < EPS10 := by
    rw [abs_sub_comm, abs_of_pos (by linarith [eps_pos])]
    linarith
  unfold Lcc.fwd_unit
  num_goal
  rw [ite_eq_right off, lcc_tsfn]
  rfl

theorem fx_eq (o : Lcc ℝ) (lam phi : ℝ) (h : |phi| < π / 2 - EPS10) :
    fx o lam phi = o.k0 * (rad o phi * sin (lam * o.n)) := by
  unfold fx; rw [fwd_formula o lam phi h]; rfl

theorem fy_eq (o : Lcc ℝ) (lam phi : ℝ) (h : |phi| < π / 2 - EPS10) :
    fy o lam phi = o.k0 * (o.rho0 - rad o phi * cos (lam * o.n)) := by
  unfold fy; rw [fwd_formula o lam phi h]; rfl

theorem hasDerivAt_rad (o : Lcc ℝ) (h0 : 0 ≤ o.e) (h1 : o.e < 1 / 10) {phi : ℝ} (h : |phi| < π / 2) :
    HasDerivAt (rad o) (o.n * rad o phi * dlt o.e phi) phi := by
  have ht := tsfn_pos (e := o.e) h
  have := ((hasDerivAt_tsfn h0 h1 h).rpow_const (p := o.n) (Or.inl ht.ne')).const_mul o.c
  refine this.congr_deriv ?_
  unfold rad
  rw [rpow_sub_one ht.ne']
  field_simp

end FlatJ5

open FlatJ5

/-- The four derivatives of the ellipsoidal forward step, off the poles, for `e < 0.1`. -/
theorem Lcc.flat_partials (o : Lcc ℝ) (h0 : 0 ≤ o.e) (h1 : o.e < 1 / 10) (lam phi : ℝ)
    (h : |phi| < π / 2 - EPS10) :
    HasDerivAt (fun l => fx o l phi) (o.k0 * o.n * rad o phi * cos (lam * o.n)) lam ∧
    HasDerivAt (fun l => fy o l phi) (o.k0 * o.n * rad o phi * sin (lam * o.n)) lam ∧
    HasDerivAt (fun p => fx o lam p) (o.k0 * o.n * rad o phi * dlt o.e phi * sin (lam * o.n)) phi ∧
    HasDerivAt (fun p => fy o lam p) (-(o.k0 * o.n * rad o phi * dlt o.e phi * cos (lam * o.n))) phi := by
  have h' : |phi| < π / 2 := by linarith [eps_pos]
  have hl : HasDerivAt (fun l : ℝ => l * o.n) o.n lam := by
    simpa using (hasDerivAt_id lam).mul_const o.n
  have hr := hasDerivAt_rad o h0 h1 h'
  have hev : ∀ᶠ z : ℝ in 𝓝 phi, |z| < π / 2 - EPS10 :=
    (continuous_abs.tendsto phi).eventually (gt_mem_nhds h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (fun l => fx o l phi) = fun l => o.k0 * (rad o phi * sin (l * o.n)) from
      funext fun l => fx_eq o l phi h]
    exact ((hl.sin.const_mul (rad o phi)).const_mul o.k0).congr_deriv (by ring)
  · rw [show (fun l => fy o l phi) = fun l => o.k0 * (o.rho0 - rad o phi * cos (l * o.n)) from
      funext fun l => fy_eq o l phi h]
    exact (((hl.cos.const_mul (rad o phi)).const_sub o.rho0).const_mul o.k0).congr_deriv (by ring)
  · have e : (fun p => fx o lam p) =ᶠ[𝓝 phi] fun p => o.k0 * (rad o p * sin (lam * o.n)) := by
      filter_upwards [hev] with z hz using fx_eq o lam z hz
    exact (((hr.mul_const (sin (lam * o.n))).const_mul o.k0).congr_of_eventuallyEq e).congr_deriv (by ring)
  · have e : (fun p => fy o lam p) =ᶠ[𝓝 phi] fun p => o.k0 * (o.rho0 - rad o p * cos (lam * o.n)) := by
      filter_upwards [hev] with z hz using fy_eq o lam z hz
    exact ((((hr.mul_const (cos (lam * o.n))).const_sub o.rho0).const_mul o.k0).congr_of_eventuallyEq e).congr_deriv
      (by ring)

/-- **Conformality of the Lambert conic on the ellipsoid.** With `u = ∂(x,y)/∂λ`, `v = ∂(x,y)/∂φ`, a parallel scale
`k = |u| √(1 - e² sin² φ) / cos φ` and a meridian scale `h = |v| (1 - e² sin² φ)^{3/2} / (1 - e²)`: `u ⟂ v`, the
orientation is kept, and `h = k (1 + d)` with `0 ≤ d ≤ e^22 / (1 - e²)` (below `2e-24` for a terrestrial ellipsoid). -/
theorem Lcc.flat_conformal (o : Lcc ℝ) (hb : o.Built) (h0 : 0 ≤ o.e) (h1 : o.e < 1 / 10) (lam phi : ℝ)
    (h : |phi| < π / 2 - EPS10) :
    ∃ ux uy vx vy d : ℝ,
      HasDerivAt (fun l => fx o l phi) ux lam ∧ HasDerivAt (fun l => fy o l phi) uy lam ∧
      HasDerivAt (fun p => fx o lam p) vx phi ∧ HasDerivAt (fun p => fy o lam p) vy phi ∧
      ux * vx + uy * vy = 0 ∧ 0 < ux * vy - uy * vx ∧
      0 ≤ d ∧ d ≤ o.e ^ 22 / (1 - o.e ^ 2) ∧
      √(vx ^ 2 + vy ^ 2) * (√(1 - (o.e * sin phi) ^ 2) ^ 3 / (1 - o.e ^ 2)) =
        √(ux ^ 2 + uy ^ 2) * (√(1 - (o.e * sin phi) ^ 2) / cos phi) * (1 + d) := by
  have h' : |phi| < π / 2 := by linarith [eps_pos]
  have hc := cos_pos' h'
  have hx := abs_lt.mp (abs_es_lt (φ := phi) h0 h1)
  have hW : 0 < 1 - (o.e * sin phi) ^ 2 := by nlinarith
  have he : 0 < 1 - o.e ^ 2 := by nlinarith
  obtain ⟨a, b, c, d'⟩ := Lcc.flat_partials o h0 h1 lam phi h
  obtain ⟨hk, hn, hcn⟩ := hb
  have ht := tsfn_pos (e := o.e) h'
  have hK : 0 < o.k0 * o.n * rad o phi := by
    have : o.k0 * o.n * rad o phi = o.k0 * (o.c * o.n) * Gen.projmath.tsfn phi (sin phi) o.e ^ o.n := by
      unfold rad; ring
    rw [this]
    exact mul_pos (mul_pos hk hcn) (rpow_pos_of_pos ht _)
  have hw : 0 ≤ (o.e * sin phi) ^ 20 := by positivity
  have hnum : 0 < 1 - o.e ^ 2 + o.e ^ 2 * cos phi ^ 2 * (o.e * sin phi) ^ 20 := by
    have : 0 ≤ o.e ^ 2 * cos phi ^ 2 * (o.e * sin phi) ^ 20 := by positivity
    linarith
  have hD : dlt o.e phi < 0 := by
    unfold dlt
    rw [neg_div]
    exact neg_neg_of_pos (div_pos hnum (mul_pos hc hW))
  refine ⟨_, _, _, _, o.e ^ 2 * cos phi ^ 2 * (o.e * sin phi) ^ 20 / (1 - o.e ^ 2), a, b, c, d', by ring, ?_, ?_, ?_, ?_⟩
  · have : o.k0 * o.n * rad o phi * cos (lam * o.n) *
          -(o.k0 * o.n * rad o phi * dlt o.e phi * cos (lam * o.n)) -
        o.k0 * o.n * rad o phi * sin (lam * o.n) *
          (o.k0 * o.n * rad o phi * dlt o.e phi * sin (lam * o.n)) =
        (o.k0 * o.n * rad o phi) ^ 2 * -dlt o.e phi := by
      linear_combination (-(o.k0 * o.n * rad o phi) ^ 2 * dlt o.e phi) * sin_sq_add_cos_sq (lam * o.n)
    rw [this]
    exact mul_pos (pow_pos hK 2) (neg_pos.mpr hD)
  · exact div_nonneg (by positivity) he.le
  · refine div_le_div_of_nonneg_right ?_ he.le
    have hs : (o.e * sin phi) ^ 20 ≤ o.e ^ 20 := by
      rw [mul_pow]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [← (show Even 20 by decide).pow_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)
    have hcc : cos phi ^ 2 ≤ 1 := cos_sq_le_one phi
    calc o.e ^ 2 * cos phi ^ 2 * (o.e * sin phi) ^ 20 ≤ o.e ^ 2 * 1 * o.e ^ 20 := by gcongr
      _ = o.e ^ 22 := by ring
  · have hu : √((o.k0 * o.n * rad o phi * cos (lam * o.n)) ^ 2 + (o.k0 * o.n * rad o phi * sin (lam * o.n)) ^ 2) =
        o.k0 * o.n * rad o phi := by
      rw [show (o.k0 * o.n * rad o phi * cos (lam * o.n)) ^ 2 + (o.k0 * o.n * rad o phi * sin (lam * o.n)) ^ 2 =
        (o.k0 * o.n * rad o phi) ^ 2 by
          linear_combination (o.k0 * o.n * rad o phi) ^ 2 * sin_sq_add_cos_sq (lam * o.n), sqrt_sq hK.le]
    have hv : √((o.k0 * o.n * rad o phi * dlt o.e phi * sin (lam * o.n)) ^ 2 +
          (-(o.k0 * o.n * rad o phi * dlt o.e phi * cos (lam * o.n))) ^ 2) =
        o.k0 * o.n * rad o phi * -dlt o.e phi := by
      rw [show (o.k0 * o.n * rad o phi * dlt o.e phi * sin (lam * o.n)) ^ 2 +
          (-(o.k0 * o.n * rad o phi * dlt o.e phi * cos (lam * o.n))) ^ 2 =
        (o.k0 * o.n * rad o phi * -dlt o.e phi) ^ 2 by
          linear_combination (o.k0 * o.n * rad o phi * dlt o.e phi) ^ 2 * sin_sq_add_cos_sq (lam * o.n),
        sqrt_sq (mul_nonneg hK.le (neg_pos.mpr hD).le)]
    rw [hu, hv]
    have h3 : √(1 - (o.e * sin phi) ^ 2) ^ 3 =
        √(1 - (o.e * sin phi) ^ 2) * (1 - (o.e * sin phi) ^ 2) := by
      rw [pow_succ, sq_sqrt hW.le, mul_comm]
    rw [h3]
    unfold dlt
    generalize √(1 - (o.e * sin phi) ^ 2) = s
    generalize (o.e * sin phi) ^ 20 = w
    have h4 := hW.ne'
    have h5 := he.ne'
    have h6 := hc.ne'
    generalize (o.e * sin phi) ^ 2 = z at h4 ⊢
    field_simp

/-- From the parameters: every accepted cone with `e < 0.1` has on its first standard parallel a parallel arc
`|∂(x,y)/∂λ| = k0 msfn(φ₁)`, `msfn` being the radius of the parallel over `a` (and on the second one when they differ):
the point scale there is `k0`, in every longitude. -/
theorem Lcc.flat_standard_parallel_scale (ell : Gen.ellipsoid.Ellipsoid ℝ) (h0 : 0 ≤ ell.e) (h1 : ell.e < 1 / 10)
    (hes : ell.es = ell.e ^ 2) (lam0 phi0 phi1 phi2 k0 : ℝ) (hk : 0 < k0) (L : Lcc ℝ)
    (ok : Lcc.from_radians ell lam0 phi0 phi1 phi2 k0 = .ok L) (lam phi : ℝ) (h : |phi| < π / 2 - EPS10)
    (hstd : phi = phi1 ∨ (phi = phi2 ∧ EPS10 ≤ |phi1 - phi2|)) :
    ∃ ux uy : ℝ, HasDerivAt (fun l => fx L l phi) ux lam ∧ HasDerivAt (fun l => fy L l phi) uy lam ∧
      √(ux ^ 2 + uy ^ 2) = k0 * projmath.msfn (sin phi) (cos phi) ell.es := by
  obtain ⟨hb, hkL, heL, m1, m2, -⟩ := Lcc.from_radians_spec ell h0 hes lam0 phi0 phi1 phi2 k0 hk L ok
  have hm : L.n * (L.c * projmath.tsfn phi (sin phi) ell.e ^ L.n) =
      projmath.msfn (sin phi) (cos phi) ell.es := by
    rcases hstd with rfl | ⟨rfl, hd⟩
    · exact m1
    · exact m2 hd
  obtain ⟨a, b, -, -⟩ := Lcc.flat_partials L (heL ▸ h0) (heL ▸ h1) lam phi h
  refine ⟨_, _, a, b, ?_⟩
  have h' : |phi| < π / 2 := by linarith [eps_pos]
  have ht := tsfn_pos (e := L.e) h'
  have hK : 0 < L.k0 * L.n * rad L phi := by
    have : L.k0 * L.n * rad L phi = L.k0 * (L.c * L.n) * projmath.tsfn phi (sin phi) L.e ^ L.n := by
      unfold rad; ring
    rw [this]
    exact mul_pos (mul_pos hb.k0 hb.c) (rpow_pos_of_pos ht _)
  rw [show (L.k0 * L.n * rad L phi * cos (lam * L.n)) ^ 2 + (L.k0 * L.n * rad L phi * sin (lam * L.n)) ^ 2 =
    (L.k0 * L.n * rad L phi) ^ 2 by
      linear_combination (L.k0 * L.n * rad L phi) ^ 2 * sin_sq_add_cos_sq (lam * L.n), sqrt_sq hK.le, ← hm, ← hkL]
  unfold rad
  rw [heL]
  ring

end ProjModel.Gen.lcc

namespace ProjModel.Gen.merc

open Real LemmasB projmath lcc.FlatJ5

/-- **Conformality of the ellipsoidal Mercator.** `x` depends on the longitude alone, `y` on the latitude alone, and the
meridian scale is the parallel scale times `1 + d`, `0 ≤ d ≤ e^22 / (1 - e²)`. -/
theorem Mercator.flat_conformal (o : Mercator ℝ) (e : ℝ) (hm : o.model = Gen.merc.Model.Ellipsoid e) (h0 : 0 ≤ e)
    (h1 : e < 1 / 10) (hk : 0 < o.k0) (lam phi : ℝ) (h : |phi| < π / 2) :
    ∃ vy d : ℝ,
      HasDerivAt (fun l => (Mercator.fwd_unit o l phi).1) o.k0 lam ∧
      HasDerivAt (fun p => (Mercator.fwd_unit o lam p).2) vy phi ∧
      (∀ p, (Mercator.fwd_unit o lam p).1 = o.k0 * lam) ∧ (∀ l, (Mercator.fwd_unit o l phi).2 = (Mercator.fwd_unit o lam phi).2) ∧
      0 ≤ d ∧ d ≤ e ^ 22 / (1 - e ^ 2) ∧
      vy * (√(1 - (e * sin phi) ^ 2) ^ 3 / (1 - e ^ 2)) = o.k0 * (√(1 - (e * sin phi) ^ 2) / cos phi) * (1 + d) := by
  have hc := cos_pos' h
  have hx := abs_es_lt (φ := phi) h0 h1
  have hx' := abs_lt.mp hx
  have hW : 0 < 1 - (e * sin phi) ^ 2 := by nlinarith
  have he : 0 < 1 - e ^ 2 := by nlinarith
  have fx : ∀ l p, (Mercator.fwd_unit o l p).1 = o.k0 * l := by intro l p; rfl
  have fy : ∀ l p, (Mercator.fwd_unit o l p).2 =
      o.k0 * (arsinh (sin p / cos p) - e * Gen.projmath.atanh (e * sin p)) := by
    intro l p; unfold Mercator.fwd_unit; rw [hm]; rfl
  have hT : HasDerivAt (fun p => arsinh (sin p / cos p)) (1 / cos phi) phi := by
    have := (hasDerivAt_tan hc.ne').arsinh
    rw [show (fun p => arsinh (sin p / cos p)) = fun p => arsinh (tan p) from
      funext fun p => by rw [tan_eq_sin_div_cos]]
    refine this.congr_deriv ?_
    have h2 : 1 + tan phi ^ 2 = (cos phi)⁻¹ ^ 2 := by
      rw [inv_pow, ← inv_one_add_tan_sq hc.ne', inv_inv]
    rw [h2, sqrt_sq (inv_nonneg.mpr hc.le), inv_inv, smul_eq_mul]
    field_simp
  have hA := ((hasDerivAt_atanh hx).comp phi ((hasDerivAt_sin phi).const_mul e)).const_mul e
  have hy : HasDerivAt (fun p => (Mercator.fwd_unit o lam p).2) (o.k0 * -dlt e phi) phi := by
    rw [show (fun p => (Mercator.fwd_unit o lam p).2) =
      fun p => o.k0 * (arsinh (sin p / cos p) - e * Gen.projmath.atanh (e * sin p)) from funext fun p => fy lam p]
    refine ((hT.sub hA).const_mul o.k0).congr_deriv ?_
    congr 1
    unfold dlt
    have h3 : 1 - e ^ 2 * sin phi ^ 2 ≠ 0 := by rw [← mul_pow]; exact hW.ne'
    have h4 := hc.ne'
    generalize hw : (e * sin phi) ^ 20 = w
    rw [mul_pow]
    field_simp
    rw [show cos phi ^ 2 = 1 - sin phi ^ 2 by linarith [sin_sq_add_cos_sq phi]]
    ring
  refine ⟨_, e ^ 2 * cos phi ^ 2 * (e * sin phi) ^ 20 / (1 - e ^ 2), ?_, hy, fun p => fx lam p,
    fun l => by rw [fy, fy], ?_, ?_, ?_⟩
  · rw [show (fun l => (Mercator.fwd_unit o l phi).1) = fun l => o.k0 * l from funext fun l => fx l phi]
    simpa using (hasDerivAt_id lam).const_mul o.k0
  · exact div_nonneg (by positivity) he.le
  · refine div_le_div_of_nonneg_right ?_ he.le
    have hs : (e * sin phi) ^ 20 ≤ e ^ 20 := by
      rw [mul_pow]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [← (show Even 20 by decide).pow_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)
    have hcc : cos phi ^ 2 ≤ 1 := cos_sq_le_one phi
    calc e ^ 2 * cos phi ^ 2 * (e * sin phi) ^ 20 ≤ e ^ 2 * 1 * e ^ 20 := by gcongr
      _ = e ^ 22 := by ring
  · have h3 : √(1 - (e * sin phi) ^ 2) ^ 3 = √(1 - (e * sin phi) ^ 2) * (1 - (e * sin phi) ^ 2) := by
      rw [pow_succ, sq_sqrt hW.le, mul_comm]
    rw [h3]
    unfold dlt
    generalize √(1 - (e * sin phi) ^ 2) = s
    generalize (e * sin phi) ^ 20 = w
    have h4 := hW.ne'
    have h5 := he.ne'
    have h6 := hc.ne'
    generalize (e * sin phi) ^ 2 = z at h4 ⊢
    field_simp


end ProjModel.Gen.merc

import ProjProofs.LemmasC
import ProjModel.Gen.engine.cart_batch.s01

/-! # The rows of the `cart` batch -/

namespace ProjModel.Gen.engine.cart_batch
open LotC ellipsoid

private theorem q6_arg (r lam : ℝ) (hr : 0 < r) (h : lam ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg ⟨r * Real.cos lam, r * Real.sin lam⟩ = lam := by
  have e : (⟨r * Real.cos lam, r * Real.sin lam⟩ : ℂ) = r * (Complex.cos lam + Complex.sin lam * Complex.I) := by
    apply Complex.ext <;>
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  rw [e, Complex.arg_mul_cos_add_sin_mul_I hr h]

/-- A row at height zero is on the ellipsoid, and at every height the inverse row finds the longitude back, for a
point that is not on the axis. -/
theorem q6_cart_rows (e : Ellipsoid ℝ) (ha : 0 < e.a) (h0 : 0 ≤ e.es) (h1 : e.es < 1) (hr : e.ra = 1 / e.a)
    (lam phi h : ℝ) (hl : lam ∈ Set.Ioc (-Real.pi) Real.pi) (hp : |phi| < Real.pi / 2)
    (hh : 0 < e.a / √(1 - e.es * Real.sin phi ^ 2) + h) :
    (let p := Forward.point ⟨e⟩ lam phi 0;
      (p.1 ^ 2 + p.2.1 ^ 2) / e.a ^ 2 + p.2.2 ^ 2 / (e.a ^ 2 * (1 - e.es)) = 1) ∧
    (let p := Forward.point ⟨e⟩ lam phi h;
      (Inverse.point ⟨e⟩ p.1 p.2.1 p.2.2).1 = lam) := by
  have form : ∀ h : ℝ, Forward.point ⟨e⟩ lam phi h =
      ((e.a / √(1 - e.es * Real.sin phi ^ 2) + h) * Real.cos phi * Real.cos lam,
        (e.a / √(1 - e.es * Real.sin phi ^ 2) + h) * Real.cos phi * Real.sin lam,
        (e.a / √(1 - e.es * Real.sin phi ^ 2) * (1 - e.es) + h) * Real.sin phi) := by
    intro h
    simp only [Forward.point, geodetic_to_cartesian, Ellipsoid.es', Ellipsoid.a', num_eq, num_sin, num_cos, num_sqrt, num_mul,
      num_sub, num_add, zero_lit, one_lit]
    split_ifs with hz
    · simp [hz]
    · rw [show e.es * Real.sin phi * Real.sin phi = e.es * Real.sin phi ^ 2 by ring]
  refine ⟨?_, ?_⟩
  · intro p
    have hq : p = _ := form 0
    rw [hq]
    have s2 := Real.sin_sq_add_cos_sq phi
    have l2 := Real.sin_sq_add_cos_sq lam
    have hw : 0 < 1 - e.es * Real.sin phi ^ 2 := by
      have := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one phi) h0
      linarith
    have hb : 0 < 1 - e.es := by linarith
    simp only [add_zero]
    obtain ⟨w, hwdef⟩ : ∃ w, w = √(1 - e.es * Real.sin phi ^ 2) := ⟨_, rfl⟩
    have hw0 : 0 < w := by rw [hwdef]; exact Real.sqrt_pos.mpr hw
    have hw2 : w ^ 2 = 1 - e.es * Real.sin phi ^ 2 := by rw [hwdef]; exact Real.sq_sqrt hw.le
    rw [← hwdef]
    field_simp
    rw [hw2]
    linear_combination Real.cos phi ^ 2 * l2 + s2
  · intro p
    have hq : p = _ := form h
    have hc := Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hp).1, (abs_lt.mp hp).2⟩
    have step : (Inverse.point ⟨e⟩ p.1 p.2.1 p.2.2).1 = Complex.arg ⟨p.1 * e.ra, p.2.1 * e.ra⟩ := rfl
    rw [step, hq]
    simp only
    have hra : 0 < e.ra := by rw [hr]; positivity
    convert q6_arg ((e.a / √(1 - e.es * Real.sin phi ^ 2) + h) * Real.cos phi * e.ra) lam (by positivity) hl using 3 <;> ring

end ProjModel.Gen.engine.cart_batch

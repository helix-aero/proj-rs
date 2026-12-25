import ProjProofs.LemmasB
import ProjModel.Gen.projections.geos.s01

/-! # `geos`: the view from a geostationary satellite -/

namespace ProjModel.Gen.projections.geos

open Real LemmasB

/-- What `build` stores: `rp = b / a` (`1` on the sphere), `h > 0` the height over the radius. -/
structure Geos.Built (o : Geos ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  sphere : o.ellips = false → r = 1
  radius_p : o.radius_p = r
  radius_p2 : o.radius_p2 = r ^ 2
  radius_p_inv2 : o.radius_p_inv2 = 1 / r ^ 2
  h : 0 < o.radius_g_1
  radius_g : o.radius_g = 1 + o.radius_g_1
  c : o.c = o.radius_g * o.radius_g - 1

/-- The satellite sees a point of the ellipsoid along a line that meets it twice: the first solution is the point when
the point is on the near side, which is the visibility test of the forward. -/
theorem near_root {g vx vy vz2 : ℝ} (hg : 1 < g) (hon : vx ^ 2 + vy ^ 2 + vz2 = 1) (hz : 0 ≤ vz2) (hv : 0 < g - vx)
    (hsee : 0 ≤ (g - vx) * vx - vy ^ 2 - vz2) (A : ℝ) (hA : A = (vy / (g - vx)) ^ 2 + vz2 / (g - vx) ^ 2 + 1) :
    0 ≤ (2 * g) ^ 2 - 4 * A * (g * g - 1) ∧ (2 * g - √((2 * g) ^ 2 - 4 * A * (g * g - 1))) / (2 * A) = g - vx := by
  have hA' : A * (g - vx) ^ 2 = 1 - 2 * g * vx + g ^ 2 := by
    rw [hA]; field_simp; linear_combination hon
  have hsee' : 0 ≤ g * vx - 1 := by linarith
  have hd : (2 * g) ^ 2 - 4 * A * (g * g - 1) = (2 * (g * vx - 1) / (g - vx)) ^ 2 := by
    rw [div_pow, eq_div_iff (by positivity)]
    linear_combination -(4 * (g * g - 1)) * hA'
  have hAp : 0 < A := by rw [hA]; positivity
  rw [hd]
  refine ⟨sq_nonneg _, ?_⟩
  rw [sqrt_sq (by positivity)]
  field_simp
  linear_combination -hA'

/-- On the ellipsoid every point the forward accepts comes back, for both sweep axes. On the sphere the forward has no
visibility test: the round trip needs `g cos φ cos λ ≥ 1`. -/
theorem Geos.round_trip (self : Geos ℝ) (rp : ℝ) (hb : self.Built rp) (lam phi x y : ℝ) (h1 : -π < lam) (h2 : lam ≤ π)
    (hp : |phi| < π / 2) (see : self.ellips = false → 1 ≤ self.radius_g * (cos phi * cos lam))
    (ok : Geos.forward self lam phi = .ok (x, y)) : Geos.inverse self x y = .ok (lam, phi) := by
  obtain ⟨hrp, hsph, e1, e2, e3, hh, e4, e5⟩ := hb
  have hg : 1 < self.radius_g := by linarith
  have hm := abs_lt.mp hp
  have hcos := cos_pos' hp
  -- the point, `ψ` being the geocentric latitude
  obtain ⟨vx, vy, vz, hon, hxl, hyl, hz, hsee, hfwd⟩ : ∃ vx vy vz : ℝ, vx ^ 2 + vy ^ 2 + (vz / rp) ^ 2 = 1 ∧
      vx = √(vx ^ 2 + vy ^ 2) * cos lam ∧ vy = √(vx ^ 2 + vy ^ 2) * sin lam ∧
      (0 < √(vx ^ 2 + vy ^ 2) ∧ 1 / rp ^ 2 * vz / √(vx ^ 2 + vy ^ 2) = tan phi) ∧
      0 ≤ (self.radius_g - vx) * vx - vy ^ 2 - (vz / rp) ^ 2 ∧
      (if self.flip_axis = true then
        (self.radius_g_1 * arctan (vy / √(vz ^ 2 + (self.radius_g - vx) ^ 2)),
          self.radius_g_1 * arctan (vz / (self.radius_g - vx)))
      else (self.radius_g_1 * arctan (vy / (self.radius_g - vx)),
          self.radius_g_1 * arctan (vz / √(vy ^ 2 + (self.radius_g - vx) ^ 2)))) = (x, y) := by
    unfold Geos.forward at ok
    by_cases hel : self.ellips = true
    · simp only [hel, e1, e2, e3] at ok
      num_at ok
      set ψ := arctan (rp ^ 2 * tan phi) with hψ
      have hcψ : 0 < cos ψ := cos_arctan_pos _
      have htψ : sin ψ / cos ψ = rp ^ 2 * tan phi := by rw [← tan_eq_sin_div_cos, hψ, tan_arctan]
      set d := √((rp * cos ψ) ^ 2 + sin ψ ^ 2) with hd
      have hdp : 0 < d := by rw [hd]; positivity
      have hd2 : d ^ 2 = (rp * cos ψ) ^ 2 + sin ψ ^ 2 := by rw [hd, sq_sqrt (by positivity)]
      have hrho : √((rp / d * cos lam * cos ψ) ^ 2 + (rp / d * sin lam * cos ψ) ^ 2) = rp / d * cos ψ := by
        rw [show (rp / d * cos lam * cos ψ) ^ 2 + (rp / d * sin lam * cos ψ) ^ 2 =
          (rp / d * cos ψ * sin lam) ^ 2 + (rp / d * cos ψ * cos lam) ^ 2 by ring, sqrt_polar (by positivity)]
      split at ok
      · cases ok
      rename_i hv
      simp only [Except.ok.injEq] at ok
      refine ⟨rp / d * cos lam * cos ψ, rp / d * sin lam * cos ψ, rp / d * sin ψ, ?_, by rw [hrho]; ring,
        by rw [hrho]; ring, ⟨by rw [hrho]; positivity, ?_⟩, ?_, ok⟩
      · have : (rp / d * cos lam * cos ψ) ^ 2 + (rp / d * sin lam * cos ψ) ^ 2 + (rp / d * sin ψ / rp) ^ 2 =
          ((rp * cos ψ) ^ 2 * (sin lam ^ 2 + cos lam ^ 2) + sin ψ ^ 2) / d ^ 2 := by field_simp; ring
        rw [this, sin_sq_add_cos_sq, mul_one, ← hd2]
        field_simp
      · rw [hrho]
        have : 1 / rp ^ 2 * (rp / d * sin ψ) / (rp / d * cos ψ) = 1 / rp ^ 2 * (sin ψ / cos ψ) := by field_simp
        rw [this, htψ]; field_simp
      · refine (not_lt.mp hv).trans (le_of_eq ?_)
        field_simp
    · rw [Bool.not_eq_true] at hel
      have hr1 := hsph hel
      simp only [hel] at ok
      num_at ok
      simp only [Except.ok.injEq] at ok
      have hrho : √((cos lam * cos phi) ^ 2 + (sin lam * cos phi) ^ 2) = cos phi := by
        rw [show (cos lam * cos phi) ^ 2 + (sin lam * cos phi) ^ 2 =
          (cos phi * sin lam) ^ 2 + (cos phi * cos lam) ^ 2 by ring, sqrt_polar hcos.le]
      refine ⟨cos lam * cos phi, sin lam * cos phi, sin phi, ?_, by rw [hrho]; ring, by rw [hrho]; ring,
        ⟨by rwa [hrho], ?_⟩, ?_, ok⟩
      · rw [hr1]; linear_combination cos phi ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq phi
      · rw [hrho, hr1, tan_eq_sin_div_cos]; ring
      · have := see hel
        rw [hr1]
        have h4 : (cos lam * cos phi) ^ 2 + (sin lam * cos phi) ^ 2 + sin phi ^ 2 = 1 := by
          linear_combination cos phi ^ 2 * sin_sq_add_cos_sq lam + sin_sq_add_cos_sq phi
        nlinarith
  have hv : 0 < self.radius_g - vx := by nlinarith [sq_nonneg vy, sq_nonneg (vz / rp)]
  obtain ⟨hdet, hk⟩ := near_root hg hon (sq_nonneg _) hv hsee _ rfl
  have hflip : ∀ s t : ℝ, √(s ^ 2 + (self.radius_g - vx) ^ 2) = (self.radius_g - vx) *
      √(1 + s / (self.radius_g - vx) * (s / (self.radius_g - vx))) := by
    intro s _
    rw [show s ^ 2 + (self.radius_g - vx) ^ 2 = (self.radius_g - vx) ^ 2 *
      (1 + s / (self.radius_g - vx) * (s / (self.radius_g - vx))) by field_simp; ring, sqrt_mul (sq_nonneg _),
      sqrt_sq hv.le]
  have hone : ∀ t : ℝ, 0 < √(1 + t * t) := fun t => sqrt_pos.mpr (by nlinarith [mul_self_nonneg t])
  -- what the inverse reads from `x` and `y`
  have read : (if self.flip_axis = true then (tan (x / self.radius_g_1) *
        √(1 + tan (y / self.radius_g_1) * tan (y / self.radius_g_1)), tan (y / self.radius_g_1))
      else (tan (x / self.radius_g_1), tan (y / self.radius_g_1) *
        √(1 + tan (x / self.radius_g_1) * tan (x / self.radius_g_1)))) =
      (vy / (self.radius_g - vx), vz / (self.radius_g - vx)) := by
    split at hfwd <;>
    · simp only [Prod.mk.injEq] at hfwd
      rename_i hf
      simp only [hf, ite_true, Bool.false_eq_true, ite_false]
      rw [← hfwd.1, ← hfwd.2, mul_div_cancel_left₀ _ hh.ne', mul_div_cancel_left₀ _ hh.ne', tan_arctan, tan_arctan,
        hflip _ 0]
      have := hone (vz / (self.radius_g - vx))
      have := hone (vy / (self.radius_g - vx))
      simp only [Prod.mk.injEq, true_and, and_true]
      field_simp
  have hsq : ∀ t : ℝ, t * t = t ^ 2 := fun t => (sq t).symm
  unfold Geos.inverse
  num_goal
  rw [read]
  have hvn := hv.ne'
  have hA : (if self.ellips = true then vy / (self.radius_g - vx) * (vy / (self.radius_g - vx)) +
        vz / (self.radius_g - vx) / self.radius_p * (vz / (self.radius_g - vx) / self.radius_p) + -1 * -1
      else vy / (self.radius_g - vx) * (vy / (self.radius_g - vx)) +
        vz / (self.radius_g - vx) * (vz / (self.radius_g - vx)) + -1 * -1) =
      (vy / (self.radius_g - vx)) ^ 2 + (vz / rp) ^ 2 / (self.radius_g - vx) ^ 2 + 1 := by
    split
    · rw [e1]; field_simp
    · rename_i hel
      rw [hsph (by simpa using hel)]; field_simp
  simp only
  rw [hA, e5, show 2 * self.radius_g * -1 * (2 * self.radius_g * -1) = (2 * self.radius_g) ^ 2 by ring,
    ite_eq_right (not_lt.mpr hdet), show -(2 * self.radius_g * -1) = 2 * self.radius_g by ring, hk,
    div_mul_cancel₀ _ hvn, div_mul_cancel₀ _ hvn, show self.radius_g + (self.radius_g - vx) * -1 = vx by ring,
    arg_of hz.1 hxl hyl h1 h2]
  have hlat : (if self.ellips = true then arctan (self.radius_p_inv2 * vz / √(vx ^ 2 + vy ^ 2))
      else arctan (vz / √(vx ^ 2 + vy ^ 2))) = phi := by
    split
    · rw [e3, hz.2, arctan_tan (by linarith) (by linarith)]
    · rename_i hel
      have := hz.2
      rw [hsph (by simpa using hel)] at this
      rw [show vz = 1 / 1 ^ 2 * vz by ring, this, arctan_tan (by linarith) (by linarith)]
  rw [hlat]

/-- Defect: the spherical forward has no visibility test, whatever PROJ's comment says (`Check visibility`, with nothing
under it). The point opposite the satellite is drawn at the centre of the image, like the point under the satellite. -/
theorem Geos.sphere_sees_through (self : Geos ℝ) (hs : self.ellips = false) :
    Geos.forward self π 0 = .ok (0, 0) ∧ Geos.forward self 0 0 = .ok (0, 0) := by
  unfold Geos.forward
  simp only [hs]
  num_goal
  constructor <;> simp

end ProjModel.Gen.projections.geos

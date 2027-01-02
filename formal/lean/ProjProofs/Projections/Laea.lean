import ProjProofs.LemmasB
import ProjModel.Gen.projections.laea.s01

/-! # `laea`: the Lambert azimuthal equal-area projection -/

namespace ProjModel.Gen.projections.laea

open Real LemmasB

/-- What `build` stores for the oblique mode of the sphere, and for its polar modes. -/
def Laea.BuiltSphere (self : Laea ℝ) : Prop :=
  self.ellips = false ∧
    (self.mode = .Oblique → |self.phi0| < π / 2 ∧ self.sinb1 = sin self.phi0 ∧ self.cosb1 = cos self.phi0)

theorem dist_facts {S C : ℝ} (hS : 0 ≤ S) (hC : 0 < 1 + C) (h : S ^ 2 + C ^ 2 = 1) :
    √(2 / (1 + C)) * S * (1 / 2) ≤ 1 ∧ sin (2 * arcsin (√(2 / (1 + C)) * S * (1 / 2))) = S ∧
      cos (2 * arcsin (√(2 / (1 + C)) * S * (1 / 2))) = C := by
  have hq : (√(2 / (1 + C)) * S * (1 / 2)) ^ 2 = (1 - C) / 2 := by
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), show S ^ 2 = (1 - C) * (1 + C) by linarith]
    field_simp
  have h0 : 0 ≤ √(2 / (1 + C)) * S * (1 / 2) := by positivity
  generalize hu : √(2 / (1 + C)) * S * (1 / 2) = u at hq h0 ⊢
  have h1 : u ≤ 1 := by nlinarith
  refine ⟨h1, ?_, ?_⟩
  · rw [sin_two_mul, sin_arcsin (by linarith) h1, cos_arcsin, hq, ← hu,
      show 1 - (1 - C) / 2 = (2 / (1 + C))⁻¹ by field_simp; ring, sqrt_inv]
    have : √(2 / (1 + C)) ≠ 0 := by positivity
    field_simp
  · rw [cos_two_mul, cos_arcsin, sq_sqrt (by rw [hq]; linarith), hq]; ring

/-- Sphere, oblique and equatorial modes: wherever the forward answers, farther than `EPS10` from the origin, the
inverse gives the point back. PROJ 9.9.1 answers `lam = 0` on the meridians `lam = ±90°`: its test `y == 0` takes them
for the central meridian. -/
theorem Laea.round_trip_oblique (self : Laea ℝ) (hb : self.BuiltSphere) (hm : self.mode = .Oblique ∨ self.mode = .Equator)
    (lam phi x y : ℝ) (h1 : -π < lam) (h2 : lam ≤ π) (hp : |phi| < π / 2)
    (far : EPS10 < √(x ^ 2 + y ^ 2)) (ok : Laea.forward self lam phi = .ok (x, y)) :
    Laea.inverse self x y = .ok (lam, phi) := by
  obtain ⟨hg, hob⟩ := hb
  have hE : (0 : ℝ) < EPS10 := by show (0 : ℝ) < 1.0e-10; norm_num
  have hcos := cos_pos' hp
  have far' : ¬ |√(x ^ 2 + y ^ 2)| ≤ (EPS10 : ℝ) := by rw [abs_of_nonneg (sqrt_nonneg _)]; exact not_le.mpr far
  unfold Laea.forward Laea.forward_sphere at ok
  unfold Laea.inverse Laea.inverse_sphere
  rcases hm with hm | hm
  · obtain ⟨h0, hs0, hc0⟩ := hob hm
    have hc0' := cos_pos' h0
    simp only [hg, hm, hs0, hc0] at ok ⊢
    num_at ok; num_goal
    split at ok
    · cases ok
    rename_i hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨hx, hy⟩ := ok
    have hC : 0 < 1 + sin self.phi0 * sin phi + cos self.phi0 * cos phi * cos lam := by linarith [not_le.mp hv]
    have hK : 0 < √(2 / (1 + sin self.phi0 * sin phi + cos self.phi0 * cos phi * cos lam)) := by positivity
    obtain ⟨S, C, hCd, hS, hSC, hrh, hphi, hlam⟩ :=
      azimuth hK hc0' hp h1 h2 (by rw [← hx]; ring) hy.symm (hE.trans far)
    rw [add_assoc, ← hCd] at hrh hC
    obtain ⟨hle, hsin, hcosz⟩ := dist_facts hS.le hC hSC
    rw [← hrh] at hle hsin hcosz
    have hne : ¬ (x * (S * cos self.phi0) = 0 ∧ (C - sin phi * sin self.phi0) * √(x ^ 2 + y ^ 2) = 0) := by
      rintro ⟨a, b⟩
      have hl : cos lam = 0 := by
        rw [mul_comm (sin phi), hCd, sphere_cos] at b
        simpa [(hE.trans far).ne', hcos.ne', hc0'.ne'] using b
      have hx0 : x = 0 := (mul_eq_zero.mp a).resolve_right (mul_pos hS hc0').ne'
      have hs : sin lam = 0 := (mul_eq_zero.mp (hx.trans hx0)).resolve_left (mul_pos hK hcos).ne'
      simpa [hl, hs] using sin_sq_add_cos_sq lam
    simp only [ite_eq_right far', ite_eq_right (not_lt.mpr hle), hsin, hcosz, hphi, arcsin_sin' hp.le, ite_eq_right hne]
    rw [mul_comm (sin phi), hlam]
  · simp only [hg, hm] at ok ⊢
    num_at ok; num_goal
    split at ok
    · cases ok
    rename_i hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨hx, hy⟩ := ok
    have hC : 0 < 1 + cos phi * cos lam := by linarith [not_le.mp hv]
    obtain ⟨S, C, hCd, hS, hSC, hrh, hphi, hlam⟩ :=
      azimuth_eq (K := √(2 / (1 + cos phi * cos lam))) (by positivity) hp h1 h2 (by rw [← hx]; ring) hy.symm
        (hE.trans far)
    rw [← hCd] at hrh hC
    obtain ⟨hle, hsin, hcosz⟩ := dist_facts hS.le hC hSC
    rw [← hrh] at hle hsin hcosz
    have hne : ¬ (x * S = 0 ∧ C * √(x ^ 2 + y ^ 2) = 0) := by
      rintro ⟨a, b⟩
      have hl : cos lam = 0 := by
        rw [hCd] at b
        simpa [(hE.trans far).ne', hcos.ne'] using b
      have hx0 : x = 0 := (mul_eq_zero.mp a).resolve_right hS.ne'
      have hK : 0 < √(2 / (1 + C)) := by positivity
      rw [← hCd] at hx
      have hs : sin lam = 0 := (mul_eq_zero.mp (hx.trans hx0)).resolve_left (mul_pos hK hcos).ne'
      simpa [hl, hs] using sin_sq_add_cos_sq lam
    simp only [ite_eq_right far', ite_eq_right (not_lt.mpr hle), hsin, hcosz, hphi, arcsin_sin' hp.le, ite_eq_right hne,
      hlam]

/-- The polar spherical inverse gives the point back wherever the forward answers. -/
theorem Laea.round_trip_polar (self : Laea ℝ) (hg : self.ellips = false) (hm : self.mode = .North ∨ self.mode = .South)
    (lam phi x y : ℝ) (h1 : -π < lam) (h2 : lam ≤ π) (hp : |phi| < π / 2)
    (ok : Laea.forward self lam phi = .ok (x, y)) : Laea.inverse self x y = .ok (lam, phi) := by
  have hp' := abs_lt.mp hp
  unfold Laea.forward Laea.forward_sphere at ok
  unfold Laea.inverse Laea.inverse_sphere
  have half : ∀ t : ℝ, 0 < t → t < π / 2 → 0 < sin t ∧ 2 * sin t * (1 / 2) ≤ 1 ∧ arcsin (2 * sin t * (1 / 2)) = t := by
    intro t ha hb
    rw [show 2 * sin t * (1 / 2) = sin t by ring]
    exact ⟨sin_pos_of_pos_of_lt_pi ha (by linarith), sin_le_one t, arcsin_sin (by linarith) hb.le⟩
  rcases hm with hm | hm
  · simp only [hg, hm] at ok ⊢
    num_at ok; num_goal
    split at ok
    · cases ok
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨hx, hy⟩ := ok
    obtain ⟨a, b, c⟩ := half (π / 4 - phi * (1 / 2)) (by linarith) (by linarith)
    have hrh : √(x ^ 2 + y ^ 2) = 2 * sin (π / 4 - phi * (1 / 2)) := by
      rw [← hx, ← hy, mul_neg, neg_sq, sqrt_polar (by positivity)]
    rw [hrh, c, ite_eq_right (not_lt.mpr b), arg_of (θ := lam) (r := 2 * sin (π / 4 - phi * (1 / 2))) (by positivity)
      (by rw [← hy]; ring) hx.symm h1 h2]
    have hne : ¬ (x = 0 ∧ y = 0) := by
      rintro ⟨hx0, hy0⟩
      have : √(x ^ 2 + y ^ 2) = 0 := by simp [hx0, hy0]
      linarith
    simp only [neg_eq_zero, ite_eq_right hne, Except.ok.injEq, Prod.mk.injEq, true_and]
    ring
  · simp only [hg, hm] at ok ⊢
    num_at ok; num_goal
    split at ok
    · cases ok
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨hx, hy⟩ := ok
    obtain ⟨a, b, c⟩ := half (π / 4 + phi * (1 / 2)) (by linarith) (by linarith)
    have e : cos (π / 4 - phi * (1 / 2)) = sin (π / 4 + phi * (1 / 2)) := by
      rw [← cos_pi_div_two_sub]; congr 1; ring
    rw [e] at hx hy
    have hrh : √(x ^ 2 + y ^ 2) = 2 * sin (π / 4 + phi * (1 / 2)) := by
      rw [← hx, ← hy, sqrt_polar (by positivity)]
    rw [hrh, c, ite_eq_right (not_lt.mpr b), arg_of (θ := lam) (r := 2 * sin (π / 4 + phi * (1 / 2))) (by positivity)
      hy.symm hx.symm h1 h2]
    have hne : ¬ (x = 0 ∧ y = 0) := by
      rintro ⟨hx0, hy0⟩
      have : √(x ^ 2 + y ^ 2) = 0 := by simp [hx0, hy0]
      linarith
    simp only [ite_eq_right hne, Except.ok.injEq, Prod.mk.injEq, true_and]
    ring

/-! ## The ellipsoid -/

/-- What `build` stores on the ellipsoid. `β₁` is the authalic latitude of the origin. -/
structure Laea.BuiltEllipsoid (o : Laea ℝ) (β₁ : ℝ) : Prop where
  ellips : o.ellips = true
  qp : 0 < o.qp
  oblique : (o.mode = .Oblique ∨ o.mode = .Equator) → |β₁| < π / 2 ∧ o.sinb1 = sin β₁ ∧ o.cosb1 = cos β₁ ∧ 0 < o.dd ∧
    0 < o.rq ∧ o.xmf = o.rq * o.dd ∧ o.ymf = o.rq / o.dd
  equator : o.mode = .Equator → β₁ = 0

/-- The latitude the inverse computes for the authalic latitude of the forward. -/
noncomputable def Laea.lat (o : Laea ℝ) (phi : ℝ) : ℝ :=
  Gen.projmath.authalic_inverse (Laea.beta o phi) o.n o.e o.es o.one_es o.qp

theorem inside {β : ℝ} (h : |β| < π / 2) : ¬ 1 + (EPS10 : ℝ) < |sin β| := by
  have hE : (0 : ℝ) < EPS10 := by show (0 : ℝ) < 1.0e-10; norm_num
  have := not_le.mp (abs_sin_lt h)
  exact not_lt.mpr (by linarith)

/-- Polar modes on the ellipsoid: the longitude comes back exactly and the latitude is the inverse of the authalic
latitude at its forward. -/
theorem Laea.ellipsoid_polar (self : Laea ℝ) (β₁ : ℝ) (hb : self.BuiltEllipsoid β₁)
    (hm : self.mode = .North ∨ self.mode = .South) (lam phi x y : ℝ) (h1 : -π < lam) (h2 : lam ≤ π)
    (hβ : |Laea.beta self phi| < π / 2) (far : 0 < √(x ^ 2 + y ^ 2)) (ok : Laea.forward self lam phi = .ok (x, y)) :
    Laea.inverse self x y = .ok (lam, self.lat phi) := by
  have hq := hb.qp
  unfold Laea.forward Laea.forward_ellipsoid at ok
  unfold Laea.inverse Laea.inverse_ellipsoid Laea.lat
  rcases hm with hm | hm
  all_goals
    simp only [hb.ellips, hm] at ok ⊢
    num_at ok; num_goal
    generalize Laea.beta self phi = β at *
    split at ok
    · cases ok
    split at ok
    swap
    · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
      rw [← ok.1, ← ok.2] at far
      simp at far
    rename_i hge
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨hx, hy⟩ := ok
  · have hQ : 0 < self.qp - sin β * self.qp := lt_of_lt_of_le (by norm_num) hge
    have hs := sqrt_pos.mpr hQ
    have hx2 : x * x + -y * -y = self.qp - sin β * self.qp := by
      have h3 := sq_sqrt hQ.le
      rw [← hx, ← hy]
      linear_combination √(self.qp - sin β * self.qp) ^ 2 * sin_sq_add_cos_sq lam + h3
    rw [hx2, ite_eq_right hQ.ne', show 1 - (self.qp - sin β * self.qp) / self.qp = sin β by field_simp; ring,
      ite_eq_right (abs_sin_lt hβ), arcsin_sin' hβ.le,
      arg_of hs (show -y = _ by rw [← hy]; ring) hx.symm h1 h2, ite_eq_right (inside hβ)]
  · have hQ : 0 < self.qp + sin β * self.qp := lt_of_lt_of_le (by norm_num) hge
    have hs := sqrt_pos.mpr hQ
    have hx2 : x * x + y * y = self.qp + sin β * self.qp := by
      have h3 := sq_sqrt hQ.le
      rw [← hx, ← hy]
      linear_combination √(self.qp + sin β * self.qp) ^ 2 * sin_sq_add_cos_sq lam + h3
    rw [hx2, ite_eq_right hQ.ne', show -(1 - (self.qp + sin β * self.qp) / self.qp) = sin β by field_simp; ring,
      ite_eq_right (abs_sin_lt hβ), arcsin_sin' hβ.le, arg_of hs (show y = _ by rw [← hy]; ring) hx.symm h1 h2,
      ite_eq_right (inside hβ)]

/-- Oblique and equatorial modes on the ellipsoid: the same. -/
theorem Laea.ellipsoid_oblique (self : Laea ℝ) (β₁ : ℝ) (hb : self.BuiltEllipsoid β₁)
    (hm : self.mode = .Oblique ∨ self.mode = .Equator) (lam phi x y : ℝ) (h1 : -π < lam) (h2 : lam ≤ π)
    (hβ : |Laea.beta self phi| < π / 2) (far : EPS10 ≤ √((x / self.dd) ^ 2 + (y * self.dd) ^ 2))
    (ok : Laea.forward self lam phi = .ok (x, y)) : Laea.inverse self x y = .ok (lam, self.lat phi) := by
  obtain ⟨hb1, hs1, hc1, hdd, hrq, hxm, hym⟩ := hb.oblique hm
  have hE : (0 : ℝ) < EPS10 := by show (0 : ℝ) < 1.0e-10; norm_num
  have hc := cos_pos' hb1
  have hcβ := cos_pos' hβ
  -- the coordinates, once the scales are removed
  have hfw : 0 < 1 + sin β₁ * sin (Laea.beta self phi) + cos β₁ * cos (Laea.beta self phi) * cos lam ∧
      x / self.dd = self.rq * √(2 / (1 + sin β₁ * sin (Laea.beta self phi) + cos β₁ * cos (Laea.beta self phi) * cos lam)) *
        (cos (Laea.beta self phi) * sin lam) ∧
      y * self.dd = self.rq * √(2 / (1 + sin β₁ * sin (Laea.beta self phi) + cos β₁ * cos (Laea.beta self phi) * cos lam)) *
        (cos β₁ * sin (Laea.beta self phi) - sin β₁ * cos (Laea.beta self phi) * cos lam) := by
    unfold Laea.forward Laea.forward_ellipsoid at ok
    generalize Laea.beta self phi = β at *
    have hnn : 0 ≤ 1 + sin β₁ * sin β + cos β₁ * cos β * cos lam := by
      nlinarith [sphere_sum β₁ β lam, sq_nonneg (cos β * sin lam), sq_nonneg (cos β₁ * sin β - sin β₁ * cos β * cos lam),
        sq_nonneg (sin β₁ * sin β + cos β₁ * cos β * cos lam + 1)]
    have hpos : ∀ b : ℝ, 0 ≤ b → ¬ |b| < EPS10 → 0 < b := by
      intro b h0 h
      rw [abs_of_nonneg h0] at h
      linarith [not_lt.mp h]
    rcases hm with hm | hm
    · simp only [hb.ellips, hm, hs1, hc1, hxm, hym] at ok
      num_at ok
      split at ok
      · cases ok
      rename_i hv
      simp only [Except.ok.injEq, Prod.mk.injEq] at ok
      refine ⟨hpos _ hnn hv, ?_, ?_⟩
      · rw [← ok.1]; field_simp
      · rw [← ok.2]; field_simp
    · have h0 := hb.equator hm
      simp only [hb.ellips, hm, hxm, hym] at ok
      num_at ok
      rw [h0] at hnn ⊢
      simp only [sin_zero, cos_zero, zero_mul, add_zero, one_mul, sub_zero] at hnn ⊢
      split at ok
      · cases ok
      rename_i hv
      simp only [Except.ok.injEq, Prod.mk.injEq] at ok
      refine ⟨hpos _ hnn hv, ?_, ?_⟩
      · rw [← ok.1]; field_simp
      · rw [← ok.2]; field_simp
  obtain ⟨hC, hx, hy⟩ := hfw
  clear ok
  unfold Laea.inverse Laea.inverse_ellipsoid Laea.lat
  generalize Laea.beta self phi = β at *
  have hK : 0 < self.rq * √(2 / (1 + sin β₁ * sin β + cos β₁ * cos β * cos lam)) := by positivity
  obtain ⟨S, C, hCd, hS, hSC, hrh, hphi, hlam⟩ := azimuth hK hc hβ h1 h2 hx hy (hE.trans_le far)
  rw [add_assoc, ← hCd] at hrh hC
  obtain ⟨hle, hsin, hcosz⟩ := dist_facts hS.le hC hSC
  have harg : 1 / 2 * √((x / self.dd) ^ 2 + (y * self.dd) ^ 2) / self.rq = √(2 / (1 + C)) * S * (1 / 2) := by
    rw [hrh]; field_simp
  have hbk : arcsin (sin β) = β := arcsin_sin' hβ.le
  have hre : √((x / self.dd) ^ 2 + (y * self.dd) ^ 2) * cos β₁ * C - y * self.dd * sin β₁ * S =
      √((x / self.dd) ^ 2 + (y * self.dd) ^ 2) * cos β * cos lam := by
    rw [hrh, hy, add_assoc, ← hCd]
    have : cos β₁ * C - sin β₁ * (cos β₁ * sin β - sin β₁ * cos β * cos lam) = cos β * cos lam := by
      rw [hCd]; linear_combination cos β * cos lam * sin_sq_add_cos_sq β₁
    linear_combination self.rq * √(2 / (1 + C)) * S * this
  have him : x / self.dd * S = √((x / self.dd) ^ 2 + (y * self.dd) ^ 2) * cos β * sin lam := by
    rw [hrh, hx, add_assoc, ← hCd]; ring
  have hlam' := arg_of (mul_pos (hE.trans_le far) hcβ) hre him h1 h2
  rcases hm with hm | hm
  · simp only [hb.ellips, hm, hs1, hc1]
    num_goal
    rw [ite_eq_right (not_lt.mpr far), harg, ite_eq_right (not_lt.mpr hle)]
    simp only [hsin, hcosz, hphi, ite_eq_right (abs_sin_lt hβ), ite_eq_right (inside hβ), hbk, hlam']
  · have h0 := hb.equator hm
    rw [h0] at hphi hlam'
    simp only [sin_zero, cos_zero, mul_zero, zero_add, mul_one, zero_mul, sub_zero] at hphi hlam'
    simp only [hb.ellips, hm]
    num_goal
    rw [ite_eq_right (not_lt.mpr far), harg, ite_eq_right (not_lt.mpr hle)]
    simp only [hsin, hcosz, hphi, ite_eq_right (abs_sin_lt hβ), ite_eq_right (inside hβ), hbk, hlam']

end ProjModel.Gen.projections.laea

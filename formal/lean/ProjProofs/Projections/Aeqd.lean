import ProjProofs.LemmasB
import ProjModel.Gen.projections.aeqd.s01

/-! # `aeqd`: the azimuthal equidistant projection of the sphere -/

namespace ProjModel.Gen.projections.aeqd

open Real LemmasB

/-- What `build` stores on the sphere without `+guam`. -/
structure Aeqd.BuiltSphere (o : Aeqd ℝ) : Prop where
  geodesic : o.geodesic = none
  meridian : o.meridian = none
  guam : o.guam = false
  oblique : o.mode = .Oblique → |o.phi0| < π / 2 ∧ o.sinph0 = sin o.phi0 ∧ o.cosph0 = cos o.phi0
  equator : o.mode = .Equator → o.sinph0 = 0 ∧ o.cosph0 = 1

theorem eps_pos : (0 : ℝ) < EPS10 := by show (0 : ℝ) < 1.0e-10; norm_num

/-- The distance is the angle itself: `z ∈ (0, π]`, `sin z = S`, `cos z = C`. -/
theorem dist_facts {S C : ℝ} (hS : 0 < S) (h : S ^ 2 + C ^ 2 = 1) :
    0 < Complex.arg ⟨C, S⟩ ∧ Complex.arg ⟨C, S⟩ ≤ π ∧ sin (Complex.arg ⟨C, S⟩) = S ∧ cos (Complex.arg ⟨C, S⟩) = C := by
  have hn : ‖(⟨C, S⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, show C * C + S * S = 1 by linarith, sqrt_one]
  have hsin : sin (Complex.arg ⟨C, S⟩) = S := by rw [Complex.sin_arg, hn, div_one]
  have hne : (⟨C, S⟩ : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    linarith
  have h0 : 0 ≤ Complex.arg ⟨C, S⟩ := Complex.arg_nonneg_iff.mpr hS.le
  refine ⟨lt_of_le_of_ne h0 ?_, Complex.arg_le_pi _, hsin, by rw [Complex.cos_arg hne, hn, div_one]⟩
  intro h1
  rw [← h1, sin_zero] at hsin
  linarith

theorem asin_or_sin {phi : ℝ} (h : |phi| < π / 2) : asin_or (sin phi) = .ok phi := by
  unfold asin_or Gen.projmath.aasin
  num_goal
  rw [ite_eq_right (abs_sin_lt h), arcsin_sin' h.le]
  rfl

/-- Sphere, oblique and equatorial modes: wherever the forward answers, the distance to the origin on the map is the
angle on the sphere. -/
theorem Aeqd.equidistant (self : Aeqd ℝ) (hb : self.BuiltSphere) (hm : self.mode = .Oblique)
    (lam phi x y : ℝ) (ok : Aeqd.forward self lam phi = .ok (x, y)) :
    √(x ^ 2 + y ^ 2) = arccos (sin self.phi0 * sin phi + cos self.phi0 * cos phi * cos lam) := by
  obtain ⟨h0, hs0, hc0⟩ := hb.oblique hm
  unfold Aeqd.forward Aeqd.forward_sphere at ok
  simp only [hb.geodesic, hb.meridian, hb.guam, hm, hs0, hc0] at ok
  num_at ok
  simp only [Option.isNone_none, ite_true] at ok
  split at ok
  · cases ok
  rename_i hv
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨hx, hy⟩ := ok
  have hsum := sphere_sum self.phi0 phi lam
  simp only [← mul_assoc] at hx hy hv
  generalize hC : sin self.phi0 * sin phi + cos self.phi0 * cos phi * cos lam = C at *
  generalize hT : cos self.phi0 * sin phi - sin self.phi0 * cos phi * cos lam = T at *
  have hS0 : 0 ≤ √((cos phi * sin lam) ^ 2 + T ^ 2) := sqrt_nonneg _
  have hS2 : √((cos phi * sin lam) ^ 2 + T ^ 2) ^ 2 + C ^ 2 = 1 := by rw [sq_sqrt (by positivity)]; exact hsum
  generalize hS : √((cos phi * sin lam) ^ 2 + T ^ 2) = S at *
  split at hx
  · rename_i hz
    simp only [hz, ite_true, one_mul] at hy
    rw [← hx, ← hy, one_mul, hS, hz]
    rw [hz] at hS2
    have hC2 : (C - 1) * (C + 1) = 0 := by linarith
    have hv' : ¬ C < (1.0e-14 : ℝ) - 1 := hv
    norm_num at hv'
    rcases mul_eq_zero.mp hC2 with h | h
    · rw [show C = 1 by linarith, arccos_one]
    · linarith
  · rename_i hz
    rw [ite_eq_right hz] at hy
    have hS' : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hz)
    obtain ⟨a, b, c, d⟩ := dist_facts hS' hS2
    rw [← hx, ← hy, mul_assoc _ (cos phi), sqrt_scaled (by positivity), hS]
    rw [div_mul_cancel₀ _ hz]
    conv_rhs => rw [← d]
    rw [arccos_cos a.le b]

/-- Sphere, oblique and equatorial modes: wherever the forward answers, farther than `EPS10` from the origin, the
inverse gives the point back. PROJ 9.9.1 answers `lam = 0` on the meridians `lam = ±90°`: its test `y == 0` takes them
for the central meridian. -/
theorem Aeqd.round_trip_oblique (self : Aeqd ℝ) (hb : self.BuiltSphere) (hm : self.mode = .Oblique ∨ self.mode = .Equator)
    (lam phi x y : ℝ) (h1 : -π < lam) (h2 : lam ≤ π) (hp : |phi| < π / 2)
    (far : EPS10 ≤ √(x ^ 2 + y ^ 2)) (ok : Aeqd.forward self lam phi = .ok (x, y)) :
    Aeqd.inverse self x y = .ok (lam, phi) := by
  have hE := eps_pos
  have hcos := cos_pos' hp
  have far0 : 0 < √(x ^ 2 + y ^ 2) := hE.trans_le far
  obtain ⟨φ₀, hs0, hc0, h0⟩ : ∃ φ₀, self.sinph0 = sin φ₀ ∧ self.cosph0 = cos φ₀ ∧ 0 < cos φ₀ := by
    rcases hm with hm | hm
    · obtain ⟨a, b, c⟩ := hb.oblique hm
      exact ⟨_, b, c, cos_pos' a⟩
    · obtain ⟨b, c⟩ := hb.equator hm
      exact ⟨0, by simp [b], by simp [c], by simp⟩
  obtain ⟨K, hK, hKS, hx, hy⟩ : ∃ K : ℝ, 0 < K ∧ (∀ S C : ℝ, 0 < S → C = sin φ₀ * sin phi + cos φ₀ * cos phi * cos lam →
      √(x ^ 2 + y ^ 2) = K * S → K * S = Complex.arg ⟨C, S⟩) ∧ x = K * (cos phi * sin lam) ∧
      y = K * (cos φ₀ * sin phi - sin φ₀ * cos phi * cos lam) := by
    have ok2 : Aeqd.forward_sphere self lam phi = .ok (x, y) := by
      unfold Aeqd.forward at ok
      simp only [hb.geodesic, hb.meridian, hb.guam] at ok
      num_at ok
      simp only [Option.isNone_none, ite_true] at ok
      exact ok
    clear ok
    have ok3 : (if sin φ₀ * sin phi + cos φ₀ * (cos phi * cos lam) < TOL - 1 then
        (.error .OutsideDomain : Except Gen.engine.TransformError (ℝ × ℝ))
      else
        .ok ((if √((cos phi * sin lam) ^ 2 + (cos φ₀ * sin phi - sin φ₀ * (cos phi * cos lam)) ^ 2) = 0 then 1
            else Complex.arg ⟨sin φ₀ * sin phi + cos φ₀ * (cos phi * cos lam),
              √((cos phi * sin lam) ^ 2 + (cos φ₀ * sin phi - sin φ₀ * (cos phi * cos lam)) ^ 2)⟩ /
              √((cos phi * sin lam) ^ 2 + (cos φ₀ * sin phi - sin φ₀ * (cos phi * cos lam)) ^ 2)) * cos phi * sin lam,
          (if √((cos phi * sin lam) ^ 2 + (cos φ₀ * sin phi - sin φ₀ * (cos phi * cos lam)) ^ 2) = 0 then 1
            else Complex.arg ⟨sin φ₀ * sin phi + cos φ₀ * (cos phi * cos lam),
              √((cos phi * sin lam) ^ 2 + (cos φ₀ * sin phi - sin φ₀ * (cos phi * cos lam)) ^ 2)⟩ /
              √((cos phi * sin lam) ^ 2 + (cos φ₀ * sin phi - sin φ₀ * (cos phi * cos lam)) ^ 2)) *
            (cos φ₀ * sin phi - sin φ₀ * (cos phi * cos lam)))) = .ok (x, y) := by
      unfold Aeqd.forward_sphere at ok2
      rcases hm with hm | hm <;>
      · simp only [hm, hs0, hc0] at ok2
        num_at ok2
        exact ok2
    split at ok3
    · cases ok3
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok3
    obtain ⟨hx, hy⟩ := ok3
    simp only [← mul_assoc] at hx hy
    generalize hS : √((cos phi * sin lam) ^ 2 + (cos φ₀ * sin phi - sin φ₀ * cos phi * cos lam) ^ 2) = S at hx hy
    generalize hC : sin φ₀ * sin phi + cos φ₀ * cos phi * cos lam = C at hx hy
    have hSC : S ^ 2 + C ^ 2 = 1 := by rw [← hS, ← hC, sq_sqrt (by positivity)]; exact sphere_sum _ _ _
    have hS0 : S ≠ 0 := by
      intro hz
      rw [← hS, sqrt_eq_zero (by positivity)] at hz
      rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff] at hz
      obtain ⟨a, b⟩ := hz
      rw [mul_assoc, a] at hx
      rw [b] at hy
      rw [← hx, ← hy] at far0
      simp at far0
    have hSp : 0 < S := lt_of_le_of_ne (hS ▸ sqrt_nonneg _) (Ne.symm hS0)
    rw [ite_eq_right hS0] at hx hy
    obtain ⟨a, b, c, d⟩ := dist_facts hSp hSC
    refine ⟨Complex.arg ⟨C, S⟩ / S, by positivity, ?_, by rw [← hx]; ring, hy.symm⟩
    intro S' C' hS' hC' hr
    have hS'' : S' = S := by
      rw [← hx, ← hy, mul_assoc _ (cos phi), sqrt_scaled (by positivity), hS] at hr
      exact (mul_left_cancel₀ (by positivity) hr).symm
    rw [hS'', hC', div_mul_cancel₀ _ hS0]
  obtain ⟨S, C, hCd, hS, hSC, hrh, hphi, hlam⟩ := azimuth hK h0 hp h1 h2 hx hy far0
  obtain ⟨a, b, c, d⟩ := dist_facts hS hSC
  have hz := hKS S C hS hCd hrh
  rw [← hrh] at hz
  rw [← hz] at a b c d
  have hne : ¬ (x * (S * cos φ₀) = 0 ∧ (C - sin φ₀ * sin phi) * √(x ^ 2 + y ^ 2) = 0) := by
    rintro ⟨a, b⟩
    have hl : cos lam = 0 := by
      rw [hCd, sphere_cos] at b
      simpa [far0.ne', hcos.ne', h0.ne'] using b
    have hx0 : x = 0 := (mul_eq_zero.mp a).resolve_right (mul_pos hS h0).ne'
    have hs : sin lam = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp (hx.symm.trans hx0)).resolve_left hK.ne')).resolve_left hcos.ne'
    simpa [hl, hs] using sin_sq_add_cos_sq lam
  have inv : Aeqd.inverse_sphere self x y = .ok (lam, phi) := by
    unfold Aeqd.inverse_sphere
    rcases hm with hm | hm
    · simp only [hm, hs0, hc0]
      num_goal
      simp only [ite_eq_right (not_lt.mpr b), ite_eq_right (not_lt.mpr far), c, d, hphi, asin_or_sin hp]
      rw [mul_assoc x, ite_eq_right hne]
      simp only [hlam]
    · obtain ⟨e, f⟩ := hb.equator hm
      rw [e] at hs0
      rw [f] at hc0
      simp only [← hs0, ← hc0, mul_zero, zero_add, zero_mul, sub_zero, mul_one] at hphi hne hlam
      simp only [hm]
      num_goal
      simp only [ite_eq_right (not_lt.mpr b), ite_eq_right (not_lt.mpr far), c, d, hphi, asin_or_sin hp, ite_eq_right hne, hlam]
  unfold Aeqd.inverse
  simp only [hb.geodesic, hb.meridian, hb.guam]
  num_goal
  simp only [Option.isNone_none, ite_true, inv]

end ProjModel.Gen.projections.aeqd

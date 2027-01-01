import ProjProofs.Projections.Globe
import ProjProofs.LemmasA
import ProjModel.Gen.projections.more.s01
import ProjModel.Gen.projections.more.s02

/-! # `more`: `natearth`, `natearth2`, `poly`, `vandg`, `urm5`, `rpoly`, `nicol` -/

namespace ProjModel.Gen.projections.more

open Real ProjModel.LotA

theorem abs_pow_le {t B : ℝ} (h : |t| ≤ B) (n : ℕ) : |t ^ n| ≤ B ^ n := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h n

theorem sq_le_of_abs {t : ℝ} (h : |t| ≤ 1.5709) : t ^ 2 ≤ 2.468 := by
  rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans (by norm_num)

/-! ## `natearth` -/

noncomputable def natF (t : ℝ) : ℝ :=
  t * (1.007226 + t * t * (0.015085 + t * t * (t * t) * (-0.044475 + 0.028874 * (t * t) + -0.005916 * (t * t * (t * t)))))
noncomputable def natF' (t : ℝ) : ℝ :=
  1.007226 + t * t * (3.0 * 0.015085 + t * t * (t * t) * (7.0 * -0.044475 + 9.0 * 0.028874 * (t * t) + 11.0 * -0.005916 * (t * t * (t * t))))
noncomputable def natF'' (t : ℝ) : ℝ := 0.09051 * t - 1.86795 * t ^ 5 + 2.078928 * t ^ 7 - 0.65076 * t ^ 9

theorem hasDerivAt_natF (t : ℝ) : HasDerivAt natF (natF' t) t := by
  have : natF = fun t : ℝ => 1.007226 * t + 0.015085 * t ^ 3 - 0.044475 * t ^ 7 + 0.028874 * t ^ 9 - 0.005916 * t ^ 11 := by
    funext t; unfold natF; norm_num; ring
  rw [this]
  refine (((((hasDerivAt_id t).const_mul 1.007226).add ((hasDerivAt_pow 3 t).const_mul 0.015085)).sub
    ((hasDerivAt_pow 7 t).const_mul 0.044475) |>.add ((hasDerivAt_pow 9 t).const_mul 0.028874)).sub
    ((hasDerivAt_pow 11 t).const_mul 0.005916)).congr_deriv ?_
  unfold natF'; norm_num; ring

theorem hasDerivAt_natF' (t : ℝ) : HasDerivAt natF' (natF'' t) t := by
  have : natF' = fun t : ℝ => 1.007226 + 0.045255 * t ^ 2 - 0.311325 * t ^ 6 + 0.259866 * t ^ 8 - 0.065076 * t ^ 10 := by
    funext t; unfold natF'; norm_num; ring
  rw [this]
  refine ((((hasDerivAt_pow 2 t).const_mul 0.045255).const_add 1.007226).sub
    ((hasDerivAt_pow 6 t).const_mul 0.311325) |>.add ((hasDerivAt_pow 8 t).const_mul 0.259866)
    |>.sub ((hasDerivAt_pow 10 t).const_mul 0.065076)).congr_deriv ?_
  unfold natF''; norm_num; ring

theorem natF_slope {t : ℝ} (h : |t| ≤ 1.5709) : 0.12 ≤ natF' t := by
  have h1 := sq_le_of_abs h
  have h0 := sq_nonneg t
  have e : natF' t = 1.007226 + 0.045255 * t ^ 2 - 0.311325 * (t ^ 2) ^ 3 + 0.259866 * (t ^ 2) ^ 4 - 0.065076 * (t ^ 2) ^ 5 := by
    unfold natF'; norm_num; ring
  rw [e]
  obtain ⟨v, hv⟩ : ∃ v, t ^ 2 = 2.468 - v := ⟨2.468 - t ^ 2, by ring⟩
  rw [hv] at h0 h1 ⊢
  have hv0 : 0 ≤ v := by linarith
  norm_num at h0 ⊢
  nlinarith [mul_nonneg hv0 (sq_nonneg (1.1296 - 1.0646 * v + 0.2551 * v ^ 2)), mul_nonneg hv0 (sub_nonneg.mpr h0), pow_nonneg hv0 3, pow_nonneg hv0 4]

theorem natF_curvature {t : ℝ} (h : |t| ≤ 1.5709) : |natF'' t| ≤ 120 := by
  have h1 := abs_le.mp h
  have h5 := abs_le.mp (abs_pow_le h 5); have h7 := abs_le.mp (abs_pow_le h 7); have h9 := abs_le.mp (abs_pow_le h 9)
  unfold natF''
  norm_num at h1 h5 h7 h9 ⊢
  rw [abs_le]; constructor <;> linarith

noncomputable def natA (t : ℝ) : ℝ :=
  0.8707 + t * t * (-0.131979 + t * t * (-0.013791 + t * t * (t * t) * (t * t) * (0.003971 + t * t * -0.001529)))

theorem natA_lower {t : ℝ} (h : |t| ≤ 1.5709) : 0.45 ≤ natA t := by
  have h1 := sq_le_of_abs h
  have h0 := sq_nonneg t
  have e : natA t = 0.8707 - 0.131979 * t ^ 2 - 0.013791 * (t ^ 2) ^ 2 + (t ^ 2) ^ 5 * (0.003971 - 0.001529 * t ^ 2) := by
    unfold natA; norm_num; ring
  rw [e]
  generalize t ^ 2 = u at *
  have h2 : 0 ≤ u ^ 5 * (0.003971 - 0.001529 * u) := mul_nonneg (pow_nonneg h0 5) (by norm_num at h1 ⊢; linarith)
  have h3 : u ^ 2 ≤ 2.468 ^ 2 := pow_le_pow_left₀ h0 h1 2
  norm_num at h1 h2 h3 ⊢
  linarith

theorem natA_lipschitz {a b : ℝ} (ha : |a| ≤ 1.5709) (hb : |b| ≤ 1.5709) : |natA a - natA b| ≤ 7 * |a - b| := by
  refine abs_sub_le_of_deriv (G := natA) (G' := fun t => -0.263958 * t - 0.055164 * t ^ 3 + 0.03971 * t ^ 9 - 0.018348 * t ^ 11)
    (fun t => ?_) (fun t h => ?_) ha hb
  · have : natA = fun t : ℝ => 0.8707 + -0.131979 * t ^ 2 + -0.013791 * t ^ 4 + 0.003971 * t ^ 10 - 0.001529 * t ^ 12 := by
      funext t; unfold natA; norm_num; ring
    rw [this]
    refine ((((((hasDerivAt_pow 2 t).const_mul (-0.131979)).const_add 0.8707).add ((hasDerivAt_pow 4 t).const_mul (-0.013791))).add
      ((hasDerivAt_pow 10 t).const_mul 0.003971)).sub ((hasDerivAt_pow 12 t).const_mul 0.001529)).congr_deriv ?_
    norm_num; ring
  · have h1 := abs_le.mp h
    have h3 := abs_le.mp (abs_pow_le h 3); have h9 := abs_le.mp (abs_pow_le h 9); have h11 := abs_le.mp (abs_pow_le h 11)
    norm_num at h1 h3 h9 h11 ⊢
    rw [abs_le]; constructor <;> linarith

/-- An answer of the inverse is the right one: latitude within `1e-18`, longitude within `1e-16` of its value. -/
theorem NatEarth.round_trip (self : NatEarth) (lam phi x y lam' phi' : ℝ) (h : |phi| ≤ π / 2)
    (ok : NatEarth.forward self lam phi = .ok (x, y)) (hy : |y| ≤ 0.8707 * 0.52 * π)
    (inv : NatEarth.inverse self x y = .ok (lam', phi')) :
    |phi' - phi| ≤ 1e-18 ∧ |lam' - lam| ≤ 1e-16 * |lam| := by
  have hpi := pi_lt_d4
  have hf : NatEarth.forward self lam phi = .ok (lam * natA phi, natF phi) := rfl
  rw [hf] at ok; cases ok
  unfold NatEarth.inverse at inv
  simp only [num_abs, num_pi, pure_ok, throw_error, clampF_eq hy] at inv
  obtain ⟨r, hr, -, hz⟩ := guard_loop (ε := Gen.engine.TransformError) (fun z => (natF z - natF phi) / natF' z) (tol := 1.0e-11)
    (n := 100) (z0 := natF phi) (fun a s => rfl) (by norm_num) (by norm_num) (I := Set.univ) trivial (fun _ _ => trivial)
  unfold natF natF' at hr
  unfold natF at inv
  rw [hr] at inv
  simp only [ok_bind] at inv
  split at inv
  · cases inv
  · next h0 =>
    obtain ⟨z, -, e, hz⟩ := hz h0
    obtain ⟨i1, i2, i3⟩ := globe.on_globe_sound inv
    rw [← i1, ← i2]
    have hb : |r.1| ≤ 1.5709 := by norm_num at hpi i3 ⊢; linarith
    have hb' : |phi| ≤ 1.5709 := by norm_num at hpi ⊢; linarith
    have h1 := newton_answer hasDerivAt_natF hasDerivAt_natF' (B := 1.5709) (by norm_num) (fun z => natF_slope) (fun z => natF_curvature)
      (by norm_num at hpi ⊢; linarith) hb' e hz
    have h2 : |r.1 - phi| ≤ 1e-18 := h1.trans (by norm_num)
    refine ⟨(globe.cap_near _ h).trans h2, ?_⟩
    have h3 : |natA phi - natA r.1| ≤ 7e-18 := by
      refine (natA_lipschitz hb' hb).trans ?_
      rw [abs_sub_comm]; norm_num at h2 ⊢; linarith
    have h4 := abs_lon_sub_le (lam := lam) (C := 1) (e := 0) (by norm_num) h3 (by norm_num) (natA_lower hb)
    rw [show lam * (1 * natA phi / natA r.1) = lam * natA phi / natA r.1 by ring] at h4
    refine h4.trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

/-! ## `natearth2` -/

noncomputable def nat2F (t : ℝ) : ℝ :=
  t * (1.01183 + t * t * (t * t) * (t * t * (t * t)) * (-0.02625 + 0.01926 * (t * t) + -0.00396 * (t * t * (t * t))))
noncomputable def nat2F' (t : ℝ) : ℝ :=
  1.01183 + t * t * (t * t) * (t * t * (t * t)) * (9.0 * -0.02625 + 11.0 * 0.01926 * (t * t) + 13.0 * -0.00396 * (t * t * (t * t)))
noncomputable def nat2F'' (t : ℝ) : ℝ := -1.89 * t ^ 7 + 2.1186 * t ^ 9 - 0.61776 * t ^ 11

theorem hasDerivAt_nat2F (t : ℝ) : HasDerivAt nat2F (nat2F' t) t := by
  have : nat2F = fun t : ℝ => 1.01183 * t + -0.02625 * t ^ 9 + 0.01926 * t ^ 11 - 0.00396 * t ^ 13 := by
    funext t; unfold nat2F; norm_num; ring
  rw [this]
  refine (((((hasDerivAt_id t).const_mul 1.01183).add ((hasDerivAt_pow 9 t).const_mul (-0.02625))).add
    ((hasDerivAt_pow 11 t).const_mul 0.01926)).sub ((hasDerivAt_pow 13 t).const_mul 0.00396)).congr_deriv ?_
  unfold nat2F'; norm_num; ring

theorem hasDerivAt_nat2F' (t : ℝ) : HasDerivAt nat2F' (nat2F'' t) t := by
  have : nat2F' = fun t : ℝ => 1.01183 + -0.23625 * t ^ 8 + 0.21186 * t ^ 10 - 0.05148 * t ^ 12 := by
    funext t; unfold nat2F'; norm_num; ring
  rw [this]
  refine ((((hasDerivAt_pow 8 t).const_mul (-0.23625)).const_add 1.01183).add
    ((hasDerivAt_pow 10 t).const_mul 0.21186) |>.sub ((hasDerivAt_pow 12 t).const_mul 0.05148)).congr_deriv ?_
  unfold nat2F''; norm_num; ring

theorem nat2F_slope {t : ℝ} (h : |t| ≤ 1.5709) : 0.01 ≤ nat2F' t := by
  have h1 := sq_le_of_abs h
  have h0 := sq_nonneg t
  have e : nat2F' t = 1.01183 - (t ^ 2) ^ 4 * (0.23625 - 0.21186 * t ^ 2 + 0.05148 * (t ^ 2) ^ 2) := by
    unfold nat2F'; norm_num; ring
  rw [e]
  generalize t ^ 2 = u at *
  have key : ∀ a b c : ℝ, 0 ≤ u → u ≤ b → 0.23625 - 0.21186 * u + 0.05148 * u ^ 2 ≤ c → 0 ≤ c → b ^ 4 * c ≤ 1.00183 →
      0.01 ≤ 1.01183 - u ^ 4 * (0.23625 - 0.21186 * u + 0.05148 * u ^ 2) := by
    intro a b c hu hb hc hc0 hbc
    have h2 : u ^ 4 * (0.23625 - 0.21186 * u + 0.05148 * u ^ 2) ≤ b ^ 4 * c :=
      (mul_le_mul_of_nonneg_left hc (pow_nonneg hu 4)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hb 4) hc0)
    norm_num at h2 hbc ⊢; linarith
  norm_num at h1
  rcases le_total u 1.2 with h2 | h2
  · exact key 0 1.2 0.24 h0 h2 (by norm_num at h2 ⊢; nlinarith) (by norm_num) (by norm_num)
  rcases le_total u 1.8 with h3 | h3
  · exact key 0 1.8 0.0563 h0 h3 (by norm_num at h2 h3 ⊢; nlinarith) (by norm_num) (by norm_num)
  rcases le_total u 2.2 with h4 | h4
  · exact key 0 2.2 0.0218 h0 h4 (by norm_num at h3 h4 ⊢; nlinarith) (by norm_num) (by norm_num)
  rcases le_total u 2.4 with h5 | h5
  · exact key 0 2.4 0.0244 h0 h5 (by norm_num at h4 h5 ⊢; nlinarith) (by norm_num) (by norm_num)
  · exact key 0 2.468 0.02695 h0 (by norm_num; linarith) (by norm_num at h5 ⊢; nlinarith) (by norm_num) (by norm_num)

theorem nat2F_curvature {t : ℝ} (h : |t| ≤ 1.5709) : |nat2F'' t| ≤ 300 := by
  have h5 := abs_le.mp (abs_pow_le h 7); have h7 := abs_le.mp (abs_pow_le h 9); have h9 := abs_le.mp (abs_pow_le h 11)
  unfold nat2F''
  norm_num at h5 h7 h9 ⊢
  rw [abs_le]; constructor <;> linarith

/-- An answer of the inverse that is on the sphere is the right one, to `1e-17`. -/
theorem NatEarth2.round_trip (self : NatEarth2) (lam phi x y lam' phi' : ℝ) (h : |phi| ≤ π / 2)
    (ok : NatEarth2.forward self lam phi = .ok (x, y)) (hy : |y| ≤ 0.84719 * 0.535117535153096 * π)
    (inv : NatEarth2.inverse self x y = .ok (lam', phi')) (h' : |phi'| ≤ π / 2) : |phi' - phi| ≤ 1e-17 := by
  have hpi := pi_lt_d4
  have hf : ∃ X, NatEarth2.forward self lam phi = .ok (X, nat2F phi) := ⟨_, rfl⟩
  obtain ⟨X, hf⟩ := hf
  rw [hf] at ok; cases ok
  unfold NatEarth2.inverse at inv
  simp only [num_abs, num_pi, pure_ok, throw_error, clampF_eq hy] at inv
  obtain ⟨r, hr, -, hz⟩ := guard_loop (ε := Gen.engine.TransformError) (fun z => (nat2F z - nat2F phi) / nat2F' z) (tol := 1.0e-11)
    (n := 100) (z0 := nat2F phi) (fun a s => rfl) (by norm_num) (by norm_num) (I := Set.univ) trivial (fun _ _ => trivial)
  unfold nat2F nat2F' at hr
  unfold nat2F at inv
  rw [hr] at inv
  simp only [ok_bind] at inv
  split at inv
  · cases inv
  · next h0 =>
    obtain ⟨z, -, e, hz⟩ := hz h0
    cases inv
    exact (newton_answer hasDerivAt_nat2F hasDerivAt_nat2F' (B := 1.5709) (by norm_num) (fun z => nat2F_slope) (fun z => nat2F_curvature)
      (by norm_num at hpi ⊢; linarith) (by norm_num at hpi ⊢; linarith) e hz).trans (by norm_num)

/-! ## `poly` on the sphere -/

/-- The American polyconic: every parallel but the equator is an arc of the circle of radius `cot phi` centred on the
central meridian, at `cot phi` from it. -/
theorem Poly.parallel_circle (self : Poly ℝ) (lam phi x y : ℝ) (hs : self.meridian = none) (h : 1.0e-10 < |phi|)
    (ok : Poly.forward self lam phi = .ok (x, y)) :
    x ^ 2 + (y - (phi - self.phi0) - 1 / tan phi) ^ 2 = (1 / tan phi) ^ 2 := by
  unfold Poly.forward at ok
  simp only [hs, num_abs, num_tan, num_sin, num_cos, lit1, pure_ok] at ok
  rw [ite_eq_right (not_le.mpr h)] at ok
  cases ok
  linear_combination (1 / tan phi) ^ 2 * sin_sq_add_cos_sq (lam * sin phi)

/-! ## `rpoly`: the parallels are circles too, and meet every meridian at a right angle by its half angle -/

theorem Rpoly.parallel_circle (self : Rpoly ℝ) (lam phi x y : ℝ) (h : 1.0e-9 ≤ |phi|)
    (ok : Rpoly.forward self lam phi = .ok (x, y)) :
    x ^ 2 + (y - (phi - self.phi0) - 1 / tan phi) ^ 2 = (1 / tan phi) ^ 2 := by
  unfold Rpoly.forward at ok
  simp only [num_abs, num_tan, num_sin, num_cos, num_atan, lit1, lit2, pure_ok] at ok
  rw [ite_eq_right (not_lt.mpr h)] at ok
  cases ok
  generalize 2 * arctan _ = a
  linear_combination (1 / tan phi) ^ 2 * sin_sq_add_cos_sq a

/-! ## `urm5` -/

theorem Urm5.forward_ok (self : Urm5 ℝ) (lam phi : ℝ) (h0 : 0 < self.n) (h1 : self.n ≤ 1) :
    ∃ y, Urm5.forward self lam phi = .ok (self.m * lam * √(1 - (self.n * sin phi) ^ 2), y) := by
  have hs : |self.n * sin phi| ≤ 1 := by
    rw [abs_mul, abs_of_pos h0]; nlinarith [abs_sin_le_one phi, abs_nonneg (sin phi)]
  unfold Urm5.forward
  simp only [num_sin, num_cos]
  rw [aasin_of_le_one hs]
  simp only [mapError_ok, ok_bind, pure_ok, cos_arcsin]
  exact ⟨_, rfl⟩

/-! ## `vandg` -/

/-- The domain of the forward: every latitude up to `1e-10` past the pole, in units of 90 degrees. -/
theorem Vandg.forward_refuses (self : Vandg) (lam phi : ℝ) (h : 1 + 1.0e-10 < |phi / (π / 2)|) :
    Vandg.forward self lam phi = .error .OutsideDomain := by
  unfold Vandg.forward VANDG_TOL
  simp only [num_abs, fracPi2_real, lit1]
  rw [ite_eq_left (by linarith)]; rfl

theorem Vandg.equator (self : Vandg) (lam : ℝ) : Vandg.forward self lam 0 = .ok (lam, 0) := by
  unfold Vandg.forward VANDG_TOL
  simp only [num_abs, fracPi2_real, lit1, lit0, zero_div, abs_zero]
  rw [ite_eq_right (by norm_num)]
  simp only [pure_ok, throw_error]
  norm_num

/-- `vandg3` keeps its parallels straight: the ordinate does not depend on the longitude. -/
theorem Vandg23.third_parallels (self : Vandg23) (lam phi x y : ℝ) (h3 : self.third = true)
    (h0 : 1.0e-10 ≤ |lam|) (hp : 0 ≤ phi) (ok : Vandg23.forward self lam phi = .ok (x, y)) :
    y = π * (|2 / π * phi| / (1 + √(1 - |2 / π * phi| * |2 / π * phi|))) := by
  unfold Vandg23.forward at ok
  simp only [num_abs, num_pi, num_sqrt, h3, ite_true, lit0, lit1, lit2, pure_ok, not_lt.mpr h0, ite_false, not_lt.mpr hp] at ok
  have : (if 1 - |2 / π * phi| * |2 / π * phi| < 0 then 0 else √(1 - |2 / π * phi| * |2 / π * phi|)) =
      √(1 - |2 / π * phi| * |2 / π * phi|) := by
    split
    · next h => exact (sqrt_eq_zero_of_nonpos h.le).symm
    · rfl
  rw [this] at ok
  split at ok <;> (cases ok; rfl)

end ProjModel.Gen.projections.more

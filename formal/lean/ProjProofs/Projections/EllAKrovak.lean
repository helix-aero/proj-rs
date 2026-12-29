import ProjProofs.LemmasB
import ProjModel.Gen.projections.krovak.s02
import ProjProofs.Core.Ellipsoid

/-! # `krovak`: what `build` stores -/

namespace ProjModel.Gen.projections.krovak

open Real LemmasB

/-- What the step keeps of the ellipsoid it is given: nothing. The projection is defined on the one of Bessel. -/
theorem bessel_ellipsoid : ∃ b : Gen.ellipsoid.Ellipsoid ℝ,
    Gen.ellipsoid.Ellipsoid.try_from_a_es (BESSEL_A : ℝ) (BESSEL_ES : ℝ) = .ok b ∧ b.Valid ∧ b.a = 6377397.155 := by
  obtain ⟨h1, h2⟩ := Gen.ellipsoid.Ellipsoid.try_from_a_es_spec (BESSEL_A : ℝ) (BESSEL_ES : ℝ)
  have a : (BESSEL_A : ℝ) = 6377397.155 := rfl
  have e : (BESSEL_ES : ℝ) = 0.006674372230614 := rfl
  obtain ⟨b, hb⟩ := h2.mpr ⟨by rw [a]; norm_num, by rw [e]; norm_num, by rw [e]; norm_num⟩
  exact ⟨b, hb, (h1 b hb).1, (h1 b hb).2.1.trans a⟩

/-- `+proj=krovak` and `+proj=mod_krovak`, latitude of origin away from the poles and `k_0 > 0`: every field that the
round trip assumes (`Krovak.Built`), in a frame on the ellipsoid of Bessel whatever the ellipsoid asked. -/
theorem build_built (name : String) (hname : name = "krovak" ∨ name = "mod_krovak") (params : Gen.engine.Params)
    (frame : Gen.engine.Frame ℝ)
    (hp : Gen.engine.Params.flag (α := ℝ) params "lat_0" = true → |frame.phi0| < π / 2)
    (hk : (Gen.engine.Params.flag (α := ℝ) params "k" = true ∨ Gen.engine.Params.flag (α := ℝ) params "k_0" = true) →
      0 < frame.k0) :
    ∃ o : Krovak ℝ, ∃ lam0 : ℝ, ∃ b : Gen.ellipsoid.Ellipsoid ℝ, b.Valid ∧ b.a = 6377397.155 ∧ build name params frame =
        .ok (some (Gen.engine.classic_step { frame with lam0 := lam0, earth := b, factor_es := b.es', factor_one_es := b.one_es }
          (Krovak.toKernel o))) ∧
      0 < o.alpha ∧ 0 < o.k ∧ o.k_pow = o.k ^ (-1 / o.alpha) ∧ o.inv_alpha = 1 / o.alpha ∧ 0 < o.n ∧
      o.sin_s0 = o.n ∧ o.inv_n = 1 / o.n ∧ 0 < o.rho0 ∧ 0 < o.tan_s0 ∧ o.rho_num = o.rho0 * o.tan_s0 ^ o.n ∧
      o.sin_ad ^ 2 + o.cos_ad ^ 2 = 1 ∧ 0 ≤ o.e ∧ o.e < 1 ∧ o.n ≤ 1 ∧
      (o.modified = true ↔ name = "mod_krovak") := by
  set phi0 := if Gen.engine.Params.flag (α := ℝ) params "lat_0" = true then frame.phi0
    else (DEFAULT_PHI0 : ℝ) with hphi0
  have hphi : |phi0| < π / 2 := by
    rw [hphi0]; split
    · rename_i h; exact hp h
    · have := pi_gt_three
      show |(0.863937979737193 : ℝ)| < π / 2
      rw [abs_of_pos (by norm_num)]; norm_num; linarith
  set k0 := if Gen.engine.Params.flag (α := ℝ) params "k" = true ∨
    Gen.engine.Params.flag (α := ℝ) params "k_0" = true then frame.k0 else (0.9999 : ℝ) with hk0
  have hkp : 0 < k0 := by
    rw [hk0]; split
    · rename_i h; exact hk h
    · norm_num
  have es0 : (0 : ℝ) ≤ BESSEL_ES := by show (0 : ℝ) ≤ 0.006674372230614; norm_num
  have es1 : (BESSEL_ES : ℝ) < 1 := by show (0.006674372230614 : ℝ) < 1; norm_num
  set e := √(BESSEL_ES : ℝ) with he
  have he0 : 0 ≤ e := sqrt_nonneg _
  have he1 : e < 1 := by rw [he, sqrt_lt' one_pos]; simpa using es1
  set alpha := √(1 + BESSEL_ES * cos phi0 ^ (4 : ℤ) / (1 - BESSEL_ES)) with halpha
  have hal1 : 1 ≤ alpha := by
    rw [halpha]
    refine le_sqrt_of_sq_le ?_
    have : 0 ≤ (BESSEL_ES : ℝ) * cos phi0 ^ (4 : ℤ) / (1 - BESSEL_ES) :=
      div_nonneg (mul_nonneg es0 (Even.zpow_nonneg (by decide) _)) (by linarith)
    linarith
  have hal : 0 < alpha := by linarith
  have htan : ∀ a : ℝ, |a| < π / 2 → 0 < tan (a / 2 + π / 4) := fun a h => by
    obtain ⟨l, u⟩ := abs_lt.mp h
    exact tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hu : |arcsin (sin phi0 / alpha)| < π / 2 := by
    have : |sin phi0 / alpha| < 1 := by
      rw [abs_div, abs_of_pos hal, div_lt_one hal]
      exact lt_of_lt_of_le (not_le.mp (abs_sin_lt hphi)) hal1
    obtain ⟨l, u⟩ := abs_lt.mp this
    rw [abs_lt]
    exact ⟨neg_pi_div_two_lt_arcsin.mpr l, arcsin_lt_pi_div_two.mpr u⟩
  have hg : 0 < ((1 + e * sin phi0) / (1 - e * sin phi0)) ^ (alpha * e / 2) := by
    have a : |e * sin phi0| < 1 := by
      rw [abs_mul, abs_of_nonneg he0]; exact lt_of_le_of_lt (mul_le_of_le_one_right he0 (abs_sin_le_one _)) he1
    obtain ⟨l, u⟩ := abs_lt.mp a
    exact rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _
  set k := tan (arcsin (sin phi0 / alpha) / 2 + π / 4) / tan (phi0 / 2 + π / 4) ^ alpha *
    ((1 + e * sin phi0) / (1 - e * sin phi0)) ^ (alpha * e / 2) with hkk
  have hkpos : 0 < k := mul_pos (div_pos (htan _ hu) (rpow_pos_of_pos (htan _ hphi) _)) hg
  have s0 : (0 : ℝ) < S0 ∧ (S0 : ℝ) < π / 2 := by
    have := pi_gt_three
    show (0 : ℝ) < 1.37008346281555 ∧ (1.37008346281555 : ℝ) < π / 2
    constructor
    · norm_num
    · norm_num; linarith
  have hn : 0 < sin (S0 : ℝ) := sin_pos_of_pos_of_lt_pi s0.1 (by linarith [pi_pos, s0.2])
  have hT : 0 < tan ((S0 : ℝ) / 2 + π / 4) :=
    tan_pos_of_pos_of_lt_pi_div_two (by linarith [pi_pos, s0.1]) (by linarith [s0.2])
  set rho0 := k0 * (√(1 - BESSEL_ES) / (1 - BESSEL_ES * sin phi0 ^ (2 : ℤ))) / tan (S0 : ℝ) with hrho
  have hrho0 : 0 < rho0 := by
    have d : 0 < 1 - (BESSEL_ES : ℝ) * sin phi0 ^ (2 : ℤ) := by
      have a := sin_sq_le_one phi0
      rw [zpow_two, ← sq]; nlinarith [sq_nonneg (sin phi0)]
    exact div_pos (mul_pos hkp (div_pos (sqrt_pos.mpr (by linarith)) d))
      (tan_pos_of_pos_of_lt_pi_div_two s0.1 s0.2)
  obtain ⟨b, hb, hbv, hba⟩ := bessel_ellipsoid
  have one : (1.0 : ℝ) = 1 := by norm_num
  have two : (2.0 : ℝ) = 2 := by norm_num
  have neg1 : (-1.0 : ℝ) = -1 := by norm_num
  rcases hname with rfl | rfl
  all_goals
    unfold build
    simp only [bind, Except.bind, pure, Except.pure, hb, Except.toOption, Option.getD]
    num_goal
    simp only [one, two, neg1, fracPi4_real, ← hphi0, ← hk0, ← he, ← halpha]
    rw [if_neg (htan _ hphi).ne']
    refine ⟨_, _, b, hbv, hba, rfl, hal, hkpos, rfl, rfl, hn, rfl, rfl, hrho0, hT, rfl, sin_sq_add_cos_sq _, he0, he1, sin_le_one _, ?_⟩
    simp

end ProjModel.Gen.projections.krovak

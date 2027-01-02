import ProjProofs.LemmasB
import ProjModel.Gen.projections.healpix.s01

/-! # `healpix`: equal-area cells -/

namespace ProjModel.Gen.projections.healpix

open Real LemmasB

theorem sign_pos {v : ℝ} (h : 0 < v) : sign v = 1 := by unfold sign; num_goal; rw [ite_eq_left h]
theorem sign_neg {v : ℝ} (h : v < 0) : sign v = -1 := by
  unfold sign; num_goal; rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h]

/-- The cell of a longitude: one of four, whose centre is within `π/4`. -/
theorem cell {lam : ℝ} (h1 : -π ≤ lam) (h2 : lam ≤ π) (c : ℤ)
    (hc : c = if 4 ≤ ⌊2 * lam / π + 2⌋ then 3 else ⌊2 * lam / π + 2⌋) :
    |lam - (-3 * (π / 4) + π / 2 * c)| ≤ π / 4 ∧ 0 ≤ c ∧ c ≤ 3 ∧
      (c < 3 → lam < -3 * (π / 4) + π / 2 * c + π / 4) := by
  have hp := pi_pos
  have f1 := Int.floor_le (2 * lam / π + 2)
  have f2 := Int.lt_floor_add_one (2 * lam / π + 2)
  have e : π / 2 * (2 * lam / π + 2) = lam + π := by field_simp
  have f0 : 0 ≤ ⌊2 * lam / π + 2⌋ := by
    apply Int.floor_nonneg.mpr
    have : 0 ≤ π / 2 * (2 * lam / π + 2) := by rw [e]; linarith
    exact nonneg_of_mul_nonneg_right this (by positivity)
  split at hc
  · rename_i h4
    have h4' : (4 : ℝ) ≤ ⌊2 * lam / π + 2⌋ := by exact_mod_cast h4
    have := mul_le_mul_of_nonneg_left (h4'.trans f1) (by positivity : 0 ≤ π / 2)
    rw [e] at this
    subst hc
    refine ⟨?_, by norm_num, le_rfl, fun h => absurd h (lt_irrefl _)⟩
    rw [abs_le]; push_cast
    constructor <;> linarith
  · rename_i h4
    have g1 := mul_le_mul_of_nonneg_left f1 (by positivity : 0 ≤ π / 2)
    have g2 := mul_lt_mul_of_pos_left f2 (by positivity : 0 < π / 2)
    rw [e, ← hc] at g1 g2
    refine ⟨?_, by omega, by omega, fun _ => by linarith⟩
    rw [abs_le]
    constructor <;> linarith

theorem pick {β : Type} (n c : ℤ) (F : ℝ → β) (hc : c = if 4 ≤ n then 3 else n) :
    (if (4 : ℝ) ≤ (n : ℝ) then F 3 else F n) = F c := by
  by_cases h : 4 ≤ n
  · rw [ite_eq_left h] at hc
    rw [ite_eq_left (by exact_mod_cast h), hc]; norm_num
  · rw [ite_eq_right h] at hc
    rw [ite_eq_right (by exact_mod_cast h), hc]

theorem n3 : (3.0 : ℝ) = 3 := by norm_num
theorem n8 : (8.0 : ℝ) = 8 := by norm_num

/-- The sphere's inverse undoes its forward: the equatorial band, and the four triangles of each cap. -/
theorem sphere_round_trip {lam phi : ℝ} (h1 : -π ≤ lam) (h2 : lam ≤ π) (hp : |phi| < π / 2) :
    healpix_inverse_sphere (healpix_sphere lam phi).1 (healpix_sphere lam phi).2 = (lam, phi) := by
  have hpi := pi_pos
  have hm := abs_lt.mp hp
  have hsin : |sin phi| = sin |phi| := by
    rcases le_total 0 phi with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h (by linarith))]
    · rw [abs_of_nonpos h, sin_neg, abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith))]
  have hcut : |phi| ≤ arcsin (2 / 3) ↔ |sin phi| ≤ 2 / 3 := by
    rw [hsin, le_arcsin_iff_sin_le ⟨by linarith [abs_nonneg phi], hp.le⟩ ⟨by norm_num, by norm_num⟩]
  by_cases hb : |phi| ≤ arcsin (2 / 3)
  · have hs := hcut.mp hb
    have hf : healpix_sphere lam phi = (lam, 3 * π / 8 * sin phi) := by
      unfold healpix_sphere
      simp only [Id.run, pure]
      num_goal
      simp only [n3, n8]
      rw [ite_eq_left hb]
    rw [hf]
    unfold healpix_inverse_sphere
    simp only [Id.run, pure]
    num_goal
    have : |3 * π / 8 * sin phi| ≤ π / 4 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc 3 * π / 8 * |sin phi| ≤ 3 * π / 8 * (2 / 3) := by gcongr
        _ = π / 4 := by ring
    simp only [n3, n8]
    rw [ite_eq_left this, show 8 * (3 * π / 8 * sin phi) / (3 * π) = sin phi by field_simp,
      arcsin_sin hm.1.le hm.2.le]
  · have hs : 2 / 3 < |sin phi| := not_le.mp (fun h => hb (hcut.mpr h))
    have hs1 : |sin phi| < 1 := not_le.mp (abs_sin_lt hp)
    obtain ⟨c, hc⟩ : ∃ c : ℤ, c = if 4 ≤ ⌊2 * lam / π + 2⌋ then 3 else ⌊2 * lam / π + 2⌋ := ⟨_, rfl⟩
    obtain ⟨k1, k2, k3, k4⟩ := cell h1 h2 c hc
    set σ := √(3 * (1 - |sin phi|)) with hσ
    have hσ2 : σ ^ 2 = 3 * (1 - |sin phi|) := by rw [hσ, sq_sqrt (by linarith)]
    have hσ0 : 0 < σ := by rw [hσ]; exact sqrt_pos.mpr (by linarith)
    have hσ1 : σ < 1 := by
      by_contra h
      nlinarith [not_lt.mp h]
    set l := -3 * (π / 4) + π / 2 * (c : ℝ) with hl
    have hf : healpix_sphere lam phi = (l + (lam - l) * σ, sign phi * (π / 4) * (2 - σ)) := by
      unfold healpix_sphere
      simp only [Id.run, pure]
      num_goal
      simp only [n3, n8]
      rw [ite_eq_right hb]
      exact pick _ c (fun k => (-3 * (π / 4) + π / 2 * k + (lam - (-3 * (π / 4) + π / 2 * k)) * σ,
        sign phi * (π / 4) * (2 - σ))) hc
    have hk := abs_le.mp k1
    have hx1 : -π ≤ l + (lam - l) * σ := by
      have : (0 : ℝ) ≤ c := by exact_mod_cast k2
      nlinarith
    have hx2 : l + (lam - l) * σ ≤ π := by
      have : (c : ℝ) ≤ 3 := by exact_mod_cast k3
      nlinarith
    -- the inverse finds the same cell
    have hcell : (if 4 ≤ ⌊2 * (l + (lam - l) * σ) / π + 2⌋ then 3 else ⌊2 * (l + (lam - l) * σ) / π + 2⌋) = c := by
      have hb : |l + (lam - l) * σ - l| ≤ π / 4 * σ := by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hσ0]; gcongr
      have hb' := abs_le.mp hb
      have e : 2 * (l + (lam - l) * σ) / π + 2 = c + 1 / 2 + 2 / π * ((lam - l) * σ) := by
        rw [hl]; field_simp; ring
      have g1 : (c : ℝ) < 2 * (l + (lam - l) * σ) / π + 2 := by
        rw [e]
        have : 2 / π * (-(π / 4)) < 2 / π * ((lam - l) * σ) := by gcongr; nlinarith
        rw [show 2 / π * (-(π / 4)) = -(1 / 2) by field_simp; norm_num] at this
        linarith
      have g2 : 2 * (l + (lam - l) * σ) / π + 2 < c + 1 := by
        rw [e]
        have : 2 / π * ((lam - l) * σ) < 2 / π * (π / 4) := by gcongr; nlinarith
        rw [show 2 / π * (π / 4) = 1 / 2 by field_simp; norm_num] at this
        linarith
      rw [Int.floor_eq_iff.mpr ⟨g1.le, g2⟩, ite_eq_right (by omega)]
    have hy : |sign phi * (π / 4) * (2 - σ)| = π / 4 * (2 - σ) ∧
        sign (sign phi * (π / 4) * (2 - σ)) * arcsin (1 - σ ^ 2 / 3) = phi := by
      have e : 1 - σ ^ 2 / 3 = sin |phi| := by rw [hσ2, hsin]; ring
      rw [e, arcsin_sin (by linarith [abs_nonneg phi]) hp.le]
      have hq : 0 < π / 4 * (2 - σ) := by have : 0 < 2 - σ := by linarith
                                          positivity
      rcases lt_trichotomy phi 0 with h | h | h
      · rw [sign_neg h, sign_neg (by linarith), abs_of_neg h, show -1 * (π / 4) * (2 - σ) = -(π / 4 * (2 - σ)) by ring,
          abs_neg, abs_of_pos hq]
        exact ⟨rfl, by ring⟩
      · rw [h, sin_zero, abs_zero] at hs; norm_num at hs
      · rw [sign_pos h, sign_pos (by linarith), abs_of_pos h, one_mul, abs_of_pos hq]
        exact ⟨rfl, by ring⟩
    rw [hf]
    unfold healpix_inverse_sphere
    simp only [Id.run, pure]
    num_goal
    simp only [n3, n8]
    rw [hy.1, ite_eq_right (by nlinarith), ite_eq_left (by nlinarith),
      show 2 - 4 * (π / 4 * (2 - σ)) / π = σ by field_simp; ring]
    simp only [zpow_ofNat, hy.2]
    rw [pick _ c (fun k => (-3 * (π / 4) + π / 2 * k + (l + (lam - l) * σ - (-3 * (π / 4) + π / 2 * k)) / σ, phi)) hcell.symm]
    simp only [← hl]
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hσ0.ne', add_sub_cancel]

/-- `healpix` on the sphere or the ellipsoid, with any `rot_xy`: an answer of the inverse to a forward has the exact
longitude, and as latitude the authalic inverse of the authalic latitude; nothing else is lost. -/
theorem Healpix.back (self : Healpix ℝ) (hr : self.rhealpix = false) (hR : self.radius ≠ 0) {lam phi x y : ℝ} (h1 : -π ≤ lam) (h2 : lam ≤ π)
    (hp : |Healpix.auth_forward self phi| < π / 2) (p : ℝ × ℝ) (ok : Healpix.forward self lam phi = .ok (x, y))
    (back : Healpix.inverse self x y = .ok p) :
    p = (lam, Healpix.auth_inverse self (Healpix.auth_forward self phi)) := by
  have h := sphere_round_trip h1 h2 hp
  unfold Healpix.forward rotate at ok
  num_at ok
  simp only [hr, Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq, cos_neg, sin_neg] at ok
  set u := (healpix_sphere lam (Healpix.auth_forward self phi)).1
  set v := (healpix_sphere lam (Healpix.auth_forward self phi)).2
  have e : rotate (x / self.radius) (y / self.radius) self.rot = (u, v) := by
    unfold rotate
    num_goal
    rw [← ok.1, ← ok.2, mul_div_cancel_right₀ _ hR, mul_div_cancel_right₀ _ hR]
    refine Prod.ext ?_ ?_
    · linear_combination u * sin_sq_add_cos_sq self.rot
    · linear_combination v * sin_sq_add_cos_sq self.rot
  unfold Healpix.inverse at back
  simp only [bind, Except.bind, pure, Except.pure, hr, ndiv, Bool.false_eq_true, ite_false, e, h] at back
  split at back
  · cases back
  · simp only [Except.ok.injEq] at back
    exact back.symm

/-- On the sphere, the point itself. -/
theorem Healpix.round_trip (self : Healpix ℝ) (hr : self.rhealpix = false) (hR : self.radius ≠ 0) (hs : self.ellipsoidal = false)
    {lam phi x y : ℝ} (h1 : -π ≤ lam) (h2 : lam ≤ π) (hp : |phi| < π / 2) (p : ℝ × ℝ)
    (ok : Healpix.forward self lam phi = .ok (x, y)) (back : Healpix.inverse self x y = .ok p) : p = (lam, phi) := by
  have e : ∀ t, Healpix.auth_forward self t = t := fun t => by
    unfold Healpix.auth_forward; simp only [hs, Bool.false_eq_true, ite_false]
  have e' : ∀ t, Healpix.auth_inverse self t = t := fun t => by
    unfold Healpix.auth_inverse; simp only [hs, Bool.false_eq_true, ite_false]
  have := Healpix.back self hr hR h1 h2 (by rwa [e]) p ok back
  rwa [e, e'] at this

/-! ## The caps of `rhealpix` -/

theorem quarter : (Rs.fracPi4 : ℝ) = π / 4 := by num_goal

/-- What `combine_caps` does to a point of the cap `cn` over the square `pole`, in the forward: a turn by a multiple of
a right angle about the tip of its triangle, moved to the tip of the square. -/
theorem rot_undone (k : ℤ) (h0 : -3 ≤ k) (h1 : k ≤ 3) (dx dy : ℝ) :
    let m := Rs.idx (ROT (α := ℝ)) (rotate_index (α := ℝ) k)
    let w := Rs.idx (ROT (α := ℝ)) (rotate_index (α := ℝ) (-k))
    let rx := Rs.idx (Rs.idx m 0) 0 * dx + Rs.idx (Rs.idx m 0) 1 * dy
    let ry := Rs.idx (Rs.idx m 1) 0 * dx + Rs.idx (Rs.idx m 1) 1 * dy
    Rs.idx (Rs.idx w 0) 0 * rx + Rs.idx (Rs.idx w 0) 1 * ry = dx ∧
      Rs.idx (Rs.idx w 1) 0 * rx + Rs.idx (Rs.idx w 1) 1 * ry = dy := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals
    simp only [rotate_index, ROT]
    norm_num [Rs.idx]

end ProjModel.Gen.projections.healpix

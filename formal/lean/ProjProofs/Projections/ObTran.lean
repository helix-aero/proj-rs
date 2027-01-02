import ProjProofs.Core.Infinite
import ProjProofs.LemmasC
import ProjProofs.Core.Angle
import ProjProofs.Core.Cart
import ProjProofs.Core.Frame
import ProjModel.Gen.projections.ob_tran.s03

/-! # `ob_tran`: the two rotations undo each other -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.ob_tran

open LotC

theorem asin_checked_eq (v : ℝ) (h : |v| ≤ 1) : asin_checked v = .ok (Real.arcsin v) := by
  unfold asin_checked
  simp only [num_abs, num_ge, num_gt, num_lt, one_lit, zero_lit, num_neg, fracPi2_real, num_asin, except_pure, except_throw, ONE_TOL]
  by_cases a : 1 ≤ |v|
  · have e : |v| = 1 := le_antisymm h a
    rw [if_pos a, if_neg (by rw [e]; norm_num)]
    split_ifs with c
    · rw [show v = -1 by rw [abs_of_neg c] at e; linarith, Real.arcsin_neg_one]
    · rw [show v = 1 by rw [abs_of_nonneg (not_lt.mp c)] at e; linarith, Real.arcsin_one]
  · rw [if_neg a]

theorem atan2_small_eq (y x : ℝ) (h : 1.0e-49 ^ 2 ≤ x ^ 2 + y ^ 2) : atan2_small y x = Complex.arg ⟨x, y⟩ := by
  unfold atan2_small
  simp only [num_abs, num_lt, num_atan2]
  rw [if_neg]
  rintro ⟨a, b⟩
  have := sq_lt_sq' (abs_lt.mp a).1 (abs_lt.mp a).2
  have := sq_lt_sq' (abs_lt.mp b).1 (abs_lt.mp b).2
  norm_num at *
  linarith

/-- The two rotations, for a pole of sine `sp` and cosine `cp`. -/
theorem rotation (sp cp lamp lam phi : ℝ) (hp : sp ^ 2 + cp ^ 2 = 1) (hl : lam ∈ Set.Ioc (-Real.pi) Real.pi) (hphi : |phi| ≤ Real.pi / 2)
    (h1 : 1.0e-49 ≤ Real.cos phi)
    (h2 : 1.0e-49 ^ 2 ≤ 1 - (sp * Real.sin phi - cp * Real.cos phi * Real.cos lam) ^ 2) :
    let l := Gen.angle.adjlon (atan2_small (Real.cos phi * Real.sin lam) (sp * Real.cos phi * Real.cos lam + cp * Real.sin phi) + lamp)
    let v := sp * Real.sin phi - cp * Real.cos phi * Real.cos lam
    let f := Real.arcsin v
    |v| ≤ 1 ∧ |sp * Real.sin f + cp * Real.cos f * Real.cos (l - lamp)| ≤ 1 ∧
      Real.arcsin (sp * Real.sin f + cp * Real.cos f * Real.cos (l - lamp)) = phi ∧
      atan2_small (Real.cos f * Real.sin (l - lamp)) (sp * Real.cos f * Real.cos (l - lamp) - cp * Real.sin f) = lam := by
  intro l v f
  obtain ⟨x, hx⟩ : ∃ x, x = sp * Real.cos phi * Real.cos lam + cp * Real.sin phi := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Real.cos phi * Real.sin lam := ⟨_, rfl⟩
  have s1 := Real.sin_sq_add_cos_sq phi
  have s2 := Real.sin_sq_add_cos_sq lam
  have hxy : x ^ 2 + y ^ 2 = 1 - v ^ 2 := by subst hx hy; simp only [v]; grind
  have hq : 1.0e-49 ^ 2 ≤ x ^ 2 + y ^ 2 := by rw [hxy]; exact h2
  have hq0 : 0 < x ^ 2 + y ^ 2 := lt_of_lt_of_le (by norm_num) hq
  have hv : |v| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith
  have sf : Real.sin f = v := Real.sin_arcsin (abs_le.mp hv).1 (abs_le.mp hv).2
  have cf : Real.cos f = √(x ^ 2 + y ^ 2) := by rw [Real.cos_arcsin, hxy]
  have cf0 : 0 < Real.cos f := by rw [cf]; exact Real.sqrt_pos.mpr hq0
  have nz : (⟨x, y⟩ : ℂ) ≠ 0 := by
    intro h
    have a := congrArg Complex.re h
    have b := congrArg Complex.im h
    simp at a b
    rw [a, b] at hq0; norm_num at hq0
  have nrm : ‖(⟨x, y⟩ : ℂ)‖ = Real.cos f := by
    rw [cf, Complex.norm_def, Complex.normSq_mk]; congr 1; ring
  have hsl : Real.sin (l - lamp) = y / Real.cos f := by
    simp only [l]
    rw [Real.sin_sub, Gen.angle.adjlon_sin, Gen.angle.adjlon_cos, ← Real.sin_sub, add_sub_cancel_right, ← hx, ← hy,
      atan2_small_eq _ _ hq, Complex.sin_arg, nrm]
  have hcl : Real.cos (l - lamp) = x / Real.cos f := by
    simp only [l]
    rw [Real.cos_sub, Gen.angle.adjlon_sin, Gen.angle.adjlon_cos, ← Real.cos_sub, add_sub_cancel_right, ← hx, ← hy,
      atan2_small_eq _ _ hq, Complex.cos_arg nz, nrm]
  have e1 : sp * Real.sin f + cp * Real.cos f * Real.cos (l - lamp) = Real.sin phi := by
    rw [hcl, sf]; field_simp; subst hx; simp only [v]; grind
  have e2 : Real.cos f * Real.sin (l - lamp) = Real.cos phi * Real.sin lam := by
    rw [hsl, ← hy]; field_simp
  have e3 : sp * Real.cos f * Real.cos (l - lamp) - cp * Real.sin f = Real.cos phi * Real.cos lam := by
    rw [hcl, sf]; field_simp; subst hx; simp only [v]; grind
  refine ⟨hv, ?_, ?_, ?_⟩
  · rw [e1]; exact Real.abs_sin_le_one phi
  · rw [e1]; exact Real.arcsin_sin (by linarith [(abs_le.mp hphi).1]) (abs_le.mp hphi).2
  · have c0 : 0 < Real.cos phi := lt_of_lt_of_le (by norm_num) h1
    rw [e2, e3, atan2_small_eq]
    · exact Gen.engine.arg_of _ _ c0 hl
    · have : (Real.cos phi * Real.cos lam) ^ 2 + (Real.cos phi * Real.sin lam) ^ 2 = Real.cos phi ^ 2 := by grind
      rw [this]; exact pow_le_pow_left₀ (by norm_num) h1 2

/-- `rotate` there and back is the identity, for every oblique or transverse pole, away from the two poles of the old
graticule and of the new one (`cos ≥ 1e-49`). -/
theorem ObTran.rotate_round_trip (a : ObTran ℝ) (lam phi : ℝ) (hp : a.sin_pole ^ 2 + a.cos_pole ^ 2 = 1)
    (hl : lam ∈ Set.Ioc (-Real.pi) Real.pi) (hphi : |phi| ≤ Real.pi / 2) (h1 : 1.0e-49 ≤ Real.cos phi)
    (h2 : 1.0e-49 ^ 2 ≤ 1 - (if a.transverse then Real.cos phi * Real.cos lam else
      a.sin_pole * Real.sin phi - a.cos_pole * Real.cos phi * Real.cos lam) ^ 2) :
    (a.rotate lam phi false >>= fun p => a.rotate p.1 p.2 true) = .ok (lam, phi) := by
  unfold ObTran.rotate
  by_cases ht : a.transverse = true
  · rw [if_pos ht] at h2
    obtain ⟨r1, r2, r3, r4⟩ := rotation 0 1 a.lamp lam phi (by norm_num) hl hphi h1 (by
      convert h2 using 2; ring)
    simp only [ht, if_true, ObTran.rotate_transverse, Bool.false_eq_true, if_false, num_cos, num_sin, num_mul, num_neg, num_sub, num_add,
      except_pure, zero_mul, one_mul, zero_add, zero_sub] at r1 r2 r3 r4 ⊢
    rw [show -Real.cos phi * Real.cos lam = -(Real.cos phi * Real.cos lam) by ring, asin_checked_eq _ r1]
    simp only [except_bind_ok]
    rw [asin_checked_eq _ r2]
    simp only [except_bind_ok]
    rw [r3, r4]
  · rw [if_neg ht] at h2
    obtain ⟨r1, r2, r3, r4⟩ := rotation a.sin_pole a.cos_pole a.lamp lam phi hp hl hphi h1 h2
    simp only [ht, if_true, Bool.false_eq_true, if_false, num_cos, num_sin, num_mul, num_neg, num_sub, num_add,
      except_pure] at r1 r2 r3 r4 ⊢
    rw [asin_checked_eq _ r1]
    simp only [except_bind_ok]
    rw [asin_checked_eq _ r2]
    simp only [except_bind_ok]
    rw [r3, r4]

/-- The whole operation, there and back, with any projection whose own inverse on the unit sphere or ellipsoid is exact, and a frame whose
factors are inverses of each other. -/
theorem ObTran.round_trip (a : ObTran ℝ) (c q : Gen.engine.Coord ℝ) (hp : a.sin_pole ^ 2 + a.cos_pole ^ 2 = 1)
    (hr : a.frame.prepare = .Run) (hg : a.frame.geoc = false) (ho : a.frame.over = false)
    (child : ∀ u, a.unit = .ok (some u) → ∀ l p r, u.unit_forward l p = .ok r → u.unit_inverse r.1 r.2 = .ok (l, p))
    (fm : a.frame.to_meter * a.frame.fr_meter = 1) (fv : a.frame.vto_meter * a.frame.vfr_meter = 1)
    (fa : Gen.ellipsoid.Ellipsoid.a' a.frame.earth * Gen.ellipsoid.Ellipsoid.ra' a.frame.earth = 1)
    (hx : |c.x| < Real.pi - 1.0e-12) (hy : |c.y| ≤ Real.pi / 2)
    (hl : Gen.angle.adjlon (c.x - a.frame.from_greenwich - a.frame.lam0) ∈ Set.Ioc (-Real.pi) Real.pi)
    (h1 : 1.0e-49 ≤ Real.cos c.y)
    (h2 : 1.0e-49 ^ 2 ≤ 1 - (if a.transverse then Real.cos c.y * Real.cos (c.x - a.frame.from_greenwich - a.frame.lam0) else
      a.sin_pole * Real.sin c.y - a.cos_pole * Real.cos c.y * Real.cos (c.x - a.frame.from_greenwich - a.frame.lam0)) ^ 2)
    (h : a.forward c = .ok q) : a.inverse q = .ok c := by
  obtain ⟨l, el⟩ : ∃ l, l = Gen.angle.adjlon (c.x - a.frame.from_greenwich - a.frame.lam0) := ⟨_, rfl⟩
  have g : Gen.engine.prepare_forward a.frame c.x c.y = .ok (l, c.y) := by
    rw [Gen.engine.prepare_forward_ok a.frame c.x c.y hr hg (by norm_num at hx; linarith) hy, ho, el]; rfl
  have back := Gen.engine.finish_prepare a.frame c.x c.y l c.y hr hg hx hy g
  have cl : Real.cos (c.x - a.frame.from_greenwich - a.frame.lam0) = Real.cos l := by rw [el, Gen.angle.adjlon_cos]
  rw [cl] at h2
  have rt := a.rotate_round_trip l c.y hp (el ▸ hl) hy h1 h2
  obtain ⟨p, p1, p2⟩ := bind_eq_ok rt
  unfold ObTran.forward at h
  simp only [num_isNan, num_refuse_infinite_then, Bool.false_eq_true, or_self, if_false, g, except_bind_ok, p1, except_pure] at h
  obtain ⟨u, u1, h⟩ := bind_eq_ok h
  unfold ObTran.inverse
  cases u with
  | none =>
    cases h
    simp only [u1, num_isNan, num_refuse_infinite_then, Bool.false_eq_true, or_self, if_false, except_bind_ok, except_pure, p2, back]
  | some u =>
    simp only at h
    obtain ⟨r, r1, h⟩ := bind_eq_ok h
    cases h
    have e (v w : ℝ) : (a.frame.to_meter * (a.frame.fr_meter * (Gen.ellipsoid.Ellipsoid.a' a.frame.earth * v + w)) - w) *
        Gen.ellipsoid.Ellipsoid.ra' a.frame.earth = v := by
      rw [← mul_assoc, fm, one_mul, add_sub_cancel_right, mul_right_comm, fa, one_mul]
    have e' (v w : ℝ) : a.frame.vto_meter * (a.frame.vfr_meter * (v + w)) - w = v := by rw [← mul_assoc, fv, one_mul, add_sub_cancel_right]
    simp only [u1, num_isNan, num_refuse_infinite_then, Bool.false_eq_true, or_self, if_false, except_bind_ok, except_pure, num_mul, num_add, num_sub, e, e',
      child u u1 _ _ _ r1, p2, back]

end ProjModel.Gen.projections.ob_tran

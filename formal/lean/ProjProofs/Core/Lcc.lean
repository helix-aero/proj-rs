import ProjProofs.Core.Projmath

/-! # `lcc`: the Lambert conformal conic projection -/

namespace ProjModel.Gen.lcc

open Real LemmasB projmath

theorem eps_pos : (0 : ℝ) < EPS10 := by show (0 : ℝ) < 1.0e-10; norm_num

/-! ## The cone -/

/-- What `from_radians` guarantees of the constants. -/
structure Lcc.Built (o : Lcc ℝ) : Prop where
  k0 : 0 < o.k0
  n : o.n ≠ 0
  c : 0 < o.c * o.n

theorem tsfn_pos {e φ : ℝ} (h : |φ| < π / 2) : 0 < projmath.tsfn φ (sin φ) e := by
  rw [tsfn_eq h, tan_quarter h]
  positivity

/-- Off the poles the inverse gives the longitude back exactly, and as latitude `phi2(tsfn(φ))`: nothing is lost but
what the Newton iteration of `phi2` leaves, and an iteration that does not end is an error. -/
theorem Lcc.back (self : Lcc ℝ) (hb : self.Built) (lam phi x y : ℝ) (h1 : -π < lam * self.n) (h2 : lam * self.n ≤ π)
    (hp : |phi| < π / 2) (off : ¬ |(|phi| - π / 2)| < EPS10) (ok : Lcc.fwd_unit self lam phi = .ok (x, y)) :
    Lcc.inv_unit self x y = (Rs.okOr (projmath.phi2 (projmath.tsfn phi (sin phi) self.e) self.e).toOption
      .OutsideDomain).map (fun p => (lam, p)) := by
  obtain ⟨hk, hn, hc⟩ := hb
  have ht := tsfn_pos (e := self.e) hp
  unfold Lcc.fwd_unit at ok
  num_at ok
  rw [ite_eq_right off, lcc_tsfn] at ok
  simp only [Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨hx, hy⟩ := ok
  generalize hT : projmath.tsfn phi (sin phi) self.e = t at *
  have hpw : 0 < t ^ self.n := rpow_pos_of_pos ht _
  have hroot : (t ^ self.n) ^ (1 / self.n) = t := by
    rw [← rpow_mul ht.le, mul_one_div_cancel hn, rpow_one]
  have hc0 : self.c ≠ 0 := by rintro h; rw [h, zero_mul] at hc; exact lt_irrefl _ hc
  have ex : x / self.k0 = self.c * t ^ self.n * sin (lam * self.n) := by
    rw [← hx]; field_simp
  have ey : self.rho0 - y / self.k0 = self.c * t ^ self.n * cos (lam * self.n) := by
    rw [← hy]; field_simp; ring
  have hfil : ∀ o : Option ℝ, o.filter (fun phi => Num.isFinite phi) = o := by intro o; cases o <;> rfl
  have hend : ∀ (o : Option ℝ) (l : ℝ), l = lam →
      ((Rs.okOr o Gen.error.ProjectionError.OutsideDomain).bind fun p => Except.ok (l, p)) =
        (Rs.okOr o Gen.error.ProjectionError.OutsideDomain).map (fun p => (lam, p)) := by
    intro o l hl; rw [hl]; cases o <;> rfl
  unfold Lcc.inv_unit
  simp only [hfil, bind]
  num_goal
  simp only [fmath_hypot, ex, ey]
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hcn : self.c < 0 := by nlinarith
    have hr : √((self.c * t ^ self.n * sin (lam * self.n)) ^ 2 + (self.c * t ^ self.n * cos (lam * self.n)) ^ 2) =
        -(self.c * t ^ self.n) := by
      have := sqrt_polar (K := -(self.c * t ^ self.n)) (by nlinarith) (lam * self.n)
      simpa only [neg_mul, neg_sq] using this
    have hne : ¬ -(self.c * t ^ self.n) = 0 := by
      have : self.c * t ^ self.n ≠ 0 := mul_ne_zero hc0 hpw.ne'
      simpa using this
    simp only [hr, ite_eq_right hne, ite_eq_left hneg, neg_neg, mul_div_cancel_left₀ _ hc0, hroot]
    exact hend _ _ (by
      rw [arg_of (r := -(self.c * t ^ self.n)) (θ := lam * self.n) (by nlinarith) (by ring) (by ring) h1 h2,
        mul_div_cancel_right₀ _ hn])
  · have hcp : 0 < self.c := by
      by_contra h
      nlinarith [not_lt.mp h]
    have hr := sqrt_polar (K := self.c * t ^ self.n) (by positivity) (lam * self.n)
    have hne : ¬ self.c * t ^ self.n = 0 := mul_ne_zero hc0 hpw.ne'
    simp only [hr, ite_eq_right hne, ite_eq_right (not_lt.mpr hpos.le), mul_div_cancel_left₀ _ hc0, hroot]
    exact hend _ _ (by
      rw [arg_of (r := self.c * t ^ self.n) (θ := lam * self.n) (by positivity) rfl rfl h1 h2,
        mul_div_cancel_right₀ _ hn])

/-- On the sphere the round trip is exact. -/
theorem Lcc.sphere_round_trip (self : Lcc ℝ) (hb : self.Built) (he : self.e = 0) (lam phi x y : ℝ)
    (h1 : -π < lam * self.n) (h2 : lam * self.n ≤ π) (hp : |phi| < π / 2) (hb' : |tan phi| < 2 ^ 27)
    (off : ¬ |(|phi| - π / 2)| < EPS10) (ok : Lcc.fwd_unit self lam phi = .ok (x, y)) :
    Lcc.inv_unit self x y = .ok (lam, phi) := by
  rw [Lcc.back self hb lam phi x y h1 h2 hp off ok, he, phi2_sphere hp hb']
  rfl

/-- On the ellipsoid, for `e ≤ 0.9` and up to `sinh ψ = 1e7`, when the Newton iteration ends within its five rounds:
the longitude comes back exactly and the latitude within the tolerance of the iteration. -/
theorem Lcc.ellipsoid_round_trip (self : Lcc ℝ) (hb : self.Built) (h0 : 0 ≤ self.e) (he : self.e ≤ 0.9)
    (lam phi x y φ' : ℝ) (h1 : -π < lam * self.n) (h2 : lam * self.n ≤ π) (hp : |phi| < π / 2)
    (off : ¬ |(|phi| - π / 2)| < EPS10) (ok : Lcc.fwd_unit self lam phi = .ok (x, y)) (ts : ℝ)
    (hts : ts = projmath.tsfn phi (sin phi) self.e) (hs : |(1 / ts - ts) / 2| ≤ 1e7)
    (conv : projmath.phi2 ts self.e = .ok φ') :
    Lcc.inv_unit self x y = .ok (lam, φ') ∧ |φ' - phi| ≤ 2 ^ (-27 : ℤ) / 5 * max 1 |(1 / ts - ts) / 2| *
      (1 + exp (self.e * artanh self.e + 3e-21) / (1 - self.e ^ 2)) + 5e-21 / (1 - self.e ^ 2) := by
  subst hts
  rw [Lcc.back self hb lam phi x y h1 h2 hp off ok, conv]
  exact ⟨rfl, phi2_tsfn h0 he hp hs conv⟩

/-- The pole of the cone is a point: every longitude gives it, and the inverse answers longitude `0`. -/
theorem Lcc.pole (self : Lcc ℝ) (hk : self.k0 ≠ 0) (hn : 0 < self.n) (lam : ℝ) :
    Lcc.fwd_unit self lam (π / 2) = .ok (0, self.k0 * self.rho0) ∧
      Lcc.inv_unit self 0 (self.k0 * self.rho0) = .ok (0, π / 2) := by
  have hp := pi_pos
  constructor
  · have h0 : |(|π / 2| - π / 2)| < (EPS10 : ℝ) := by
      rw [abs_of_pos (show 0 < π / 2 by linarith), sub_self, abs_zero]
      exact eps_pos
    unfold Lcc.fwd_unit
    num_goal
    rw [ite_eq_left h0,
      ite_eq_right (not_le.mpr (by positivity))]
    simp
  · unfold Lcc.inv_unit
    num_goal
    rw [mul_div_cancel_left₀ _ hk, zero_div, sub_self, fmath_hypot]
    simp [hn]

/-- A Rust guard, `if c { return Err(e) }`, and what follows it. -/
theorem guard {ε β : Type} {c : Prop} [Decidable c] {e : ε} {k : PUnit → Except ε β} {r : β}
    (h : (if c then (throw e >>= k) else k ⟨⟩) = .ok r) : ¬ c ∧ k ⟨⟩ = .ok r := by
  split at h
  · cases h
  · rename_i hc
    exact ⟨hc, h⟩

theorem branch {β : Type} {c : Prop} [Decidable c] {a b r : β} (h : (if c then a else b) = r) :
    (c ∧ a = r) ∨ (¬ c ∧ b = r) := by
  split at h
  · rename_i hc; exact .inl ⟨hc, h⟩
  · rename_i hc; exact .inr ⟨hc, h⟩

/-- What the constants of a built cone satisfy: `Built`, the origin at `(0, 0)`, and at the two standard parallels a
radius `ρ = c tsfn^n` with `n ρ = msfn`, so a scale of exactly `k0` there. -/
theorem Lcc.from_radians_spec (ell : Gen.ellipsoid.Ellipsoid ℝ) (h0 : 0 ≤ ell.e) (hes : ell.es = ell.e ^ 2)
    (lam0 phi0 phi1 phi2 k0 : ℝ) (hk : 0 < k0) (L : Lcc ℝ)
    (ok : Lcc.from_radians ell lam0 phi0 phi1 phi2 k0 = .ok L) :
    L.Built ∧ L.k0 = k0 ∧ L.e = ell.e ∧
      L.n * (L.c * projmath.tsfn phi1 (sin phi1) ell.e ^ L.n) = projmath.msfn (sin phi1) (cos phi1) ell.es ∧
      (EPS10 ≤ |phi1 - phi2| →
        L.n * (L.c * projmath.tsfn phi2 (sin phi2) ell.e ^ L.n) = projmath.msfn (sin phi2) (cos phi2) ell.es) ∧
      (¬ |(|phi0| - π / 2)| < EPS10 → L.rho0 = L.c * projmath.tsfn phi0 (sin phi0) ell.e ^ L.n) := by
  unfold Lcc.from_radians at ok
  obtain ⟨-, ok⟩ := guard ok
  obtain ⟨hesl, ok⟩ := guard ok
  obtain ⟨-, ok⟩ := guard ok
  obtain ⟨hp1, ok⟩ := guard ok
  obtain ⟨hp2, ok⟩ := guard ok
  simp only [Gen.ellipsoid.Ellipsoid.es'] at hesl
  num_at hesl
  num_at hp1
  num_at hp2
  rw [not_or, not_le] at hp1 hp2
  have he1 : ell.e < 1 := by
    rw [hes, not_lt] at hesl
    norm_num at hesl
    nlinarith
  have ht1 := tsfn_pos (e := ell.e) hp1.2
  have ht2 := tsfn_pos (e := ell.e) hp2.2
  have hm1 := (msfn_mem h0 he1 hp1.2).1
  have hm2 := (msfn_mem h0 he1 hp2.2).1
  rw [← hes] at hm1 hm2
  -- the end of the function, for the exponent `n`
  have tail : ∀ n : ℝ, (let rho0 := msfn (sin phi1) (cos phi1) ell.es * tsfn phi1 (sin phi1) ell.e ^ (-n) / n
      ∃ rho, (¬ |(|phi0| - π / 2)| < EPS10 → rho = rho0 * tsfn phi0 (sin phi0) ell.e ^ n) ∧ n ≠ 0 ∧
        L = { a := ell.a, ra := ell.ra, e := ell.e, lam0 := lam0, k0 := k0, x0 := 0, y0 := 0, n := n, rho0 := rho,
              c := rho0 }) → L.Built ∧ L.k0 = k0 ∧ L.e = ell.e ∧
      L.n * (L.c * projmath.tsfn phi1 (sin phi1) ell.e ^ L.n) = projmath.msfn (sin phi1) (cos phi1) ell.es ∧
      L.n = n ∧ L.c = msfn (sin phi1) (cos phi1) ell.es * tsfn phi1 (sin phi1) ell.e ^ (-n) / n ∧
      (¬ |(|phi0| - π / 2)| < EPS10 → L.rho0 = L.c * projmath.tsfn phi0 (sin phi0) ell.e ^ L.n) := by
    rintro n ⟨rho, hr, hn, rfl⟩
    simp only [lcc_tsfn, lcc_msfn] at hr ⊢
    have a : projmath.tsfn phi1 (sin phi1) ell.e ^ (-n) * projmath.tsfn phi1 (sin phi1) ell.e ^ n = 1 := by
      rw [← rpow_add ht1]; simp
    refine ⟨⟨hk, hn, ?_⟩, trivial, trivial, ?_, trivial, trivial, hr⟩
    · simp only [div_mul_cancel₀ _ hn]
      positivity
    · field_simp
      exact a
  rcases branch ok with ⟨hsec, ok⟩ | ⟨hsec, ok⟩
  · obtain ⟨hnz, ok⟩ := guard ok
    obtain ⟨hdz, ok⟩ := guard ok
    set n := Num.ln (msfn (Num.sin phi1) (Num.cos phi1) ell.es' /
      msfn (Num.sin phi2) (Num.cos phi2) ell.es') /
      Num.ln (tsfn phi1 (Num.sin phi1) ell.e' / tsfn phi2 (Num.sin phi2) ell.e') with hn
    have : ∃ rho, (¬ |(|phi0| - π / 2)| < EPS10 → rho = msfn (sin phi1) (cos phi1) ell.es *
        tsfn phi1 (sin phi1) ell.e ^ (-n) / n * tsfn phi0 (sin phi0) ell.e ^ n) ∧ n ≠ 0 ∧
        L = { a := ell.a, ra := ell.ra, e := ell.e, lam0 := lam0, k0 := k0, x0 := 0, y0 := 0, n := n, rho0 := rho,
              c := msfn (sin phi1) (cos phi1) ell.es * tsfn phi1 (sin phi1) ell.e ^ (-n) / n } := by
      rcases branch ok with ⟨hz, ok⟩ | ⟨hz, ok⟩
      · obtain ⟨hf, ok⟩ := guard ok
        num_at hf
        num_at ok
        num_at hz
        simp only [Except.ok.injEq] at ok
        exact ⟨0, fun h => absurd hz h, hf, ok.symm⟩
      · obtain ⟨hf, ok⟩ := guard ok
        num_at hf
        num_at ok
        num_at hz
        simp only [Except.ok.injEq] at ok
        exact ⟨_, fun _ => rfl, hf, ok.symm⟩
    obtain ⟨a, b, c, d, g1, g2, f⟩ := tail _ this
    refine ⟨a, b, c, d, fun _ => ?_, f⟩
    have hn0 : n ≠ 0 := g1 ▸ a.n
    have hn' : n = log (projmath.msfn (sin phi1) (cos phi1) ell.es / projmath.msfn (sin phi2) (cos phi2) ell.es) /
      log (projmath.tsfn phi1 (sin phi1) ell.e / projmath.tsfn phi2 (sin phi2) ell.e) := hn
    have hdz' : log (projmath.tsfn phi1 (sin phi1) ell.e / projmath.tsfn phi2 (sin phi2) ell.e) ≠ 0 := by
      have h := hdz
      num_at h
      exact h
    rw [g1, g2, lcc_tsfn, lcc_msfn]
    generalize projmath.tsfn phi1 (sin phi1) ell.e = t1 at *
    generalize projmath.tsfn phi2 (sin phi2) ell.e = t2 at *
    generalize projmath.msfn (sin phi1) (cos phi1) ell.es = m1 at *
    generalize projmath.msfn (sin phi2) (cos phi2) ell.es = m2 at *
    have key : t1 ^ (-n) * t2 ^ n = m2 / m1 := by
      rw [rpow_def_of_pos ht1, rpow_def_of_pos ht2, ← exp_add]
      rw [show log t1 * -n + log t2 * n = -(n * log (t1 / t2)) by rw [log_div ht1.ne' ht2.ne']; ring]
      rw [hn', div_mul_cancel₀ _ hdz', exp_neg, exp_log (by positivity), inv_div]
    rw [show n * (m1 * t1 ^ (-n) / n * t2 ^ n) = m1 * (t1 ^ (-n) * t2 ^ n) by field_simp, key]
    field_simp
  · have : ∃ rho, (¬ |(|phi0| - π / 2)| < EPS10 → rho = msfn (sin phi1) (cos phi1) ell.es *
        tsfn phi1 (sin phi1) ell.e ^ (-sin phi1) / sin phi1 * tsfn phi0 (sin phi0) ell.e ^ sin phi1) ∧ sin phi1 ≠ 0 ∧
        L = { a := ell.a, ra := ell.ra, e := ell.e, lam0 := lam0, k0 := k0, x0 := 0, y0 := 0, n := sin phi1, rho0 := rho,
              c := msfn (sin phi1) (cos phi1) ell.es * tsfn phi1 (sin phi1) ell.e ^ (-sin phi1) / sin phi1 } := by
      rcases branch ok with ⟨hz, ok⟩ | ⟨hz, ok⟩
      · obtain ⟨hf, ok⟩ := guard ok
        num_at hf
        num_at ok
        num_at hz
        simp only [Except.ok.injEq] at ok
        exact ⟨0, fun h => absurd hz h, hf, ok.symm⟩
      · obtain ⟨hf, ok⟩ := guard ok
        num_at hf
        num_at ok
        num_at hz
        simp only [Except.ok.injEq] at ok
        exact ⟨_, fun _ => rfl, hf, ok.symm⟩
    obtain ⟨a, b, c, d, -, -, f⟩ := tail _ this
    refine ⟨a, b, c, d, fun h => absurd ?_ hsec, f⟩
    exact decide_eq_true h

end ProjModel.Gen.lcc

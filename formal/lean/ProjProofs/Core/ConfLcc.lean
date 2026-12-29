import ProjProofs.LemmasA
import ProjProofs.LemmasB
import ProjModel.Gen.lcc.s00

/-! # `lcc`: the false origin, and exactly what the forward refuses -/

namespace ProjModel.Gen.lcc

open Real LemmasB

set_option linter.all false

theorem conf_branch {β : Type} {c : Prop} [Decidable c] {a b r : β} (h : (if c then a else b) = r) :
    (c ∧ a = r) ∨ (¬ c ∧ b = r) := by
  split at h
  · rename_i hc; exact .inl ⟨hc, h⟩
  · rename_i hc; exact .inr ⟨hc, h⟩

theorem conf_guard {ε β : Type} {c : Prop} [Decidable c] {e : ε} {k : PUnit → Except ε β} {r : β}
    (h : (if c then (throw e >>= k) else k ⟨⟩) = .ok r) : ¬ c ∧ k ⟨⟩ = .ok r := by
  split at h
  · cases h
  · rename_i hc
    exact ⟨hc, h⟩

/-- `from_radians` keeps the central meridian and the eccentricity it was given, and off the poles precomputes `rho0`
as the radius of the parallel `phi0`. -/
theorem Lcc.from_radians_fields (ell : Gen.ellipsoid.Ellipsoid ℝ) (lam0 phi0 phi1 phi2 k0 : ℝ) (L : Lcc ℝ)
    (ok : Lcc.from_radians ell lam0 phi0 phi1 phi2 k0 = .ok L) :
    L.lam0 = lam0 ∧ (¬ |(|phi0| - π / 2)| < EPS10 → L.rho0 = L.c * tsfn phi0 (sin phi0) L.e ^ L.n) := by
  unfold Lcc.from_radians at ok
  obtain ⟨-, ok⟩ := conf_guard ok
  obtain ⟨-, ok⟩ := conf_guard ok
  obtain ⟨-, ok⟩ := conf_guard ok
  obtain ⟨-, ok⟩ := conf_guard ok
  obtain ⟨-, ok⟩ := conf_guard ok
  have pole : Num.abs (Num.abs phi0 - (Rs.fracPi2 : ℝ)) < EPS10 → |(|phi0| - π / 2)| < EPS10 := by
    intro h; simpa only [num_abs, fracPi2_real] using h
  rcases conf_branch ok with ⟨-, ok⟩ | ⟨-, ok⟩
  · obtain ⟨-, ok⟩ := conf_guard ok
    obtain ⟨-, ok⟩ := conf_guard ok
    rcases conf_branch ok with ⟨hz, ok⟩ | ⟨-, ok⟩
    · obtain ⟨-, ok⟩ := conf_guard ok
      cases ok; exact ⟨rfl, fun off => absurd (pole hz) off⟩
    · obtain ⟨-, ok⟩ := conf_guard ok
      cases ok; exact ⟨rfl, fun _ => rfl⟩
  · rcases conf_branch ok with ⟨hz, ok⟩ | ⟨-, ok⟩
    · obtain ⟨-, ok⟩ := conf_guard ok
      cases ok; exact ⟨rfl, fun off => absurd (pole hz) off⟩
    · obtain ⟨-, ok⟩ := conf_guard ok
      cases ok; exact ⟨rfl, fun _ => rfl⟩

/-- The origin of the cone, `(lon0, lat0)`, goes to the false origin `(x0, y0)`. -/
theorem Lcc.origin (ell : Gen.ellipsoid.Ellipsoid ℝ) (cone : Cone ℝ)
    (hlon : |Rs.toRadians cone.lon0_deg| ≤ π) (hlat : |Rs.toRadians cone.lat0_deg| < π / 2)
    (off : ¬ |(|Rs.toRadians cone.lat0_deg| - π / 2)| < EPS10) (L : Lcc ℝ) (ok : Lcc.try_new ell cone = .ok L) :
    Lcc.forward L cone.lon0_deg cone.lat0_deg = .ok ⟨cone.x0, cone.y0⟩ := by
  obtain ⟨lon0, lat0, lat1, lat2, x0, y0, k0⟩ := cone
  unfold Lcc.try_new at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i l hl
  cases ok
  obtain ⟨hlam, hr⟩ := Lcc.from_radians_fields ell _ _ _ _ _ l hl
  have hr' := hr off
  simp only at hlon hlat off ⊢
  unfold Lcc.forward Lcc.forward_rad
  num_goal
  have big : ¬ (π / 2 + 1.0e-12 < |Rs.toRadians lat0|) := by
    have : (0 : ℝ) < 1.0e-12 := by norm_num
    exact not_lt.2 (by linarith)
  have z : angle.adjlon (angle.adjlon (Rs.toRadians lon0) - l.lam0) = 0 := by
    rw [hlam, adjlon_id hlon, sub_self, adjlon_id (by rw [abs_zero]; exact pi_pos.le)]
  simp only [if_neg big, not_true_eq_false, false_or, LotA.clampF_eq hlat.le, z]
  unfold Lcc.fwd_unit
  num_goal
  rw [if_neg off, ← hr']
  simp only [zero_mul, sin_zero, cos_zero, mul_zero, mul_one, sub_self, zero_add]

/-- Lambert-93: on any ellipsoid that builds it, 3 degrees east and 46.5 degrees north is the point
(700000, 6600000). -/
theorem Lcc.lambert93_origin (ell : Gen.ellipsoid.Ellipsoid ℝ) (L : Lcc ℝ)
    (ok : Lcc.try_new ell Cone.lambert93 = .ok L) :
    Lcc.forward L 3 46.5 = .ok ⟨700000, 6600000⟩ := by
  have c : (Cone.lambert93 : Cone ℝ) = ⟨3, 46.5, 49, 44, 700000, 6600000, 1⟩ := by
    unfold Cone.lambert93
    congr 1 <;> norm_num
  have rad : ∀ d : ℝ, Rs.toRadians d = d * (π / 180) := by
    intro d
    unfold Rs.toRadians
    num_goal
    norm_num
  have p := pi_pos
  have h1 : |Rs.toRadians (3 : ℝ)| ≤ π := by
    rw [rad, abs_of_nonneg (by positivity)]; linarith
  have e2 : |Rs.toRadians (46.5 : ℝ)| = 46.5 * (π / 180) := by
    rw [rad, abs_of_nonneg (by positivity)]
  have h2 : |Rs.toRadians (46.5 : ℝ)| < π / 2 := by
    rw [e2]; norm_num; linarith
  have off : ¬ |(|Rs.toRadians (46.5 : ℝ)| - π / 2)| < EPS10 := by
    have e : (EPS10 : ℝ) ≤ 1 / 10 := by
      unfold EPS10
      norm_num
    have far : (1 : ℝ) / 10 ≤ |(|Rs.toRadians (46.5 : ℝ)| - π / 2)| := by
      rw [e2, abs_of_nonpos (by norm_num; linarith)]
      have := pi_gt_three
      norm_num
      linarith
    exact not_lt.2 (e.trans far)
  have key := Lcc.origin ell Cone.lambert93
  rw [c] at key ok
  exact key h1 h2 off L ok

/-- The forward refuses a latitude as invalid exactly beyond 90 degrees plus `1e-12` rad. -/
theorem Lcc.latitude_refusal (self : Lcc ℝ) (lon lat : ℝ) :
    Lcc.forward_rad self lon lat = .error error.ProjectionError.InvalidLatitude ↔ π / 2 + 1.0e-12 < |lat| := by
  unfold Lcc.forward_rad
  num_goal
  by_cases h : π / 2 + 1.0e-12 < |lat|
  · simp only [if_pos h, not_true_eq_false, false_or, iff_true_intro h, iff_true]
    rfl
  · simp only [if_neg h, not_true_eq_false, false_or, iff_false_intro h, iff_false]
    have only : ∀ a b e, Lcc.fwd_unit self a b = .error e → e = error.ProjectionError.OutsideDomain := by
      intro a b e k
      unfold Lcc.fwd_unit at k
      num_at k
      split_ifs at k <;> cases k
      rfl
    intro k
    generalize hf : Lcc.fwd_unit self _ _ = r at k
    cases r with
    | error e =>
      have := only _ _ _ hf
      subst this
      cases k
    | ok v => cases k

/-- The cone itself refuses exactly the pole it opens away from. -/
theorem Lcc.fwd_unit_refusal (self : Lcc ℝ) (lam phi : ℝ) :
    (∃ e, Lcc.fwd_unit self lam phi = .error e) ↔ |(|phi| - π / 2)| < EPS10 ∧ phi * self.n ≤ 0 := by
  unfold Lcc.fwd_unit
  num_goal
  by_cases h : |(|phi| - π / 2)| < EPS10
  · by_cases s : phi * self.n ≤ 0
    · simp only [if_pos h, if_pos s, h, s, and_self, iff_true]
      exact ⟨_, rfl⟩
    · simp only [if_pos h, if_neg s, s, and_false, iff_false]
      rintro ⟨e, k⟩; cases k
  · simp only [if_neg h, h, false_and, iff_false]
    rintro ⟨e, k⟩; cases k

/-- The apex of the cone comes back as its pole, with longitude 0. -/
theorem Lcc.apex (self : Lcc ℝ) (hk : self.k0 ≠ 0) :
    Lcc.inv_unit self 0 (self.k0 * self.rho0) = .ok (0, if 0 < self.n then π / 2 else -(π / 2)) := by
  have z : fmath.hypot (0 / self.k0) (self.rho0 - self.k0 * self.rho0 / self.k0) = 0 := by
    rw [mul_div_cancel_left₀ _ hk, sub_self, zero_div, fmath_hypot]
    simp
  unfold Lcc.inv_unit
  num_goal
  rw [z]
  simp only [if_true]

/-- On a sphere the factor `msfn` of a parallel is its cosine, and on an ellipsoid it is never below it. -/
theorem msfn_bounds (phi es : ℝ) (h0 : 0 ≤ es) (h1 : es < 1) (h : |phi| ≤ π / 2) :
    cos phi ≤ msfn (sin phi) (cos phi) es ∧ msfn (sin phi) (cos phi) es ≤ 1 := by
  have hc : 0 ≤ cos phi := LotA.cos_nonneg_of_abs h
  have hp := sin_sq_add_cos_sq phi
  have hsc : sin phi ^ 2 ≤ 1 := by nlinarith [sq_nonneg (cos phi)]
  have hes : es * sin phi * sin phi = es * sin phi ^ 2 := by ring
  have hpos : 0 < 1 - es * sin phi ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hsc h0]
  have hle : 1 - es * sin phi ^ 2 ≤ 1 := by nlinarith [mul_nonneg h0 (sq_nonneg (sin phi))]
  have hr : 0 < √(1 - es * sin phi ^ 2) := sqrt_pos.2 hpos
  have hr1 : √(1 - es * sin phi ^ 2) ≤ 1 := by
    rw [sqrt_le_one]; exact hle
  have hcr : cos phi ≤ √(1 - es * sin phi ^ 2) := by
    apply le_sqrt_of_sq_le
    nlinarith [mul_nonneg (sq_nonneg (sin phi)) (sub_nonneg.2 h1.le)]
  unfold msfn
  num_goal
  rw [hes]
  constructor
  · rw [le_div_iff₀ hr]; exact mul_le_of_le_one_right hc hr1
  · rw [div_le_one hr]; exact hcr

end ProjModel.Gen.lcc

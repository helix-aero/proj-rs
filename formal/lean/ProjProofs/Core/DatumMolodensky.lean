import ProjProofs.Core.DatumOps
import ProjProofs.LemmasB

/-! # `datum_ops`: Molodensky, the deltas and the two directions -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.engine.datum_ops

open LotC

variable (self : Molodensky ℝ)

/-- Semi-major axis, squared eccentricity, and the two radii of curvature, as `deltas` reads them. -/
noncomputable def Molodensky.A : ℝ := Gen.ellipsoid.Ellipsoid.a' self.frame.earth
noncomputable def Molodensky.E : ℝ := Gen.ellipsoid.Ellipsoid.es' self.frame.earth
noncomputable def Molodensky.rho (phi : ℝ) : ℝ := meridian self.A self.E phi
noncomputable def Molodensky.nu (phi : ℝ) : ℝ := prime_vertical self.A self.E phi

/-- The length of the horizontal translation `(dx, dy)`. -/
noncomputable def Molodensky.reach : ℝ := √(self.dx ^ 2 + self.dy ^ 2)

/-- The shift of the longitude is refused where the axis of the Earth is nearer than the translation is long: the formula,
which divides by that distance, has no meaning there. PROJ 9.9.1 refuses only the axis itself. -/
theorem Molodensky.longitude_shift_refused (s c d : ℝ) :
    (∃ e, self.longitude_shift s c d = .error e) ↔ self.reach ≠ 0 ∧ |d| ≤ self.reach := by
  unfold Molodensky.longitude_shift Molodensky.reach
  num_goal
  by_cases h1 : √(self.dx ^ 2 + self.dy ^ 2) = 0
  · simp only [h1, if_true, ne_eq, not_true_eq_false, false_and, iff_false]
    rintro ⟨e, he⟩; cases he
  by_cases h2 : |d| ≤ √(self.dx ^ 2 + self.dy ^ 2)
  · simp only [h1, h2, if_true, if_false, ne_eq, not_false_eq_true, and_self, iff_true]; exact ⟨_, rfl⟩
  · simp only [h1, h2, if_false, ne_eq, and_false, iff_false]
    rintro ⟨e, he⟩; cases he

/-- An answer, times the distance to the axis, is the translation read towards the east. -/
theorem Molodensky.longitude_shift_ok {s c d l : ℝ} (ok : self.longitude_shift s c d = .ok l) :
    d * l = -self.dx * s + self.dy * c := by
  unfold Molodensky.longitude_shift at ok
  num_at ok
  split at ok
  · next h =>
    cases ok
    have h0 := (Real.sqrt_eq_zero (by positivity)).mp h
    have hx : self.dx = 0 := by nlinarith [sq_nonneg self.dx, sq_nonneg self.dy]
    have hy : self.dy = 0 := by nlinarith [sq_nonneg self.dx, sq_nonneg self.dy]
    rw [hx, hy]; ring
  · split at ok
    · cases ok
    · next h1 h2 =>
      cases ok
      have : d ≠ 0 := fun h => h2 (by rw [h, abs_zero]; exact Real.sqrt_nonneg _)
      field_simp

/-- The standard form refuses exactly a vanishing `ρ + h`, and a point nearer to the axis than the translation is long. -/
theorem Molodensky.deltas_standard_refused (lam phi h : ℝ) (hf : self.form = .Standard) :
    (∃ e, self.deltas lam phi h = .error e) ↔
      self.rho phi + h = 0 ∨ (self.reach ≠ 0 ∧ |(self.nu phi + h) * Real.cos phi| ≤ self.reach) := by
  rw [← self.longitude_shift_refused (Real.sin lam) (Real.cos lam)]
  unfold Molodensky.deltas
  simp only [hf, rho, nu, A, E, num_eq, num_add, num_mul, num_sin, num_cos, zero_lit]
  by_cases h1 : meridian (Gen.ellipsoid.Ellipsoid.a' self.frame.earth) (Gen.ellipsoid.Ellipsoid.es' self.frame.earth) phi + h = 0
  · simp only [h1, if_true, true_or, iff_true]; exact ⟨_, rfl⟩
  simp only [h1, if_false, false_or]
  cases self.longitude_shift (Real.sin lam) (Real.cos lam)
    ((prime_vertical (Gen.ellipsoid.Ellipsoid.a' self.frame.earth) (Gen.ellipsoid.Ellipsoid.es' self.frame.earth) phi + h) * Real.cos phi) with
  | error e => exact iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩
  | ok l => exact iff_of_false (by rintro ⟨e, he⟩; cases he) (by rintro ⟨e, he⟩; cases he)

/-- The abridged form ignores the height in its denominators: it only refuses near the axis. -/
theorem Molodensky.deltas_abridged_refused (lam phi h : ℝ) (hf : self.form = .Abridged) :
    (∃ e, self.deltas lam phi h = .error e) ↔ self.reach ≠ 0 ∧ |self.nu phi * Real.cos phi| ≤ self.reach := by
  rw [← self.longitude_shift_refused (Real.sin lam) (Real.cos lam)]
  unfold Molodensky.deltas
  simp only [hf, nu, A, E, num_mul, num_sin, num_cos]
  cases self.longitude_shift (Real.sin lam) (Real.cos lam)
    (prime_vertical (Gen.ellipsoid.Ellipsoid.a' self.frame.earth) (Gen.ellipsoid.Ellipsoid.es' self.frame.earth) phi * Real.cos phi) with
  | error e => exact iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩
  | ok l => exact iff_of_false (by rintro ⟨e, he⟩; cases he) (by rintro ⟨e, he⟩; cases he)

/-- With no change of ellipsoid, the standard form is the translation `(dx, dy, dz)` read in the local
east, north, up frame: the three displacements in metres keep its length. -/
theorem Molodensky.deltas_standard_length (lam phi h dlam dphi dh : ℝ) (hf : self.form = .Standard)
    (ha : self.da = 0) (hd : self.df = 0) (ok : self.deltas lam phi h = .ok (dlam, dphi, dh)) :
    ((self.nu phi + h) * Real.cos phi * dlam) ^ 2 + ((self.rho phi + h) * dphi) ^ 2 + dh ^ 2 =
      self.dx ^ 2 + self.dy ^ 2 + self.dz ^ 2 := by
  have hr : ¬ (self.rho phi + h = 0 ∨ (self.reach ≠ 0 ∧ |(self.nu phi + h) * Real.cos phi| ≤ self.reach)) := by
    rw [← self.deltas_standard_refused lam phi h hf]; rintro ⟨e, he⟩; rw [ok] at he; cases he
  obtain ⟨h1, -⟩ := not_or.mp hr
  unfold Molodensky.deltas at ok
  simp only [rho, nu, A, E] at h1 ⊢
  simp only [hf, num_eq, num_add, num_sub, num_mul, num_div, num_neg, num_sin, num_cos, zero_lit, one_lit, h1,
    if_false, ha, hd, mul_zero, zero_div, add_zero, sub_zero] at ok
  obtain ⟨l, hl, ok⟩ := bind_eq_ok ok
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨rfl, rfl, rfl⟩ := ok
  rw [self.longitude_shift_ok hl, mul_div_cancel₀ _ h1]
  have s := Real.sin_sq_add_cos_sq phi
  have l := Real.sin_sq_add_cos_sq lam
  linear_combination ((self.dx * Real.cos lam + self.dy * Real.sin lam) ^ 2 + self.dz ^ 2) * s +
    (self.dx ^ 2 + self.dy ^ 2) * l

/-- The same for the abridged form, whose radii do not include the height. -/
theorem Molodensky.deltas_abridged_length (lam phi h dlam dphi dh : ℝ) (hf : self.form = .Abridged)
    (ha : self.da = 0) (hd : self.df = 0) (hr : self.rho phi ≠ 0) (ok : self.deltas lam phi h = .ok (dlam, dphi, dh)) :
    (self.nu phi * Real.cos phi * dlam) ^ 2 + (self.rho phi * dphi) ^ 2 + dh ^ 2 =
      self.dx ^ 2 + self.dy ^ 2 + self.dz ^ 2 := by
  unfold Molodensky.deltas at ok
  simp only [rho, nu, A, E] at hr ⊢
  simp only [hf, num_eq, num_add, num_sub, num_mul, num_div, num_neg, num_sin, num_cos, zero_lit, one_lit,
    if_false, ha, hd, mul_zero, zero_mul, add_zero, sub_zero] at ok
  obtain ⟨l, hl, ok⟩ := bind_eq_ok ok
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨rfl, rfl, rfl⟩ := ok
  rw [self.longitude_shift_ok hl, mul_div_cancel₀ _ hr]
  have s := Real.sin_sq_add_cos_sq phi
  have l := Real.sin_sq_add_cos_sq lam
  linear_combination ((self.dx * Real.cos lam + self.dy * Real.sin lam) ^ 2 + self.dz ^ 2) * s +
    (self.dx ^ 2 + self.dy ^ 2) * l

/-- A null transformation has null deltas wherever it answers. -/
theorem Molodensky.deltas_null (lam phi h dlam dphi dh : ℝ) (hx : self.dx = 0) (hy : self.dy = 0) (hz : self.dz = 0)
    (ha : self.da = 0) (hd : self.df = 0) (ok : self.deltas lam phi h = .ok (dlam, dphi, dh)) :
    dlam = 0 ∧ dphi = 0 ∧ dh = 0 := by
  unfold Molodensky.deltas at ok
  cases hf : self.form <;>
  · simp only [hf, hx, hy, hz, ha, hd, num_eq, num_add, num_sub, num_mul, num_div, num_neg, zero_lit, neg_zero,
      mul_zero, zero_mul, add_zero, sub_zero, zero_div] at ok
    try split_ifs at ok
    all_goals first
      | (cases ok; done)
      | (obtain ⟨l, hl, ok⟩ := bind_eq_ok ok
         have h0 : l = 0 := by
           unfold Molodensky.longitude_shift at hl
           num_at hl
           simp only [hx, hy, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero, if_true] at hl
           cases hl; rfl
         simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
         obtain ⟨a, b, c⟩ := ok; exact ⟨a.symm.trans h0, b.symm, c.symm⟩)

/-- The inverse is one step: the deltas are read at the point to undo, at its ellipsoidal height, and subtracted. -/
theorem Molodensky.inverse_subtracts (c d : Gen.engine.Coord ℝ) (ok : self.inverse c = .ok d) :
    ∃ dlam dphi dh, self.deltas c.x c.y (self.frame.vto_meter * c.z - self.frame.z0) = .ok (dlam, dphi, dh) ∧
      (d.x, d.y) = Gen.engine.finish_angular self.frame (c.x - dlam) (c.y - dphi) ∧
      d.z = self.frame.vto_meter * c.z - self.frame.z0 - dh ∧ d.t = c.t := by
  unfold Molodensky.inverse at ok
  simp only [num_isNan, num_mul, num_sub, Bool.false_eq_true, or_self, if_false] at ok
  cases hd : self.deltas c.x c.y (self.frame.vto_meter * c.z - self.frame.z0) with
  | error e => rw [hd] at ok; cases ok
  | ok r =>
    obtain ⟨dlam, dphi, dh⟩ := r
    rw [hd] at ok
    cases ok
    exact ⟨dlam, dphi, dh, rfl, rfl, rfl, rfl⟩

/-- The forward adds the deltas to the prepared point, and shifts the height by the frame's origin and unit. -/
theorem Molodensky.forward_adds (c d : Gen.engine.Coord ℝ) (ok : self.forward c = .ok d) :
    ∃ lam phi dlam dphi dh, Gen.engine.prepare_forward self.frame c.x c.y = .ok (lam, phi) ∧
      self.deltas lam phi c.z = .ok (dlam, dphi, dh) ∧
      d.x = Gen.engine.wrap_longitude self.frame.lon_wrap (lam + dlam) ∧ d.y = phi + dphi ∧
      d.z = self.frame.vfr_meter * (c.z + dh + self.frame.z0) ∧ d.t = c.t := by
  unfold Molodensky.forward at ok
  simp only [num_isNan, num_mul, num_add, Bool.false_eq_true, or_self, if_false] at ok
  cases hp : Gen.engine.prepare_forward self.frame c.x c.y with
  | error e => rw [hp] at ok; cases ok
  | ok q =>
    obtain ⟨lam, phi⟩ := q
    rw [hp] at ok
    cases hd : self.deltas lam phi c.z with
    | error e => simp only [bind, Except.bind, hd] at ok; cases ok
    | ok r =>
      obtain ⟨dlam, dphi, dh⟩ := r
      simp only [bind, Except.bind, hd] at ok
      cases ok
      exact ⟨lam, phi, dlam, dphi, dh, rfl, hd, rfl, rfl, rfl, rfl⟩

end ProjModel.Gen.engine.datum_ops

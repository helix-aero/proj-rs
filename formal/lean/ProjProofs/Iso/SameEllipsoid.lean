import ProjProofs.Iso.ModelAxisEquiv

/-! # What "equivalent" ellipsoids, datums and geographic CRS guarantee about positions -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.equiv.Same

open LotC Gen.iso19111.model Gen.iso19111.equiv

theorem close_si_bound (l r e : ℝ) (h : close_si l r e = true) : |l - r| ≤ e * max |l| |r| := by
  rw [close_si_eq, decide_eq_true_eq] at h; exact h

theorem measure_loose_bound (a b : Measure ℝ) (c : Equivalence) (hc : c ≠ .Strict) (h : measure_equivalent a b c = true) :
    |a.si_value - b.si_value| ≤ 1e-10 * max |a.si_value| |b.si_value| := by
  unfold measure_equivalent at h
  rw [if_neg hc] at h
  exact (close_si_bound _ _ _ h).trans (le_of_eq (by norm_num))

/-- Outside `Strict` and away from the name "Clarke 1880 mod.", equivalent ellipsoids have both axes within `1e-10`
of the larger. -/
theorem ellipsoid_loose_axes (l r : Ellipsoid ℝ) (c : Equivalence) (hc : c ≠ .Strict)
    (hl : l.name ≠ "Clarke 1880 mod.") (hr : r.name ≠ "Clarke 1880 mod.")
    (h : ellipsoid_equivalent_criterion l r c = true) :
    |l.semi_major_axis.si_value - r.semi_major_axis.si_value| ≤ 1e-10 * max |l.semi_major_axis.si_value| |r.semi_major_axis.si_value| ∧
      |l.computed_semi_minor_axis.si_value - r.computed_semi_minor_axis.si_value| ≤
        1e-10 * max |l.computed_semi_minor_axis.si_value| |r.computed_semi_minor_axis.si_value| := by
  unfold ellipsoid_equivalent_criterion at h
  simp only [id_run, id_pure, CLARKE_1880_MOD, id_bind, hc, decide_false, Bool.false_eq_true, not_false_eq_true, true_and,
    false_and, if_false, hl, hr, or_self] at h
  by_cases m : measure_equivalent l.semi_major_axis r.semi_major_axis c = true
  swap
  · simp [m] at h
  refine ⟨measure_loose_bound _ _ c hc m, measure_loose_bound _ _ c hc ?_⟩
  simp only [m, not_true, if_false] at h
  revert h
  cases l.semi_minor_axis <;> cases r.semi_minor_axis <;> cases l.declared_inverse_flattening <;>
    cases r.declared_inverse_flattening <;> simp only <;> intro h <;> repeat' split_ifs at h
  all_goals first | exact h | (cases h)

/-- Points of equal parametric latitude `β` and longitude `ψ` on two ellipsoids whose axes differ by at most `d` are at most
`d` apart. -/
theorem surface_distance (a b a' b' d β ψ : ℝ) (ha : |a - a'| ≤ d) (hb : |b - b'| ≤ d) :
    Real.sqrt ((a * Real.cos β * Real.cos ψ - a' * Real.cos β * Real.cos ψ) ^ 2 +
      (a * Real.cos β * Real.sin ψ - a' * Real.cos β * Real.sin ψ) ^ 2 + (b * Real.sin β - b' * Real.sin β) ^ 2) ≤ d := by
  have d0 : 0 ≤ d := (abs_nonneg _).trans ha
  rw [Real.sqrt_le_left d0]
  have x : (a - a') ^ 2 ≤ d ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have y : (b - b') ^ 2 ≤ d ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have e : (a * Real.cos β * Real.cos ψ - a' * Real.cos β * Real.cos ψ) ^ 2 +
      (a * Real.cos β * Real.sin ψ - a' * Real.cos β * Real.sin ψ) ^ 2 + (b * Real.sin β - b' * Real.sin β) ^ 2 =
      (a - a') ^ 2 * Real.cos β ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) + (b - b') ^ 2 * Real.sin β ^ 2 := by ring
  rw [e, Real.sin_sq_add_cos_sq, mul_one]
  have s := Real.sin_sq_add_cos_sq β
  have p := mul_le_mul_of_nonneg_right x (sq_nonneg (Real.cos β))
  have q := mul_le_mul_of_nonneg_right y (sq_nonneg (Real.sin β))
  have : d ^ 2 * Real.cos β ^ 2 + d ^ 2 * Real.sin β ^ 2 = d ^ 2 := by
    rw [← mul_add, add_comm, s, mul_one]
  linarith

/-- The surfaces of two equivalent ellipsoids are within `1e-10` of the largest axis (0.64 mm on the Earth),
point by point. -/
theorem ellipsoid_loose_surfaces (l r : Ellipsoid ℝ) (c : Equivalence) (hc : c ≠ .Strict)
    (hl : l.name ≠ "Clarke 1880 mod.") (hr : r.name ≠ "Clarke 1880 mod.")
    (h : ellipsoid_equivalent_criterion l r c = true) (β ψ : ℝ) :
    let a := l.semi_major_axis.si_value
    let b := l.computed_semi_minor_axis.si_value
    let a' := r.semi_major_axis.si_value
    let b' := r.computed_semi_minor_axis.si_value
    Real.sqrt ((a * Real.cos β * Real.cos ψ - a' * Real.cos β * Real.cos ψ) ^ 2 +
      (a * Real.cos β * Real.sin ψ - a' * Real.cos β * Real.sin ψ) ^ 2 + (b * Real.sin β - b' * Real.sin β) ^ 2)
      ≤ 1e-10 * max (max |a| |a'|) (max |b| |b'|) := by
  obtain ⟨x, y⟩ := ellipsoid_loose_axes l r c hc hl hr h
  exact surface_distance _ _ _ _ _ _ _ (x.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
    (y.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))

/-- With the name "Clarke 1880 mod." on either side, exactly two inequalities are read: the semi-major axes to
`1e-8` and the inverse flattenings to `1e-5`, both relative to the larger one. -/
theorem ellipsoid_clarke_iff (l r : Ellipsoid ℝ) (c : Equivalence) (hc : c ≠ .Strict)
    (hn : l.name = "Clarke 1880 mod." ∨ r.name = "Clarke 1880 mod.") :
    ellipsoid_equivalent_criterion l r c = true ↔
      |l.semi_major_axis.si_value - r.semi_major_axis.si_value| ≤ 1e-8 * max |l.semi_major_axis.si_value| |r.semi_major_axis.si_value| ∧
        |l.inverse_flattening' - r.inverse_flattening'| ≤ 1e-5 * max |l.inverse_flattening'| |r.inverse_flattening'| := by
  have p : (1.0e-8 : ℝ) = 1e-8 := by norm_num
  have q : (1.0e-5 : ℝ) = 1e-5 := by norm_num
  unfold ellipsoid_equivalent_criterion
  simp [id_run, id_pure, CLARKE_1880_MOD, hc, hn, p, q, close_si_eq, num_abs, num_sub, num_mul, num_lt, num_ofScientific]

/-- That lax test accepts two ellipsoids whose semi-minor axes, `a (1 - 1/rf)`, differ by more than 18 cm. -/
theorem ellipsoid_clarke_lax (l r : Ellipsoid ℝ) (hn : l.name = "Clarke 1880 mod.")
    (a : l.semi_major_axis.si_value = 6378249) (a' : r.semi_major_axis.si_value = 6378249)
    (f : l.inverse_flattening' = 293.466) (f' : r.inverse_flattening' = 293.4685) :
    ellipsoid_equivalent_criterion l r .Equivalent = true ∧
      0.18 < (6378249 : ℝ) * (1 - 1 / r.inverse_flattening') - 6378249 * (1 - 1 / l.inverse_flattening') := by
  refine ⟨?_, ?_⟩
  · rw [ellipsoid_clarke_iff l r _ (by decide) (Or.inl hn), a, a', f, f']
    constructor <;> norm_num [abs_of_nonneg, abs_of_nonpos]
  · rw [f, f']; norm_num

theorem frame_loose_parts (f g : GeodeticReferenceFrame ℝ) (c : Equivalence) (hc : c ≠ .Strict)
    (h : frame_equivalent_by f g c = true) :
    ellipsoid_equivalent_criterion f.ellipsoid' g.ellipsoid' c = true ∧
      meridian_equivalent_criterion f.prime_meridian' g.prime_meridian' c = true := by
  unfold frame_equivalent_by at h
  rw [if_neg hc] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

/-- Outside `Strict`, equivalent prime meridians differ by at most `1e-8` of the larger longitude. -/
theorem meridian_loose_bound (a b : PrimeMeridian ℝ) (c : Equivalence) (hc : c ≠ .Strict)
    (h : meridian_equivalent_criterion a b c = true) :
    |a.longitude'.si_value - b.longitude'.si_value| ≤ 1e-8 * max |a.longitude'.si_value| |b.longitude'.si_value| := by
  unfold meridian_equivalent_criterion at h
  rw [if_neg hc, Bool.and_eq_true] at h
  exact (close_si_bound _ _ _ h.2).trans (le_of_eq (by norm_num))

/-- Under `Strict` the longitudes differ by at most `1e-12` radian (7 µm on the equator). -/
theorem meridian_strict_bound (a b : PrimeMeridian ℝ) (h : meridian_equivalent_criterion a b .Strict = true) :
    |a.longitude'.si_value - b.longitude'.si_value| ≤ 1e-12 := by
  unfold meridian_equivalent_criterion at h
  rw [if_pos rfl, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.trans (le_of_eq (by show (1.0e-12 : ℝ) = 1e-12; norm_num))

/-- Two points of a parallel of radius `ρ` whose longitudes differ by `δ` are at most `ρ |δ|` apart. -/
theorem parallel_chord (ρ ψ δ : ℝ) (hρ : 0 ≤ ρ) :
    Real.sqrt ((ρ * Real.cos (ψ + δ) - ρ * Real.cos ψ) ^ 2 + (ρ * Real.sin (ψ + δ) - ρ * Real.sin ψ) ^ 2) ≤ ρ * |δ| := by
  rw [Real.sqrt_le_left (mul_nonneg hρ (abs_nonneg _)), mul_pow, sq_abs]
  have e : (ρ * Real.cos (ψ + δ) - ρ * Real.cos ψ) ^ 2 + (ρ * Real.sin (ψ + δ) - ρ * Real.sin ψ) ^ 2 =
      ρ ^ 2 * (2 - 2 * Real.cos δ) := by
    have s1 := Real.sin_sq_add_cos_sq (ψ + δ)
    have s2 := Real.sin_sq_add_cos_sq ψ
    have d := Real.cos_sub (ψ + δ) ψ
    rw [show ψ + δ - ψ = δ by ring] at d
    linear_combination ρ ^ 2 * s1 + ρ ^ 2 * s2 + 2 * ρ ^ 2 * d
  rw [e]
  have := Real.one_sub_sq_div_two_le_cos (x := δ)
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ρ)

/-- The same longitude counted from two equivalent prime meridians gives points at most `ρ · 1e-8 · |pm|` apart on a
parallel of radius `ρ` (under 4 mm for Paris on the Earth, 20 cm at the antimeridian). -/
theorem meridian_loose_distance (a b : PrimeMeridian ℝ) (c : Equivalence) (hc : c ≠ .Strict)
    (h : meridian_equivalent_criterion a b c = true) (ρ lam : ℝ) (hρ : 0 ≤ ρ) :
    let p := a.longitude'.si_value
    let q := b.longitude'.si_value
    Real.sqrt ((ρ * Real.cos (lam + p) - ρ * Real.cos (lam + q)) ^ 2 +
      (ρ * Real.sin (lam + p) - ρ * Real.sin (lam + q)) ^ 2) ≤ ρ * (1e-8 * max |p| |q|) := by
  intro p q
  have k := parallel_chord ρ (lam + q) (p - q) hρ
  rw [show lam + q + (p - q) = lam + p by ring] at k
  exact k.trans (mul_le_mul_of_nonneg_left (meridian_loose_bound a b c hc h) hρ)

/-- Two geographic CRS said equivalent outside `Strict` have datums (or ensembles) with the same ellipsoid to `1e-10`
(names aside, "Clarke 1880 mod." apart) and the same prime meridian to `1e-8`. -/
theorem geographic_loose_datum (l r : GeographicCRS ℝ) (c : Equivalence) (hc : c ≠ .Strict)
    (h : geographic_equivalent l r c = true) :
    ∃ f g, datum_frame l = some f ∧ datum_frame r = some g ∧
      |f.prime_meridian'.longitude'.si_value - g.prime_meridian'.longitude'.si_value| ≤
        1e-8 * max |f.prime_meridian'.longitude'.si_value| |g.prime_meridian'.longitude'.si_value| ∧
      (f.ellipsoid'.name ≠ "Clarke 1880 mod." → g.ellipsoid'.name ≠ "Clarke 1880 mod." →
        |f.ellipsoid'.semi_major_axis.si_value - g.ellipsoid'.semi_major_axis.si_value| ≤
            1e-10 * max |f.ellipsoid'.semi_major_axis.si_value| |g.ellipsoid'.semi_major_axis.si_value| ∧
          |f.ellipsoid'.computed_semi_minor_axis.si_value - g.ellipsoid'.computed_semi_minor_axis.si_value| ≤
            1e-10 * max |f.ellipsoid'.computed_semi_minor_axis.si_value| |g.ellipsoid'.computed_semi_minor_axis.si_value|) := by
  have anchor : geographic_anchor l r c = true := by
    unfold geographic_equivalent at h
    simp only [id_run, id_pure, id_bind, hc, false_and, if_false] at h
    by_contra n
    simp only [n, Bool.false_eq_true, and_false, false_and, if_false, Bool.false_and] at h
    repeat' split_ifs at h
    all_goals simp [n] at h
  unfold geographic_anchor at anchor
  simp only [id_run, id_pure, id_bind, ne_eq, hc, not_false_eq_true, if_true] at anchor
  cases u : datum_frame l with
  | none => simp [u] at anchor
  | some f =>
    cases v : datum_frame r with
    | none => simp [u, v] at anchor
    | some g =>
      simp only [u, v] at anchor
      obtain ⟨e, m⟩ := frame_loose_parts f g .Equivalent (by decide) anchor
      exact ⟨f, g, rfl, rfl, meridian_loose_bound _ _ _ (by decide) m,
        fun x y => ellipsoid_loose_axes _ _ _ (by decide) x y e⟩

end ProjModel.Gen.iso19111.equiv.Same

import ProjProofs.Iso.ModelAxisEquiv

/-! # Axes and units called equivalent: what coordinates can differ by -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.equiv.Same

open LotC Gen.iso19111.model Gen.iso19111.equiv

private theorem all_zip_pairs (p : Axis ℝ × Axis ℝ → Bool) (l r : Array (Axis ℝ)) (h : (l.zip r).all p = true) (i : ℕ)
    (hl : i < l.size) (hr : i < r.size) : p (l[i], r[i]) = true := by
  rw [Array.all_eq_true] at h
  have := h i (by simp; omega)
  simpa using this

/-- Outside `Strict`, equivalent axis lists have the same length, the same directions in order, and unit factors within
`1e-10` of the larger ones. -/
theorem cs_axes_loose_parts (l r : Array (Axis ℝ)) (c : Equivalence) (hc : c ≠ .Strict) (h : cs_axes_match_for l r c = true) :
    l.size = r.size ∧ ∀ i (hl : i < l.size) (hr : i < r.size), l[i].direction' = r[i].direction' ∧
      |l[i].unit'.conversion_to_si - r[i].unit'.conversion_to_si| ≤ 1e-10 * max |l[i].unit'.conversion_to_si| |r[i].unit'.conversion_to_si| := by
  have t : (1.0e-10 : ℝ) = 1e-10 := by norm_num
  unfold cs_axes_match_for at h
  simp only [id_run, id_pure, id_bind, hc, if_false, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨Int.ofNat.inj h.1, fun i hl hr => ?_⟩
  have := all_zip_pairs _ l r h.2 i hl hr
  simp only [close_si_eq, Bool.and_eq_true, decide_eq_true_eq, t] at this
  exact this

/-- So one number read on either of two equivalent axes is the same SI quantity to `1e-10`. -/
theorem cs_axes_loose_value (l r : Array (Axis ℝ)) (c : Equivalence) (hc : c ≠ .Strict) (h : cs_axes_match_for l r c = true)
    (i : ℕ) (hl : i < l.size) (hr : i < r.size) (v : ℝ) :
    |v * l[i].unit'.conversion_to_si - v * r[i].unit'.conversion_to_si| ≤
      1e-10 * max |v * l[i].unit'.conversion_to_si| |v * r[i].unit'.conversion_to_si| := by
  have := ((cs_axes_loose_parts l r c hc h).2 i hl hr).2
  rw [← mul_sub, abs_mul, abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg v), mul_left_comm]
  exact mul_le_mul_of_nonneg_left this (abs_nonneg v)

/-- The international foot and the US survey foot (2 ppm apart, 60 cm at 300 km) are never equivalent axes. -/
theorem us_foot_is_not_foot (a b : Axis ℝ) (c : Equivalence) (hc : c ≠ .Strict) (ha : a.unit'.conversion_to_si = 0.3048)
    (hb : b.unit'.conversion_to_si = 1200 / 3937) : cs_axes_match_for #[a] #[b] c = false := by
  rw [Bool.eq_false_iff, Ne, cs_axes_match_loose_one a b c hc, ha, hb]
  rintro ⟨-, h⟩
  norm_num [abs_of_nonneg, abs_of_nonpos] at h

/-- The tolerance is relative to the larger unit, so two lists of axes compare the same way in either order. In PROJ 9.9.1 it is
relative to the left one, and a pair at the boundary is equivalent one way only. -/
theorem cs_axes_loose_comm (l r : Array (Axis ℝ)) (c : Equivalence) (hc : c ≠ .Strict) : cs_axes_match_for l r c = cs_axes_match_for r l c := by
  unfold cs_axes_match_for
  simp only [id_run, id_pure, id_bind, hc, if_false]
  have := zip_all_comm (fun a b : Axis ℝ => decide (a.direction' = b.direction') &&
      close_si a.unit'.conversion_to_si b.unit'.conversion_to_si 1.0e-10)
    (fun a b => by rw [close_si_comm]; simp only [eq_comm]) l.toList r.toList
  rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip]
  simp only [eq_comm (a := Int.ofNat l.size)]
  exact congrArg _ this

/-- So do two prime meridians, in every criterion. -/
theorem meridian_comm (a b : PrimeMeridian ℝ) (c : Equivalence) : meridian_equivalent_criterion a b c = meridian_equivalent_criterion b a c := by
  by_cases hc : c = .Strict
  · subst hc; exact meridian_strict_comm a b
  unfold meridian_equivalent_criterion object_name_equivalent names_equivalent_with never_alias
  simp only [hc, if_false, id_run, id_pure, Bool.or_false]
  rw [close_si_comm, equivalent_name_bigger_differences_comm]
  congr 2
  split <;> split <;> simp_all

/-- Outside `Strict`, axis names, abbreviations, unit names and polar meridians are all ignored: only the direction and
the unit factor of each axis are read. -/
theorem cs_axes_loose_ignores (a a' b : Axis ℝ) (c : Equivalence) (hc : c ≠ .Strict) (hd : a'.direction' = a.direction')
    (hu : a'.unit'.conversion_to_si = a.unit'.conversion_to_si) :
    cs_axes_match_for #[a'] #[b] c = cs_axes_match_for #[a] #[b] c := by
  rw [Bool.eq_iff_iff, cs_axes_match_loose_one _ _ c hc, cs_axes_match_loose_one _ _ c hc, hd, hu]

/-- Hence two polar axes, both "south" but along different meridians, are the same axis outside `Strict`, so swapping the
two axes of a polar system gives an "equivalent" one. -/
theorem polar_axes_swap_equivalent (a b : Axis ℝ) (c : Equivalence) (hc : c ≠ .Strict) (hd : a.direction' = b.direction')
    (hu : a.unit' = b.unit') : cs_axes_match_for #[a, b] #[b, a] c = true := by
  unfold cs_axes_match_for
  have t : (1.0e-10 : ℝ) = 1e-10 := by norm_num
  have p : ∀ x : ℝ, 0 ≤ 1e-10 * |x| := fun x => mul_nonneg (by norm_num) (abs_nonneg x)
  simp [hc, t, hd, hu, close_si_eq, p, num_ofScientific]

/-- `Strict` compares the name of the unit, not its factor: two axes in units of one name and any two sizes are strictly
equivalent. -/
theorem axis_strict_ignores_factor (a : Axis ℝ) (f : ℝ) :
    cs_axes_match_for #[a] #[{ a with unit := { a.unit with factor := f } }] .Strict = true := by
  have s : same_name (α := ℝ) a.name a.name = true := same_name_refl _
  have e : axis_equivalent a { a with unit := { a.unit with factor := f } } = axis_equivalent a a := rfl
  simp [cs_axes_match_for, cs_axes_match, e, axis_equivalent_refl]

/-- Engineering axes outside `Strict` (`axes_direction_and_unit`): same kind of coordinate system, same number of axes,
same directions and factors to `1e-10`. -/
theorem axes_direction_and_unit_parts (l r : CoordinateSystem ℝ) (h : axes_direction_and_unit l r = true) :
    l.ctorIdx = r.ctorIdx ∧ cs_axes_match_for l.axes r.axes .Equivalent = true := by
  unfold axes_direction_and_unit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨Int.ofNat.inj h.1.1, ?_⟩
  unfold cs_axes_match_for
  simp only [id_run, id_pure, id_bind, if_neg (show Equivalence.Equivalent ≠ .Strict by decide), Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨h.1.2, h.2⟩

end ProjModel.Gen.iso19111.equiv.Same

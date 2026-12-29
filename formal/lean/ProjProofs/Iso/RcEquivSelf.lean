import ProjProofs.Iso.SameOrder
import ProjModel.Gen.iso19111.model.s10

/-! # `Crs::is_equivalent_to`: a system is equivalent to itself -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.model

open LotC Gen.iso19111.equiv

/-- A datum whose deformation model is named in fewer than 400 000 characters, or an ensemble. -/
def Anchored (d : Option (GeodeticReferenceFrame ℝ)) (e : Option (DatumEnsemble ℝ)) : Prop :=
  (∃ f, d = some f ∧ (f.deformation_model'.getD "").toList.length < 400000) ∨ (d = none ∧ e.isSome)

/-- The same for the vertical systems. -/
def AnchoredV (d : Option (VerticalReferenceFrame ℝ)) (e : Option (DatumEnsemble ℝ)) : Prop :=
  (∃ f, d = some f ∧ (f.deformation_model'.getD "").toList.length < 400000) ∨ (d = none ∧ e.isSome)

private theorem axes_refl (a : Array (Axis ℝ)) : cs_axes_match a a = true := by
  unfold cs_axes_match
  rw [← Array.all_toList, Array.toList_zip, zip_all_refl _ axis_equivalent_refl]
  simp

private theorem conversion_refl (l : Conversion ℝ) : conversion_equivalent l l = true ∧ conversion_equivalent_for l l .Strict = true ∧ l.is_equivalent_to l = true := by
  have a (m : Unit → conversion_equivalent.Cycle ℝ) : conversion_equivalent_for.once m l l .Strict = true := by
    unfold conversion_equivalent_for.once
    simp only [ne_eq, not_true, false_and, if_false, id_run, id_pure]
    rw [← Array.all_toList, Array.toList_zip, zip_all_refl _ parameter_equivalent_refl, same_name_refl]
    simp
  exact ⟨a (conversion_equivalent.deep 999999), a (conversion_equivalent.deep Rs.loopFuel), a (conversion_equivalent.deep 999998)⟩

theorem geographic_strict_refl (g : GeographicCRS ℝ) (h : Anchored g.datum' g.datum_ensemble) : g.is_equivalent_to g = true := by
  have a : geographic_anchor g g .Strict = true := by
    unfold geographic_anchor
    rcases h with ⟨f, e, k⟩ | ⟨e, k⟩
    · simp only [e, id_run, id_pure, ne_eq, not_true, if_false]
      exact Same.frame_strict_refl f k
    · obtain ⟨x, k⟩ := Option.isSome_iff_exists.mp k
      simp only [e, k, id_run, id_pure, ne_eq, not_true, if_false]
      exact same_name_refl _
  show geographic_equivalent g g .Strict = true
  unfold geographic_equivalent extensions_compatible cs_axes_match_for
  simp only [a, axes_refl, same_name_refl, id_run, id_pure, not_true, and_false, if_false, if_true, decide_true, and_self]

theorem geodetic_strict_refl (g : GeodeticCRS ℝ) (h : Anchored g.datum g.datum_ensemble) : geodetic_equivalent g g .Strict = true := by
  have a (d e) (h : Anchored d e) : geodetic_anchor_equivalent (d, e) (d, e) .Strict = true := by
    unfold geodetic_anchor_equivalent
    rcases h with ⟨f, rfl, k⟩ | ⟨rfl, k⟩
    · simp only [id_run, id_pure, ne_eq, not_true, if_false]
      exact Same.frame_strict_refl f k
    · obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.mp k
      simp only [id_run, id_pure, ne_eq, not_true, if_false]
      exact same_name_refl _
  cases g with
  | Geographic g => exact geographic_strict_refl g h
  | Geocentric g =>
    unfold geodetic_equivalent extensions_compatible cs_axes_match_for
    simp only [same_name_refl, axes_refl, id_run, id_pure, if_true, decide_true, Bool.or_true, Bool.true_and, Bool.and_true]
    exact a _ _ h
  | Spherical g =>
    unfold geodetic_equivalent extensions_compatible cs_axes_match_for
    simp only [same_name_refl, axes_refl, id_run, id_pure, if_true, decide_true, Bool.or_true, Bool.true_and, Bool.and_true]
    exact a _ _ h

theorem projected_strict_refl (p : ProjectedCRS ℝ) (h : Anchored p.base_crs.datum p.base_crs.datum_ensemble) : p.is_equivalent_to p = true := by
  unfold ProjectedCRS.is_equivalent_to ProjectedCRS.is_equivalent_to_with projected_conversion_equivalent cs_axes_match_for
  simp only [id_run, id_pure, id_bind, ne_eq, not_true, if_false, if_true, reduceCtorEq, false_and, decide_false, Bool.false_or]
  rw [same_name_refl, geodetic_strict_refl _ h, (conversion_refl _).2.1, axes_refl]
  rfl

theorem vertical_strict_refl (v : VerticalCRS ℝ) (h : AnchoredV v.datum' v.datum_ensemble) : v.is_equivalent_to v = true := by
  have a : vertical_anchor v v = true := by
    unfold vertical_anchor
    rcases h with ⟨f, e, k⟩ | ⟨e, k⟩
    · simp only [e, same_name_refl, Bool.true_and]
      have d : models_equivalent (α := ℝ) (vertical_motion f) (vertical_motion f) = true := by
        unfold models_equivalent vertical_motion
        cases f.frame_reference_epoch
        · rfl
        · exact equivalent_name_with_refl _ _ k
      rw [d]
      unfold same_epoch
      cases f.frame_reference_epoch <;> simp [Num.eq]
    · obtain ⟨x, k⟩ := Option.isSome_iff_exists.mp k
      simp only [e, k]
      exact same_name_refl _
  unfold VerticalCRS.is_equivalent_to
  rw [same_name_refl, a, axes_refl]; rfl

theorem engineering_strict_refl (e : EngineeringCRS ℝ) : e.is_equivalent_to e = true := by
  unfold EngineeringCRS.is_equivalent_to EngineeringCRS.is_equivalent_to_with EngineeringDatum.is_equivalent_to
  simp only [if_true, id_run, id_pure]
  simp [same_name_refl, coordinate_system_equivalent_refl]

/-- Systems at most `n` deep, each of whose parts has a datum or an ensemble. For a bound system, its transformation must be equivalent to itself, which
holds for every operation less than a million deep. -/
inductive Rooted : ℕ → Crs ℝ → Prop
  | geographic (n g) : Anchored g.datum' g.datum_ensemble → Rooted n (.Geographic g)
  | geodetic (n g) : Anchored g.datum g.datum_ensemble → Rooted n (.Geodetic g)
  | projected (n) (p : ProjectedCRS ℝ) : Anchored p.base_crs.datum p.base_crs.datum_ensemble → Rooted n (.Projected p)
  | vertical (n v) : AnchoredV v.datum' v.datum_ensemble → Rooted n (.Vertical v)
  | engineering (n e) : Rooted n (.Engineering e)
  | derivedProjected (n) (p : DerivedProjectedCRS ℝ) : Anchored p.base_crs.base_crs.datum p.base_crs.base_crs.datum_ensemble → Rooted n (.DerivedProjected p)
  | temporal (n t) : Rooted n (.Temporal t)
  | parametric (n p) : Rooted n (.Parametric p)
  | derived (n) (d : niche.DerivedCRS ℝ) : Rooted n d.base → Rooted (n + 1) (.Derived d)
  | compound (n) (c : CompoundCRS ℝ) : (∀ x ∈ c.components.toList, Rooted n x) → Rooted (n + 1) (.Compound c)
  | bound (n) (b : BoundCRS ℝ) : Rooted n b.source_crs → Rooted n b.target_crs → operations_equivalent b.transformation' b.transformation' = true → Rooted (n + 1) (.Bound b)

theorem crs_flat_refl (r : Unit → CompoundCRS.is_equivalent_to.Cycle ℝ) (c : Crs ℝ) (h : Rooted 0 c) : Crs.is_equivalent_to.once r c c = true := by
  unfold Crs.is_equivalent_to.once
  cases h with
  | geographic _ g h => exact geographic_strict_refl g h
  | geodetic _ g h => exact geodetic_strict_refl g h
  | projected _ p h => exact projected_strict_refl p h
  | vertical _ v h => exact vertical_strict_refl v h
  | engineering _ e => exact engineering_strict_refl e
  | derivedProjected _ p h =>
    simp only [same_name_refl, projected_strict_refl _ h, (conversion_refl _).1, coordinate_system_equivalent_refl, Bool.and_self]
  | temporal _ t =>
    simp only
    unfold niche.TemporalCRS.is_equivalent_to niche.TemporalDatum.is_equivalent_to CoordinateSystem.is_equivalent_to
    simp [coordinate_system_equivalent_refl]
  | parametric _ t =>
    simp only
    unfold niche.ParametricCRS.is_equivalent_to CoordinateSystem.is_equivalent_to
    simp [coordinate_system_equivalent_refl]

theorem crs_deep_refl (n : ℕ) : ∀ (c : Crs ℝ) (m : ℕ), Rooted n c → 2 * n + 1 ≤ m →
    (CompoundCRS.is_equivalent_to.deep m ()).iso19111_model_Crs_is_equivalent_to c c = true := by
  induction n with
  | zero =>
    intro c m h hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact crs_flat_refl _ c h
  | succ n ih =>
    intro c m h hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    show Crs.is_equivalent_to.once _ c c = true
    cases h with
    | geographic _ g h => exact crs_flat_refl _ _ (.geographic 0 g h)
    | geodetic _ g h => exact crs_flat_refl _ _ (.geodetic 0 g h)
    | projected _ g h => exact crs_flat_refl _ _ (.projected 0 g h)
    | vertical _ g h => exact crs_flat_refl _ _ (.vertical 0 g h)
    | engineering _ g => exact crs_flat_refl _ _ (.engineering 0 g)
    | derivedProjected _ g h => exact crs_flat_refl _ _ (.derivedProjected 0 g h)
    | temporal _ g => exact crs_flat_refl _ _ (.temporal 0 g)
    | parametric _ g => exact crs_flat_refl _ _ (.parametric 0 g)
    | derived _ d h =>
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      show niche.DerivedCRS.is_equivalent_to.once _ d d = true
      unfold niche.DerivedCRS.is_equivalent_to.once CoordinateSystem.is_equivalent_to
      rw [ih _ m h (by omega), (conversion_refl _).2.2, coordinate_system_equivalent_refl]
      simp
    | compound _ d h =>
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      show CompoundCRS.is_equivalent_to.once _ d d = true
      unfold CompoundCRS.is_equivalent_to.once
      simp only [same_name_refl, decide_true, Bool.true_and]
      rw [← Array.all_toList, Array.toList_zip, List.all_eq_true]
      rintro ⟨a, b⟩ hx
      have e : a = b := by
        obtain ⟨i, h1, h2⟩ := List.mem_iff_getElem.mp hx
        rw [List.getElem_zip] at h2
        exact (Prod.ext_iff.mp h2).1.symm.trans (Prod.ext_iff.mp h2).2
      subst e
      exact ih a m (h a (List.of_mem_zip hx).1) (by omega)
    | bound _ b h1 h2 h3 =>
      unfold Crs.is_equivalent_to.once
      simp only [same_name_refl, ih _ m h1 (by omega), ih _ m h2 (by omega), h3, Bool.and_self]

/-- `Crs::is_equivalent_to`: a system is equivalent to itself, as soon as each of its parts has a datum or an ensemble (nested less than 500 000 deep). -/
theorem crs_is_equivalent_to_refl (c : Crs ℝ) (h : Rooted 499999 c) : c.is_equivalent_to c = true :=
  crs_deep_refl 499999 c (Rs.loopFuel + 1) h (by unfold Rs.loopFuel; omega)

/-- A geographic system with neither datum nor ensemble is not even equivalent to itself. -/
theorem geographic_without_datum (g : GeographicCRS ℝ) (h1 : g.datum' = none) (h2 : g.datum_ensemble = none) (o : GeographicCRS ℝ) : g.is_equivalent_to o = false := by
  have a : geographic_anchor g o .Strict = false := by
    unfold geographic_anchor
    simp only [h1, h2, id_run, id_pure, ne_eq, not_true, if_false]
    cases o.datum' <;> rfl
  show geographic_equivalent g o .Strict = false
  unfold geographic_equivalent
  simp only [a, id_run, id_pure, ne_eq, reduceCtorEq, not_false_eq_true, true_or, if_true, Bool.false_eq_true, and_false, false_and, if_false, ite_self]

end ProjModel.Gen.iso19111.model

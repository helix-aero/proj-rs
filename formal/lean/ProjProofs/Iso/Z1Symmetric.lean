import ProjProofs.Iso.SameUnits
import ProjProofs.Iso.SameOrder
import ProjModel.Gen.iso19111.equiv.s02

/-! # Equality of two objects does not depend on which one comes first, in the three criteria

PROJ 9.9.1 answers yes one way and no the other for some names, for some values at the edge of the tolerance, and under `ExceptAxisOrder`
for two geographic CRS with swapped axes of which one has a PROJ.4 extension. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.equiv

open LotC Gen.iso19111.model

/-- Two names of a geodetic datum, with the rules of the Esri prefix `D_` and of `unknown`. -/
theorem z1_datum_alias_comm (a b : String) : datum_alias_equivalent (α := ℝ) a b = datum_alias_equivalent (α := ℝ) b a := by
  unfold datum_alias_equivalent
  dsimp only
  cases has_prefix_ci (α := ℝ) a "D_" <;> cases has_prefix_ci (α := ℝ) b "D_" <;> dsimp only <;>
    first
      | (rw [equivalent_name_bigger_differences_comm]; simp only [eq_comm, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm])
      | (simp only [eq_comm, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm])

theorem z1_names_comm (a b : String) (c : Equivalence) (f : String → String → Bool) (hf : ∀ a b, f a b = f b a) :
    names_equivalent_with (α := ℝ) a b c f = names_equivalent_with (α := ℝ) b a c f := by
  unfold names_equivalent_with
  simp only [id_run, id_pure]
  rw [same_name_comm, equivalent_name_bigger_differences_comm, hf]
  congr 2
  split <;> split <;> simp_all

theorem z1_datum_name_comm (a b : String) (c : Equivalence) : datum_name_equivalent (α := ℝ) a b c = datum_name_equivalent (α := ℝ) b a c :=
  z1_names_comm a b c _ z1_datum_alias_comm

theorem z1_object_name_comm (a b : String) (c : Equivalence) : object_name_equivalent (α := ℝ) a b c = object_name_equivalent (α := ℝ) b a c :=
  z1_names_comm a b c _ fun _ _ => rfl

theorem z1_epoch_comm (a b : Option ℝ) (c : Equivalence) : epoch_equivalent a b c = epoch_equivalent b a c := by
  cases a <;> cases b <;> simp only [epoch_equivalent]
  rw [close_si_comm]
  simp only [num_eq, eq_comm]

theorem z1_measure_comm (a b : Measure ℝ) (c : Equivalence) : measure_equivalent a b c = measure_equivalent b a c := by
  by_cases hc : c = .Strict
  · subst hc; exact measure_strict_comm a b
  · unfold measure_equivalent
    rw [if_neg hc, if_neg hc, close_si_comm]

/-- Two ellipsoids, "Clarke 1880 mod." included. -/
theorem z1_ellipsoid_comm (a b : Ellipsoid ℝ) (c : Equivalence) : ellipsoid_equivalent_criterion a b c = ellipsoid_equivalent_criterion b a c := by
  unfold ellipsoid_equivalent_criterion
  rw [same_name_comm a.name, z1_measure_comm a.semi_major_axis, z1_measure_comm a.computed_semi_minor_axis]
  dsimp only
  rw [close_si_comm (Measure.si_value (Ellipsoid.semi_major_axis a)), close_si_comm (Ellipsoid.inverse_flattening' a)]
  simp only [or_comm (a := Ellipsoid.name a = _)]
  cases a.semi_minor_axis <;> cases b.semi_minor_axis <;> cases a.declared_inverse_flattening <;> cases b.declared_inverse_flattening <;>
    dsimp only <;> simp only [z1_measure_comm, eq_comm]

/-- Two geodetic datums, static or dynamic. -/
theorem z1_frame_comm (a b : GeodeticReferenceFrame ℝ) (c : Equivalence) : frame_equivalent_by a b c = frame_equivalent_by b a c := by
  unfold frame_equivalent_by
  rw [z1_datum_name_comm, shares_epsg_code_comm, z1_epoch_comm, models_equivalent_comm, Same.meridian_comm,
    ellipsoid_equivalent_by_comm (same_name (α := ℝ)) same_name_comm, z1_ellipsoid_comm]

/-- Two vertical datums. -/
theorem z1_vertical_comm (a b : VerticalReferenceFrame ℝ) (c : Equivalence) : vertical_equivalent a b c = vertical_equivalent b a c := by
  unfold vertical_equivalent
  rw [z1_object_name_comm, z1_epoch_comm, models_equivalent_comm]
  simp only [eq_comm]

private theorem ensembles_comm (a b : DatumEnsemble ℝ) : ensemble_equivalent a b = ensemble_equivalent b a := same_name_comm _ _

private theorem extension_comm (a b : Identified ℝ) : extensions_compatible a b = extensions_compatible b a :=
  decide_eq_decide.mpr eq_comm

theorem z1_axes_comm (l r : Array (Axis ℝ)) (c : Equivalence) : cs_axes_match_for l r c = cs_axes_match_for r l c := by
  by_cases hc : c = .Strict
  · subst hc
    have := zip_all_comm (axis_equivalent (α := ℝ)) axis_equivalent_comm l.toList r.toList
    unfold cs_axes_match_for cs_axes_match
    simp only [if_true, id_run, id_pure]
    rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip]
    simp only [eq_comm (a := Int.ofNat l.size)]
    exact congrArg _ this
  · exact Same.cs_axes_loose_comm l r c hc

private theorem anchor_comm (l r : GeographicCRS ℝ) (c : Equivalence) : geographic_anchor l r c = geographic_anchor r l c := by
  unfold geographic_anchor frame_equivalent
  by_cases hc : c = .Strict
  · simp only [hc, ne_eq, not_true, if_false, id_run, id_pure, id_bind]
    cases l.datum' <;> cases r.datum' <;> cases l.datum_ensemble <;> cases r.datum_ensemble <;>
      simp only [ensembles_comm, z1_frame_comm]
  · simp only [ne_eq, hc, not_false_eq_true, if_true, id_run, id_pure, id_bind]
    cases datum_frame l <;> cases datum_frame r <;> simp only [z1_frame_comm]

/-- Two systems with another kind of anchor (geocentric, spherical). -/
theorem z1_geodetic_anchor_comm (a b : Option (GeodeticReferenceFrame ℝ) × Option (DatumEnsemble ℝ)) (c : Equivalence) :
    geodetic_anchor_equivalent a b c = geodetic_anchor_equivalent b a c := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  unfold geodetic_anchor_equivalent
  by_cases hc : c = .Strict
  · simp only [hc, ne_eq, not_true, if_false, id_run, id_pure, id_bind]
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> simp only [ensembles_comm, z1_frame_comm]
  · simp only [ne_eq, hc, not_false_eq_true, if_true, id_run, id_pure, id_bind]
    cases frame_of a1 a2 <;> cases frame_of b1 b2 <;> simp only [z1_frame_comm]

private noncomputable def near (a b : Axis ℝ) : Bool :=
  decide (a.direction' = b.direction') && close_si a.unit'.conversion_to_si b.unit'.conversion_to_si 1.0e-10

private theorem loose_axes (l r : Array (Axis ℝ)) (c : Equivalence) (hc : c ≠ .Strict) :
    cs_axes_match_for l r c = (decide (Int.ofNat l.size = Int.ofNat r.size) && (l.toList.zip r.toList).all fun x => near x.1 x.2) := by
  unfold cs_axes_match_for near
  simp only [id_run, id_pure, id_bind, hc, if_false]
  rw [← Array.all_toList, Array.toList_zip]

private theorem other_size (l r : Array (Axis ℝ)) (c : Equivalence) (hc : c ≠ .Strict) (h : l.size ≠ r.size) : cs_axes_match_for l r c = false := by
  rw [loose_axes _ _ _ hc]
  have : ¬ Int.ofNat l.size = Int.ofNat r.size := fun k => h (Int.ofNat.inj k)
  simp only [this, decide_false, Bool.false_and]

/-- Exchanging the two axes of one list or of the other is the same. -/
theorem z1_reverse_other_side (l r : Array (Axis ℝ)) (c : Equivalence) (hc : c ≠ .Strict) (hr : r.size = 2) :
    cs_axes_match_for l r.reverse c = cs_axes_match_for r l.reverse c := by
  by_cases hl : l.size = 2
  swap
  · rw [other_size l _ c hc (by simpa [hr] using hl), other_size r _ c hc (by simpa [hr] using fun h => hl h.symm)]
  rw [loose_axes _ _ _ hc, loose_axes _ _ _ hc]
  obtain ⟨r⟩ := r
  obtain ⟨l⟩ := l
  match r, hr, l, hl with
  | [r1, r2], _, [a, b], _ =>
    have k : ∀ a b, near a b = near b a := fun a b => by unfold near; rw [close_si_comm]; simp only [eq_comm]
    simp [k r1, k r2, Bool.and_comm]

/-- The same for the two first axes of three. -/
theorem z1_swap_other_side (l r : Array (Axis ℝ)) (c : Equivalence) (hc : c ≠ .Strict) (hr : r.size = 3) (hl : l.size = 3) :
    cs_axes_match_for l (Rs.setIdx (Rs.setIdx r 0 (Rs.idx r 1)) 1 (Rs.idx r 0)) c =
      cs_axes_match_for r (Rs.setIdx (Rs.setIdx l 0 (Rs.idx l 1)) 1 (Rs.idx l 0)) c := by
  rw [loose_axes _ _ _ hc, loose_axes _ _ _ hc]
  obtain ⟨r⟩ := r
  obtain ⟨l⟩ := l
  match r, hr, l, hl with
  | [r1, r2, r3], _, [a, b, d], _ =>
    have k : ∀ a b, near a b = near b a := fun a b => by unfold near; rw [close_si_comm]; simp only [eq_comm]
    simp [Rs.setIdx, Rs.idx, k r1, k r2, k r3, Bool.and_comm, Bool.and_left_comm]

private theorem swapped_size (r : Array (Axis ℝ)) (a b : Axis ℝ) : (Rs.setIdx (Rs.setIdx r 0 a) 1 b).size = r.size := by
  simp [Rs.setIdx]

/-- Two geographic CRS, with or without a PROJ.4 extension. -/
theorem z1_geographic_comm (l r : GeographicCRS ℝ) (c : Equivalence) :
    geographic_equivalent l r c = geographic_equivalent r l c := by
  unfold geographic_equivalent
  simp only [id_run, id_pure, id_bind]
  rw [same_name_comm l.name, extension_comm l.identified, anchor_comm l r, z1_axes_comm l.coordinate_system'.axes']
  by_cases hs : c = .Strict
  · simp only [hs]; rfl
  by_cases he : c = .ExceptAxisOrder
  swap
  · simp only [ne_eq, he, not_false_eq_true, true_or, if_true]
  simp only [show ((c ≠ .ExceptAxisOrder ∨ l.identified.extension_proj4.isSome = true) ∨ r.identified.extension_proj4.isSome = true) =
    ((c ≠ .ExceptAxisOrder ∨ r.identified.extension_proj4.isSome = true) ∨ l.identified.extension_proj4.isSome = true) from propext or_right_comm]
  generalize l.coordinate_system'.axes' = la
  generalize r.coordinate_system'.axes' = ra
  have cast2 : ∀ a : Array (Axis ℝ), (Int.ofNat a.size = 2) = (a.size = 2) := fun a => propext ⟨fun h => by have h : (a.size : ℤ) = 2 := h; omega, fun h => by show (a.size : ℤ) = 2; omega⟩
  have cast3 : ∀ a : Array (Axis ℝ), (Int.ofNat a.size = 3) = (a.size = 3) := fun a => propext ⟨fun h => by have h : (a.size : ℤ) = 3 := h; omega, fun h => by show (a.size : ℤ) = 3; omega⟩
  simp only [cast2, cast3]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  by_cases r2 : ra.size = 2
  · by_cases l2 : la.size = 2
    · simp only [r2, l2, if_true, z1_reverse_other_side la ra c hs r2]
    · rw [if_pos r2, if_neg l2, other_size la ra.reverse c hs (by simpa [r2] using l2), Bool.and_false]
      split
      · rename_i l3
        rw [other_size ra _ c hs (by rw [swapped_size, r2, l3]; decide), Bool.and_false]
      · rfl
  rw [if_neg r2]
  by_cases r3 : ra.size = 3
  · rw [if_pos r3]
    by_cases l3 : la.size = 3
    · rw [if_neg (by omega), if_pos l3, z1_swap_other_side la ra c hs r3 l3]
    · rw [other_size la _ c hs (by rw [swapped_size, r3]; exact l3), Bool.and_false]
      split
      · rename_i l2
        rw [other_size ra la.reverse c hs (by simp [r3, l2]), Bool.and_false]
      · simp only [l3, if_false]
  · rw [if_neg r3]
    split
    · rename_i l2
      rw [other_size ra la.reverse c hs (by simpa [l2] using r2), Bool.and_false]
    · split
      · rename_i l3
        rw [other_size ra _ c hs (by rw [swapped_size, l3]; exact r3), Bool.and_false]
      · rfl

/-- Two geodetic CRS of any of the three kinds. -/
theorem z1_geodetic_comm (l r : GeodeticCRS ℝ) (c : Equivalence) : geodetic_equivalent l r c = geodetic_equivalent r l c := by
  unfold geodetic_equivalent
  cases l <;> cases r <;> dsimp only
  · exact z1_geographic_comm _ _ c
  · rw [same_name_comm, extension_comm, z1_geodetic_anchor_comm, z1_axes_comm]
  · rw [same_name_comm, extension_comm, z1_geodetic_anchor_comm, z1_axes_comm]

end ProjModel.Gen.iso19111.equiv

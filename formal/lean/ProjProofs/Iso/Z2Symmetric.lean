import ProjProofs.Iso.Z1SymmetricCrs
import ProjProofs.Iso.M1Names
import ProjModel.Gen.iso19111.model.s08
import ProjModel.Gen.iso19111.model.s10
import ProjModel.Gen.iso19111.identify.s03
import ProjModel.Gen.iso19111.transform_export.s02
import ProjModel.Gen.iso19111.factory.s01

/-! # Every comparison of two CRS or two operations gives the same answer in both orders, in the three criteria, with the database or
without it -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.equiv

open LotC Gen.iso19111.model

theorem z2_names_match_comm (a b : String) (c : Equivalence) :
    buildop.identified_names_match (α := ℝ) a b c = buildop.identified_names_match (α := ℝ) b a c := by
  unfold buildop.identified_names_match buildop.names_match
  simp only [id_run, id_pure]
  rw [show Rs.eqIgnoreCase a b = Rs.eqIgnoreCase b a from same_name_comm a b]
  split
  · rfl
  · simp only [eq_comm (a := buildop.canonical (α := ℝ) a), Bool.or_assoc]
    congr 1
    rw [Bool.or_comm]
    congr 1 <;> rw [Bool.and_comm]

/-- Two parameters, by name or by EPSG code, then by value. -/
theorem z2_parameter_comm (a b : Parameter ℝ) (c : Equivalence) :
    buildop.parameter_equivalent a b c = buildop.parameter_equivalent b a c := by
  have v : a.value.is_equivalent_to_with b.value c = b.value.is_equivalent_to_with a.value c := by
    unfold ParameterValue.is_equivalent_to_with
    cases a.value <;> cases b.value <;> simp only [eq_comm]
    exact z1_values_comm _ _ c
  unfold buildop.parameter_equivalent buildop.parameter_names_match
  rw [v, z2_names_match_comm]
  congr 1
  simp only [id_run, id_pure]
  split
  · rfl
  · split
    · rfl
    · simp only [Bool.and_eq_decide]
      refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [decide_eq_true_eq] at h ⊢ <;>
        exact ⟨h.2 ▸ h.1, h.2.symm⟩

/-- Two lists of parameters. -/
theorem z2_values_comm (l r : Array (Parameter ℝ)) (c : Equivalence) : buildop.values_equivalent l r c = buildop.values_equivalent r l c := by
  unfold buildop.values_equivalent
  simp only [id_run, id_pure]
  by_cases hc : c = .Strict
  · simp only [hc, if_true]
    have z := zip_all_comm (fun x y : Parameter ℝ => buildop.parameter_equivalent x y .Strict) (fun x y => z2_parameter_comm x y _) l.toList r.toList
    rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, z]
    simp only [eq_comm]
  · simp only [hc, if_false, Bool.and_comm]

/-- Two methods with their parameters. -/
theorem z2_method_comm (a b : OperationMethod ℝ) (c : Equivalence) : a.is_equivalent_to_with b c = b.is_equivalent_to_with a c := by
  by_cases hc : c = .Strict
  · subst hc; exact method_strict_comm a b
  · unfold OperationMethod.is_equivalent_to_with
    simp only [id_run, id_pure, hc, if_false]
    rw [z2_names_match_comm a.name, Bool.and_comm (buildop.each_parameter_is_in a.parameters b.parameters c)]
    simp only [ne_eq, eq_comm (a := Int.ofNat a.parameters.size)]

/-- The two parallels of a Lambert cone exchanged. -/
theorem z2_lcc_swapped_comm (a b : Conversion ℝ) : buildop.lcc2sp_parallels_swapped a b = buildop.lcc2sp_parallels_swapped b a := by
  unfold buildop.lcc2sp_parallels_swapped
  dsimp only
  simp only [close_si_comm (b.numeric_degrees _), close_si_comm (b.numeric_si _)]
  rw [Bool.and_comm (close_si (a.numeric_degrees 8823) _ _)]

theorem z2_conversion_deep (n : ℕ) :
    (∀ l r : Conversion ℝ, (conversion_equivalent.deep (α := ℝ) n ()).iso19111_equiv_conversion_equivalent l r =
      (conversion_equivalent.deep (α := ℝ) n ()).iso19111_equiv_conversion_equivalent r l) ∧
    (∀ (l r : Conversion ℝ) c, (conversion_equivalent.deep (α := ℝ) n ()).iso19111_equiv_conversion_equivalent_for l r c =
      (conversion_equivalent.deep (α := ℝ) n ()).iso19111_equiv_conversion_equivalent_for r l c) ∧
    (∀ l r : Conversion ℝ, (conversion_equivalent.deep (α := ℝ) n ()).iso19111_model_Conversion_is_equivalent_to l r =
      (conversion_equivalent.deep (α := ℝ) n ()).iso19111_model_Conversion_is_equivalent_to r l) ∧
    (∀ (l r : Conversion ℝ) c, (conversion_equivalent.deep (α := ℝ) n ()).iso19111_model_Conversion_is_equivalent_to_with l r c =
      (conversion_equivalent.deep (α := ℝ) n ()).iso19111_model_Conversion_is_equivalent_to_with r l c) := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    refine ⟨fun l r => i2 l r _, fun l r c => ?_, fun l r => i1 l r, fun l r c => ?_⟩
    · show conversion_equivalent_for.once _ l r c = conversion_equivalent_for.once _ r l c
      unfold conversion_equivalent_for.once
      have z := zip_all_comm (parameter_equivalent (α := ℝ)) parameter_equivalent_comm l.parameters'.toList r.parameters'.toList
      simp only [id_run, id_pure]
      rw [Same.spherical_pair_comm l r, m1_spherical_pair_comm l.method'.epsg_text, i4 l r c, same_name_comm l.name, ← Array.all_toList,
        ← Array.all_toList, Array.toList_zip, Array.toList_zip, z]
      simp only [ne_eq, eq_comm]
    · show Conversion.is_equivalent_to_with.once _ l r c = Conversion.is_equivalent_to_with.once _ r l c
      unfold Conversion.is_equivalent_to_with.once
      simp only [id_run, id_pure]
      rw [i3 l r, z2_method_comm, z2_values_comm, z2_lcc_swapped_comm,
        Bool.and_comm (decide (l.method.epsg_text = "9802")) (decide (r.method.epsg_text = "9802"))]

/-- Two conversions. -/
theorem z2_conversion_comm (a b : Conversion ℝ) (c : Equivalence) : a.is_equivalent_to_with b c = b.is_equivalent_to_with a c :=
  (z2_conversion_deep (Rs.loopFuel + 1)).2.2.2 a b c

theorem z2_conversion_for_comm (a b : Conversion ℝ) (c : Equivalence) : conversion_equivalent_for a b c = conversion_equivalent_for b a c :=
  (z2_conversion_deep (Rs.loopFuel + 1)).2.1 a b c

/-- Two conversions on one base CRS, each put in the method of the other when PROJ knows how: Mercator A and B, Lambert with one or two
parallels. -/
theorem z2_conversion_source_comm (a b : Conversion ℝ) (g : GeodeticCRS ℝ) (c : Equivalence) :
    a.is_equivalent_to_with_source b g c = b.is_equivalent_to_with_source a g c := by
  unfold Conversion.is_equivalent_to_with_source
  simp only [id_run, id_pure, id_bind]
  rw [z2_conversion_comm a b c]
  split
  · rfl
  split
  · rfl
  cases convmethod.method_code a <;> cases convmethod.method_code b <;> dsimp only
  rename_i m n
  have swap : ∀ k, (Option.map (fun u => (Option.map (fun v : Conversion ℝ => v.is_equivalent_to_with u c) (convmethod.convert_to_other_method g a k)).getD false)
      (convmethod.convert_to_other_method g b k)).getD false = (Option.map (fun u => (Option.map (fun v : Conversion ℝ => v.is_equivalent_to_with u c)
        (convmethod.convert_to_other_method g b k)).getD false) (convmethod.convert_to_other_method g a k)).getD false := by
    intro k
    cases convmethod.convert_to_other_method g a k <;> cases convmethod.convert_to_other_method g b k <;>
      simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some]
    exact z2_conversion_comm _ _ _
  simp only [convmethod.LCC_2SP, convmethod.LCC_1SP, convmethod.MERCATOR_A, convmethod.MERCATOR_B]
  by_cases m1 : m = 9802 <;> by_cases n1 : n = 9802 <;> by_cases m2 : m = 9801 <;> by_cases n2 : n = 9801 <;>
    first
      | omega
      | (simp only [m1, n1, m2, n2, and_self, and_true, true_and, and_false, false_and, if_true, if_false, swap]; done)
      | (subst_vars; simp [swap]; done)
      | skip
  all_goals
    by_cases m3 : m = 9804 <;> by_cases n3 : n = 9804 <;> by_cases m4 : m = 9805 <;> by_cases n4 : n = 9805 <;>
      first
        | omega
        | (subst_vars; simp [Bool.or_comm]; done)
        | (simp [m1, n1, m2, n2, m3, n3, m4, n4]; done)

/-- The conversions of two projected CRS, on the base of either. -/
theorem z2_projected_conversion_comm (l r : ProjectedCRS ℝ) (c : Equivalence) :
    projected_conversion_equivalent l r c = projected_conversion_equivalent r l c := by
  unfold projected_conversion_equivalent
  simp only [id_run, id_pure]
  rw [z2_conversion_for_comm l.deriving_conversion, z2_conversion_for_comm l.deriving_conversion,
    z2_conversion_source_comm l.deriving_conversion _ l.base_crs, z2_conversion_source_comm l.deriving_conversion _ r.base_crs,
    Bool.or_assoc, Bool.or_assoc, Bool.or_comm (Conversion.is_equivalent_to_with_source _ _ l.base_crs _)]

theorem z2_proj_extensions_comm (a b : String) : proj_extensions_equivalent (α := ℝ) a b = proj_extensions_equivalent (α := ℝ) b a := by
  unfold proj_extensions_equivalent
  exact decide_eq_decide.mpr eq_comm

/-- Two projected CRS. -/
theorem z2_projected_comm (l r : ProjectedCRS ℝ) (c : Equivalence) : l.is_equivalent_to_with r c = r.is_equivalent_to_with l c := by
  unfold ProjectedCRS.is_equivalent_to_with
  simp only [id_run, id_pure, id_bind]
  rw [same_name_comm l.name, z2_projected_conversion_comm l, z1_axes_comm l.coordinate_system'.axes']
  have either : ∀ (p q : Prop) [Decidable p] [Decidable q], (if c = .Equivalent ∧ (p ∨ q) then Equivalence.ExceptAxisOrder else c) =
      if c = .Equivalent ∧ (q ∨ p) then .ExceptAxisOrder else c := by
    intro p q _ _
    simp only [or_comm]
  simp only [z1_geodetic_comm l.base_crs]
  split
  · cases l.identified.extension_proj4 <;> cases r.identified.extension_proj4 <;> simp only <;>
      first
        | exact z2_proj_extensions_comm _ _
        | rw [either]
  · rw [either]

private theorem interpolation_comm (a b : Option (Crs ℝ)) : buildop.crs_option a b = buildop.crs_option b a := by
  unfold buildop.crs_option
  cases a <;> cases b <;> simp only
  exact crs_is_equivalent_to_comm _ _

/-- Two transformations. -/
theorem z2_transformation_comm (l r : Transformation ℝ) (c : Equivalence) : l.is_equivalent_to_with r c = r.is_equivalent_to_with l c := by
  by_cases hc : c = .Strict
  · subst hc; exact transformation_is_equivalent_comm l r
  unfold Transformation.is_equivalent_to_with
  simp only [id_run, id_pure, hc, false_and, if_false, ne_eq, not_false_eq_true, decide_true, Bool.true_or, Bool.and_true]
  rw [z2_method_comm l.method, z1_helmert_comm l r, interpolation_comm l.interpolation_crs, z2_values_comm l.parameters]
  simp only [eq_comm (a := l.inverted)]

theorem z2_operation_deep (n : ℕ) : ∀ (l r : CoordinateOperation ℝ) (c : Equivalence),
    CoordinateOperation.is_equivalent_to_with.deep n l r c = CoordinateOperation.is_equivalent_to_with.deep n r l c := by
  induction n with
  | zero => intro l r c; rfl
  | succ n ih =>
    intro l r c
    show CoordinateOperation.is_equivalent_to_with.once _ l r c = CoordinateOperation.is_equivalent_to_with.once _ r l c
    unfold CoordinateOperation.is_equivalent_to_with.once
    simp only [id_run, id_pure, id_bind]
    rw [operation_is_equivalent_to_comm l r]
    split
    · rfl
    cases l <;> cases r <;> simp only
    · exact z2_conversion_comm _ _ c
    · exact z2_transformation_comm _ _ c
    · rename_i l r
      have z := zip_all_comm (fun a b : ConcatenatedStep ℝ => CoordinateOperation.is_equivalent_to_with.deep (α := ℝ) n (buildop.step_operation a) (buildop.step_operation b) c)
        (fun a b => ih _ _ c) l.steps'.toList r.steps'.toList
      rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, z]
      simp only [eq_comm]

/-- Two operations of any kind, concatenations in concatenations included. -/
theorem z2_operation_comm (l r : CoordinateOperation ℝ) (c : Equivalence) : l.is_equivalent_to_with r c = r.is_equivalent_to_with l c :=
  z2_operation_deep (Rs.loopFuel + 1) l r c

theorem z2_crs_deep (n : ℕ) :
    (∀ (l r : CompoundCRS ℝ) c, (CompoundCRS.is_equivalent_to_with.deep n ()).iso19111_model_CompoundCRS_is_equivalent_to_with l r c =
      (CompoundCRS.is_equivalent_to_with.deep n ()).iso19111_model_CompoundCRS_is_equivalent_to_with r l c) ∧
    (∀ (l r : Crs ℝ) c, (CompoundCRS.is_equivalent_to_with.deep n ()).iso19111_model_Crs_is_equivalent_to_with l r c =
      (CompoundCRS.is_equivalent_to_with.deep n ()).iso19111_model_Crs_is_equivalent_to_with r l c) := by
  induction n with
  | zero => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    refine ⟨fun l r c => ?_, fun l r c => ?_⟩
    · show CompoundCRS.is_equivalent_to_with.once _ l r c = CompoundCRS.is_equivalent_to_with.once _ r l c
      unfold CompoundCRS.is_equivalent_to_with.once
      have z := zip_all_comm (fun a b : Crs ℝ => (CompoundCRS.is_equivalent_to_with.deep (α := ℝ) n ()).iso19111_model_Crs_is_equivalent_to_with a b c)
        (fun a b => i2 a b c) l.components'.toList r.components'.toList
      simp only [id_run, id_pure]
      rw [show l.is_equivalent_to r = r.is_equivalent_to l from (crs_deep_comm (Rs.loopFuel + 1)).1 l r, ← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, z]
      simp only [eq_comm]
    · show Crs.is_equivalent_to_with.once _ l r c = Crs.is_equivalent_to_with.once _ r l c
      unfold Crs.is_equivalent_to_with.once
      have s := crs_is_equivalent_to_comm l r
      by_cases hc : c = .Strict
      · subst hc
        cases l <;> cases r <;> (try rename_i a b) <;> (try cases a) <;> (try cases b) <;>
          simp only [ne_eq, not_true, if_false] <;>
          first
            | with_reducible exact s
            | with_reducible exact z1_engineering_crs_comm _ _ _
            | with_reducible exact z2_projected_comm _ _ _
      · cases l <;> cases r <;> (try rename_i a b) <;> (try cases a) <;> (try cases b) <;>
          simp only [ne_eq, hc, not_false_eq_true, if_true] <;>
          first
            | with_reducible exact s
            | with_reducible exact z1_engineering_crs_comm _ _ _
            | with_reducible exact z2_projected_comm _ _ _
            | with_reducible exact z1_vertical_crs_comm _ _ _
            | with_reducible exact z1_geographic_comm _ _ _
            | with_reducible exact z1_geodetic_comm _ _ _
            | with_reducible exact i1 _ _ _
            | exact congrArg₂ (· && ·) (congrArg₂ (· && ·) (i2 _ _ _) (i2 _ _ _)) (z2_operation_comm _ _ _)
            | exact z1_geographic_comm _ _ _

/-- Any two CRS, compound, bound and derived ones included, at any depth. -/
theorem z2_crs_comm (l r : Crs ℝ) (c : Equivalence) : l.is_equivalent_to_with r c = r.is_equivalent_to_with l c :=
  (z2_crs_deep (Rs.loopFuel + 1)).2 l r c

/-- Two compound CRS. -/
theorem z2_compound_comm (l r : CompoundCRS ℝ) (c : Equivalence) : l.is_equivalent_to_with r c = r.is_equivalent_to_with l c :=
  (z2_crs_deep (Rs.loopFuel + 1)).1 l r c

end ProjModel.Gen.iso19111.equiv

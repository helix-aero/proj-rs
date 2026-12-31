import ProjProofs.Iso.SameOrder
import ProjModel.Gen.iso19111.model.s10

/-! # `Crs::is_equivalent_to` and `CoordinateOperation::is_equivalent_to`: strict equivalence does not depend on the order -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.model

open LotC Gen.iso19111.equiv

private theorem conversion_comm (l r : Conversion ℝ) : conversion_equivalent l r = conversion_equivalent r l ∧
    conversion_equivalent_for l r .Strict = conversion_equivalent_for r l .Strict ∧ l.is_equivalent_to r = r.is_equivalent_to l := by
  have a (m : Unit → conversion_equivalent.Cycle ℝ) (l r : Conversion ℝ) : conversion_equivalent_for.once m l r .Strict = conversion_equivalent_for.once m r l .Strict := by
    unfold conversion_equivalent_for.once
    have z := zip_all_comm (parameter_equivalent (α := ℝ)) parameter_equivalent_comm l.parameters'.toList r.parameters'.toList
    simp only [ne_eq, not_true, false_and, if_false, id_run, id_pure]
    rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, same_name_comm, z]
    simp only [eq_comm]
  exact ⟨a (conversion_equivalent.deep 999999) l r, a _ l r, a (conversion_equivalent.deep 999998) l r⟩

private theorem axes_comm (l r : Array (Axis ℝ)) : cs_axes_match l r = cs_axes_match r l := by
  unfold cs_axes_match
  have := zip_all_comm (axis_equivalent (α := ℝ)) axis_equivalent_comm l.toList r.toList
  rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip]
  simp only [eq_comm (a := Int.ofNat l.size)]
  exact congrArg _ this

private theorem operations_comm (n : ℕ) : ∀ l r : CoordinateOperation ℝ, operations_equivalent.deep n l r = operations_equivalent.deep n r l := by
  induction n with
  | zero => intro l r; rfl
  | succ n ih =>
    intro l r
    show operations_equivalent.once _ l r = operations_equivalent.once _ r l
    unfold operations_equivalent.once
    cases l <;> cases r <;> simp only
    · exact (conversion_comm _ _).2.2
    · exact Same.transformation_comm _ _
    · rename_i l r
      have z := zip_all_comm (fun a b : ConcatenatedStep ℝ => decide (a.is_reverse = b.is_reverse) && operations_equivalent.deep (α := ℝ) n a.operation' b.operation')
        (fun a b => by rw [ih]; simp only [eq_comm])
        l.steps'.toList r.steps'.toList
      rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, same_name_comm, z]
      simp only [eq_comm]

private theorem operations_swap (l r : CoordinateOperation ℝ) : operations_equivalent l r = operations_equivalent r l :=
  operations_comm (Rs.loopFuel + 1) l r

/-- Two projected systems compare the same way in either order. -/
theorem projected_strict_comm (l r : ProjectedCRS ℝ) : l.is_equivalent_to r = r.is_equivalent_to l := by
  unfold ProjectedCRS.is_equivalent_to ProjectedCRS.is_equivalent_to_with projected_conversion_equivalent cs_axes_match_for
  simp only [id_run, id_pure, id_bind, ne_eq, not_true, if_false, if_true, reduceCtorEq, false_and, decide_false, Bool.false_or]
  rw [same_name_comm, Same.geodetic_strict_comm, (conversion_comm _ _).2.1, axes_comm]

private theorem vertical_frames_comm (f g : VerticalReferenceFrame ℝ) :
    (same_name (α := ℝ) f.name g.name && same_epoch f.frame_reference_epoch g.frame_reference_epoch && models_equivalent (α := ℝ) (vertical_motion f) (vertical_motion g)) =
    (same_name (α := ℝ) g.name f.name && same_epoch g.frame_reference_epoch f.frame_reference_epoch && models_equivalent (α := ℝ) (vertical_motion g) (vertical_motion f)) := by
  have e : ∀ a b : Option ℝ, same_epoch a b = same_epoch b a := by
    intro a b; cases a <;> cases b <;> simp [same_epoch, eq_comm]
  rw [same_name_comm, models_equivalent_comm, e]

/-- So do two vertical ones. -/
theorem vertical_crs_strict_comm (l r : VerticalCRS ℝ) :
    l.is_equivalent_to r = r.is_equivalent_to l := by
  have a : vertical_anchor l r = vertical_anchor r l := by
    unfold vertical_anchor
    generalize l.datum' = a, r.datum' = b, l.datum_ensemble = c, r.datum_ensemble = d
    cases a <;> cases b
    · cases c <;> cases d <;> simp only [ensemble_equivalent, same_name_comm]
    · cases c <;> cases d <;> simp only
    · cases c <;> cases d <;> simp only
    · exact vertical_frames_comm _ _
  unfold VerticalCRS.is_equivalent_to
  rw [same_name_comm, a, axes_comm]

theorem engineering_strict_comm (l r : EngineeringCRS ℝ) : l.is_equivalent_to r = r.is_equivalent_to l := by
  unfold EngineeringCRS.is_equivalent_to EngineeringCRS.is_equivalent_to_with EngineeringDatum.is_equivalent_to
  simp only [if_true, id_run, id_pure]
  rw [same_name_comm, same_name_comm l.datum'.name, coordinate_system_equivalent_comm]

theorem crs_deep_comm (n : ℕ) : (∀ l r : CompoundCRS ℝ,
      (CompoundCRS.is_equivalent_to.deep n ()).iso19111_model_CompoundCRS_is_equivalent_to l r = (CompoundCRS.is_equivalent_to.deep n ()).iso19111_model_CompoundCRS_is_equivalent_to r l) ∧
    (∀ l r : Crs ℝ,
      (CompoundCRS.is_equivalent_to.deep n ()).iso19111_model_Crs_is_equivalent_to l r = (CompoundCRS.is_equivalent_to.deep n ()).iso19111_model_Crs_is_equivalent_to r l) ∧
    (∀ l r : niche.DerivedCRS ℝ,
      (CompoundCRS.is_equivalent_to.deep n ()).iso19111_niche_DerivedCRS_is_equivalent_to l r = (CompoundCRS.is_equivalent_to.deep n ()).iso19111_niche_DerivedCRS_is_equivalent_to r l) := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨fun l r => ?_, fun l r => ?_, fun l r => ?_⟩
    · show CompoundCRS.is_equivalent_to.once _ l r = CompoundCRS.is_equivalent_to.once _ r l
      unfold CompoundCRS.is_equivalent_to.once
      have z := zip_all_comm (CompoundCRS.is_equivalent_to.deep (α := ℝ) n ()).iso19111_model_Crs_is_equivalent_to i2 l.components'.toList r.components'.toList
      rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, same_name_comm, z]
      simp only [eq_comm]
    · show Crs.is_equivalent_to.once _ l r = Crs.is_equivalent_to.once _ r l
      unfold Crs.is_equivalent_to.once
      cases l with
      | Geographic c =>
        cases r with
        | Geographic d => exact Same.geographic_strict_comm _ _
        | Geodetic d => cases d with
          | Geographic d => exact Same.geographic_strict_comm _ _
          | _ => simp only
        | _ => simp only
      | Geodetic c =>
        cases r with
        | Geodetic d => exact Same.geodetic_strict_comm _ _
        | Geographic d => cases c with
          | Geographic c => exact Same.geographic_strict_comm _ _
          | _ => simp only
        | _ => cases c <;> simp only
      | Projected c => cases r <;> simp only; exact projected_strict_comm _ _
      | Vertical c => cases r <;> simp only; exact vertical_crs_strict_comm _ _
      | Engineering c => cases r <;> simp only; exact engineering_strict_comm _ _
      | DerivedProjected c =>
        cases r <;> simp only
        rw [same_name_comm, projected_strict_comm, (conversion_comm _ _).1, coordinate_system_equivalent_comm]
      | Temporal c =>
        cases r <;> simp only
        unfold niche.TemporalCRS.is_equivalent_to niche.TemporalDatum.is_equivalent_to CoordinateSystem.is_equivalent_to
        rw [coordinate_system_equivalent_comm]
        simp only [eq_comm]
      | Parametric c =>
        cases r <;> simp only
        unfold niche.ParametricCRS.is_equivalent_to CoordinateSystem.is_equivalent_to
        rw [coordinate_system_equivalent_comm]
        simp only [eq_comm]
      | Derived c => cases r <;> simp only; exact i3 _ _
      | Compound c => cases r <;> simp only; exact i1 _ _
      | Bound c =>
        cases r <;> simp only [BoundCRS.source_crs, BoundCRS.target_crs]
        rw [same_name_comm, i2 c.source, i2 c.target, operations_swap]
    · show niche.DerivedCRS.is_equivalent_to.once _ l r = niche.DerivedCRS.is_equivalent_to.once _ r l
      unfold niche.DerivedCRS.is_equivalent_to.once CoordinateSystem.is_equivalent_to
      rw [i2, (conversion_comm _ _).2.2, coordinate_system_equivalent_comm]
      simp only [eq_comm]

/-- `Crs::is_equivalent_to`: any two systems compare the same way in either order, compound, bound and derived ones included, however deep they are,
with static or dynamic datums. -/
theorem crs_is_equivalent_to_comm (l r : Crs ℝ) : l.is_equivalent_to r = r.is_equivalent_to l :=
  (crs_deep_comm (Rs.loopFuel + 1)).2.1 l r

theorem names_match_strict_comm (a b : String) : buildop.identified_names_match (α := ℝ) a b .Strict = buildop.identified_names_match (α := ℝ) b a .Strict := by
  unfold buildop.identified_names_match
  simp only [if_true, id_run, id_pure]
  exact same_name_comm a b

theorem names_match_strict_refl (a : String) : buildop.identified_names_match (α := ℝ) a a .Strict = true := by
  unfold buildop.identified_names_match
  simp only [if_true, id_run, id_pure]
  exact same_name_refl a

/-- Two methods compare the same way in either order under `Strict` (names, and the names of the parameters), and a method matches itself. -/
theorem method_strict_comm (a b : OperationMethod ℝ) : a.is_equivalent_to_with b .Strict = b.is_equivalent_to_with a .Strict := by
  unfold OperationMethod.is_equivalent_to_with
  simp only [if_true, id_run, id_pure]
  rw [names_match_strict_comm]
  have z := zip_all_comm (fun x y : OperationParameter ℝ => x.is_equivalent_to_with y .Strict) (fun x y => names_match_strict_comm _ _) a.parameters.toList b.parameters.toList
  rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, z]
  simp only [ne_eq, eq_comm]

theorem method_strict_refl (a : OperationMethod ℝ) : a.is_equivalent_to_with a .Strict = true := by
  unfold OperationMethod.is_equivalent_to_with
  simp only [if_true, id_run, id_pure, names_match_strict_refl, not_true, if_false, ne_eq]
  rw [← Array.all_toList, Array.toList_zip]
  exact zip_all_refl (fun x y : OperationParameter ℝ => x.is_equivalent_to_with y .Strict) (fun x => names_match_strict_refl _) _

theorem parameter_strict_comm (a b : Parameter ℝ) : buildop.parameter_equivalent a b .Strict = buildop.parameter_equivalent b a .Strict := by
  unfold buildop.parameter_equivalent buildop.parameter_names_match ParameterValue.is_equivalent_to_with
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, if_true, id_run, id_pure]
  rw [names_match_strict_comm]
  congr 1
  cases a.value <;> cases b.value <;> simp only [eq_comm]
  unfold buildop.measures_equivalent
  simp [eq_comm]

theorem parameter_strict_refl (a : Parameter ℝ) : buildop.parameter_equivalent a a .Strict = true := by
  unfold buildop.parameter_equivalent buildop.parameter_names_match ParameterValue.is_equivalent_to_with
  simp only [names_match_strict_refl, id_run, id_pure, if_true, Bool.true_and]
  cases a.value <;> simp only [decide_true]
  unfold buildop.measures_equivalent
  simp

/-- Two transformations compare the same way in either order (name, method, parameters, interpolation system, accuracy, direction). -/
theorem transformation_is_equivalent_comm (l r : Transformation ℝ) : l.is_equivalent_to r = r.is_equivalent_to l := by
  have c : buildop.crs_option l.interpolation_crs r.interpolation_crs = buildop.crs_option r.interpolation_crs l.interpolation_crs := by
    unfold buildop.crs_option
    unfold Transformation.interpolation_crs
    cases l.interpolation <;> cases r.interpolation <;> simp only
    exact crs_is_equivalent_to_comm _ _
  have v : buildop.values_equivalent l.parameters r.parameters .Strict = buildop.values_equivalent r.parameters l.parameters .Strict := by
    unfold buildop.values_equivalent
    have z := zip_all_comm (fun x y : Parameter ℝ => buildop.parameter_equivalent x y .Strict) parameter_strict_comm l.parameters.toList r.parameters.toList
    simp only [if_true, id_run, id_pure]
    rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, z]
    simp only [eq_comm]
  unfold Transformation.is_equivalent_to Transformation.is_equivalent_to_with
  simp only [ne_eq, reduceCtorEq, false_and, true_and, if_false, not_true, decide_false, Bool.false_or, id_run, id_pure, id_bind]
  rw [names_match_strict_comm, method_strict_comm, c, v]
  cases l.accuracy <;> cases r.accuracy <;> simp only [num_eq, eq_comm]

theorem operation_deep_comm (n : ℕ) : (∀ l r : ConcatenatedOperation ℝ,
      (ConcatenatedOperation.is_equivalent_to.deep n ()).iso19111_model_ConcatenatedOperation_is_equivalent_to l r =
        (ConcatenatedOperation.is_equivalent_to.deep n ()).iso19111_model_ConcatenatedOperation_is_equivalent_to r l) ∧
    (∀ l r : CoordinateOperation ℝ, (ConcatenatedOperation.is_equivalent_to.deep n ()).iso19111_model_CoordinateOperation_is_equivalent_to l r =
        (ConcatenatedOperation.is_equivalent_to.deep n ()).iso19111_model_CoordinateOperation_is_equivalent_to r l) := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    refine ⟨fun l r => ?_, fun l r => ?_⟩
    · show ConcatenatedOperation.is_equivalent_to.once _ l r = ConcatenatedOperation.is_equivalent_to.once _ r l
      unfold ConcatenatedOperation.is_equivalent_to.once
      have z := zip_all_comm (fun a b : ConcatenatedStep ℝ => decide (a.reverse = b.reverse) &&
          (ConcatenatedOperation.is_equivalent_to.deep (α := ℝ) n ()).iso19111_model_CoordinateOperation_is_equivalent_to a.operation b.operation)
        (fun a b => by rw [i2]; simp only [eq_comm]) l.steps.toList r.steps.toList
      rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, z]
      simp only [eq_comm]
    · show CoordinateOperation.is_equivalent_to.once _ l r = CoordinateOperation.is_equivalent_to.once _ r l
      unfold CoordinateOperation.is_equivalent_to.once
      cases l with
      | Conversion => cases r <;> simp only; exact (conversion_comm _ _).2.2
      | Transformation => cases r <;> simp only; exact transformation_is_equivalent_comm _ _
      | Concatenated => cases r <;> simp only; exact i1 _ _

/-- `CoordinateOperation::is_equivalent_to` does not depend on the order of the two, concatenations in concatenations included. -/
theorem operation_is_equivalent_to_comm (l r : CoordinateOperation ℝ) : l.is_equivalent_to r = r.is_equivalent_to l :=
  (operation_deep_comm (Rs.loopFuel + 1)).2 l r

end ProjModel.Gen.iso19111.model

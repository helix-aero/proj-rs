import ProjProofs.Iso.SameOrder
import ProjModel.Gen.iso19111.model.s10

/-! # `Crs::is_equivalent_to` and `CoordinateOperation::is_equivalent_to`: strict equivalence does not depend on the order -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.model

open LotC Gen.iso19111.equiv

/-- No reference epoch on a geodetic datum, when there is one. -/
def Still (d : Option (GeodeticReferenceFrame ℝ)) : Prop := ∀ f, d = some f → f.frame_reference_epoch = none

/-- A system all of whose datums, however deep, are static (no reference epoch). -/
inductive Static : Crs ℝ → Prop
  | geographic (c) : Still c.datum' → Static (.Geographic c)
  | geodetic (c) : Still (Same.datumOf c) → Static (.Geodetic c)
  | projected (c) : Still (Same.datumOf c.base_crs) → Static (.Projected c)
  | derived_projected (c) : Still (Same.datumOf c.base_crs.base_crs) → Static (.DerivedProjected c)
  | vertical (c) : (∀ f, c.datum' = some f → f.frame_reference_epoch = none) → Static (.Vertical c)
  | engineering (c) : Static (.Engineering c)
  | temporal (c) : Static (.Temporal c)
  | parametric (c) : Static (.Parametric c)
  | derived (c) : Static c.base → Static (.Derived c)
  | bound (c) : Static c.source → Static c.target → Static (.Bound c)
  | compound (c) : (∀ x ∈ c.components.toList, Static x) → Static (.Compound c)

theorem Still.agree {a b : Option (GeodeticReferenceFrame ℝ)} (h : Still a) : Same.DatumsAgree a b := by
  intro f g e _
  apply ModelsAgree.of
  left
  unfold geodetic_motion
  rw [h f e]; rfl

theorem zip_all_comm_on {β : Type} (f : β → β → Bool) (l r : List β) (h : ∀ a ∈ l, ∀ b, f a b = f b a) :
    (l.zip r).all (fun x => f x.1 x.2) = (r.zip l).all (fun x => f x.1 x.2) := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih => cases r with
    | nil => simp
    | cons b r => simp [h a (by simp) b, ih r (fun a ha => h a (by simp [ha]))]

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

/-- Two projected systems compare the same way in either order, when the datum of one of them is static. -/
theorem projected_strict_comm (l r : ProjectedCRS ℝ) (h : Still (Same.datumOf l.base_crs)) : l.is_equivalent_to r = r.is_equivalent_to l := by
  unfold ProjectedCRS.is_equivalent_to ProjectedCRS.is_equivalent_to_with projected_conversion_equivalent cs_axes_match_for
  simp only [id_run, id_pure, id_bind, ne_eq, not_true, if_false, if_true, reduceCtorEq, false_and, decide_false, Bool.false_or]
  rw [same_name_comm, Same.geodetic_strict_comm _ _ h.agree, (conversion_comm _ _).2.1, axes_comm]

private theorem vertical_frames_comm (f g : VerticalReferenceFrame ℝ) (h : f.frame_reference_epoch = none) :
    (same_name (α := ℝ) f.name g.name && same_epoch f.frame_reference_epoch g.frame_reference_epoch && models_equivalent (α := ℝ) (vertical_motion f) (vertical_motion g)) =
    (same_name (α := ℝ) g.name f.name && same_epoch g.frame_reference_epoch f.frame_reference_epoch && models_equivalent (α := ℝ) (vertical_motion g) (vertical_motion f)) := by
  have m : ModelsAgree (vertical_motion f) (vertical_motion g) := ModelsAgree.of _ _ (Or.inl (by unfold vertical_motion; rw [h]; rfl))
  rw [same_name_comm, m, h]
  cases g.frame_reference_epoch <;> rfl

/-- So do two vertical ones. -/
theorem vertical_crs_strict_comm (l r : VerticalCRS ℝ) (h : ∀ f, l.datum' = some f → f.frame_reference_epoch = none) :
    l.is_equivalent_to r = r.is_equivalent_to l := by
  have a : vertical_anchor l r = vertical_anchor r l := by
    unfold vertical_anchor
    revert h
    generalize l.datum' = a, r.datum' = b, l.datum_ensemble = c, r.datum_ensemble = d
    intro h
    cases a <;> cases b
    · cases c <;> cases d <;> simp only [ensemble_equivalent, same_name_comm]
    · cases c <;> cases d <;> simp only
    · cases c <;> cases d <;> simp only
    · exact vertical_frames_comm _ _ (h _ rfl)
  unfold VerticalCRS.is_equivalent_to
  rw [same_name_comm, a, axes_comm]

theorem engineering_strict_comm (l r : EngineeringCRS ℝ) : l.is_equivalent_to r = r.is_equivalent_to l := by
  unfold EngineeringCRS.is_equivalent_to EngineeringCRS.is_equivalent_to_with EngineeringDatum.is_equivalent_to
  simp only [if_true, id_run, id_pure]
  rw [same_name_comm, same_name_comm l.datum'.name, coordinate_system_equivalent_comm]

theorem crs_deep_comm (n : ℕ) : (∀ l r : CompoundCRS ℝ, (∀ x ∈ l.components.toList, Static x) →
      (CompoundCRS.is_equivalent_to.deep n ()).iso19111_model_CompoundCRS_is_equivalent_to l r = (CompoundCRS.is_equivalent_to.deep n ()).iso19111_model_CompoundCRS_is_equivalent_to r l) ∧
    (∀ l r : Crs ℝ, Static l →
      (CompoundCRS.is_equivalent_to.deep n ()).iso19111_model_Crs_is_equivalent_to l r = (CompoundCRS.is_equivalent_to.deep n ()).iso19111_model_Crs_is_equivalent_to r l) ∧
    (∀ l r : niche.DerivedCRS ℝ, Static l.base →
      (CompoundCRS.is_equivalent_to.deep n ()).iso19111_niche_DerivedCRS_is_equivalent_to l r = (CompoundCRS.is_equivalent_to.deep n ()).iso19111_niche_DerivedCRS_is_equivalent_to r l) := by
  induction n with
  | zero => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨fun l r h => ?_, fun l r h => ?_, fun l r h => ?_⟩
    · show CompoundCRS.is_equivalent_to.once _ l r = CompoundCRS.is_equivalent_to.once _ r l
      unfold CompoundCRS.is_equivalent_to.once
      have z := zip_all_comm_on (CompoundCRS.is_equivalent_to.deep (α := ℝ) n ()).iso19111_model_Crs_is_equivalent_to l.components'.toList r.components'.toList
        (fun a ha b => i2 a b (h a ha))
      rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, same_name_comm, z]
      simp only [eq_comm]
    · show Crs.is_equivalent_to.once _ l r = Crs.is_equivalent_to.once _ r l
      unfold Crs.is_equivalent_to.once
      cases h with
      | geographic c h =>
        cases r with
        | Geographic d => exact Same.geographic_strict_comm _ _ h.agree
        | Geodetic d => cases d with
          | Geographic d => exact Same.geographic_strict_comm _ _ h.agree
          | _ => simp only
        | _ => simp only
      | geodetic c h =>
        cases r with
        | Geodetic d => exact Same.geodetic_strict_comm _ _ h.agree
        | Geographic d => cases c with
          | Geographic c => exact Same.geographic_strict_comm _ _ (Still.agree h)
          | _ => simp only
        | _ => cases c <;> simp only
      | projected c h => cases r <;> simp only; exact projected_strict_comm _ _ h
      | vertical c h => cases r <;> simp only; exact vertical_crs_strict_comm _ _ h
      | engineering c => cases r <;> simp only; exact engineering_strict_comm _ _
      | derived_projected c h =>
        cases r <;> simp only
        rw [same_name_comm, projected_strict_comm _ _ h, (conversion_comm _ _).1, coordinate_system_equivalent_comm]
      | temporal c =>
        cases r <;> simp only
        unfold niche.TemporalCRS.is_equivalent_to niche.TemporalDatum.is_equivalent_to CoordinateSystem.is_equivalent_to
        rw [coordinate_system_equivalent_comm]
        simp only [eq_comm]
      | parametric c =>
        cases r <;> simp only
        unfold niche.ParametricCRS.is_equivalent_to CoordinateSystem.is_equivalent_to
        rw [coordinate_system_equivalent_comm]
        simp only [eq_comm]
      | derived c h => cases r <;> simp only; exact i3 _ _ h
      | compound c h => cases r <;> simp only; exact i1 _ _ h
      | bound c h1 h2 =>
        cases r <;> simp only [BoundCRS.source_crs, BoundCRS.target_crs]
        rw [same_name_comm, i2 _ _ h1, i2 _ _ h2, operations_swap]
    · show niche.DerivedCRS.is_equivalent_to.once _ l r = niche.DerivedCRS.is_equivalent_to.once _ r l
      unfold niche.DerivedCRS.is_equivalent_to.once CoordinateSystem.is_equivalent_to
      rw [i2 _ _ h, (conversion_comm _ _).2.2, coordinate_system_equivalent_comm]
      simp only [eq_comm]

/-- `Crs::is_equivalent_to`: a system whose datums are all static compares with any other the same way in either order, compound, bound and derived ones
included, however deep they are. (With two dynamic datums the two names of the deformation models are compared by a function that is not known to be symmetric.) -/
theorem crs_is_equivalent_to_comm (l r : Crs ℝ) (h : Static l) : l.is_equivalent_to r = r.is_equivalent_to l :=
  (crs_deep_comm (Rs.loopFuel + 1)).2.1 l r h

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

/-- The system a transformation interpolates in is static, when it has one. -/
def StillGrid (t : Transformation ℝ) : Prop := ∀ c, t.interpolation = some c → Static c

/-- Two transformations compare the same way in either order (name, method, parameters, interpolation system, accuracy, direction). -/
theorem transformation_is_equivalent_comm (l r : Transformation ℝ) (h : StillGrid l) : l.is_equivalent_to r = r.is_equivalent_to l := by
  have c : buildop.crs_option l.interpolation_crs r.interpolation_crs = buildop.crs_option r.interpolation_crs l.interpolation_crs := by
    unfold buildop.crs_option
    unfold StillGrid at h
    unfold Transformation.interpolation_crs
    revert h
    cases l.interpolation <;> cases r.interpolation <;> intro h <;> simp only
    exact crs_is_equivalent_to_comm _ _ (h _ rfl)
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

/-- Every transformation of an operation interpolates in a static system, when it interpolates. -/
inductive StaticGrids : CoordinateOperation ℝ → Prop
  | conversion (c) : StaticGrids (.Conversion c)
  | transformation (t) : StillGrid t → StaticGrids (.Transformation t)
  | concatenated (c : ConcatenatedOperation ℝ) : (∀ s ∈ c.steps.toList, StaticGrids s.operation) → StaticGrids (.Concatenated c)

theorem operation_deep_comm (n : ℕ) : (∀ l r : ConcatenatedOperation ℝ, (∀ s ∈ l.steps.toList, StaticGrids s.operation) →
      (ConcatenatedOperation.is_equivalent_to.deep n ()).iso19111_model_ConcatenatedOperation_is_equivalent_to l r =
        (ConcatenatedOperation.is_equivalent_to.deep n ()).iso19111_model_ConcatenatedOperation_is_equivalent_to r l) ∧
    (∀ l r : CoordinateOperation ℝ, StaticGrids l → (ConcatenatedOperation.is_equivalent_to.deep n ()).iso19111_model_CoordinateOperation_is_equivalent_to l r =
        (ConcatenatedOperation.is_equivalent_to.deep n ()).iso19111_model_CoordinateOperation_is_equivalent_to r l) := by
  induction n with
  | zero => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    refine ⟨fun l r h => ?_, fun l r h => ?_⟩
    · show ConcatenatedOperation.is_equivalent_to.once _ l r = ConcatenatedOperation.is_equivalent_to.once _ r l
      unfold ConcatenatedOperation.is_equivalent_to.once
      have z := zip_all_comm_on (fun a b : ConcatenatedStep ℝ => decide (a.reverse = b.reverse) &&
          (ConcatenatedOperation.is_equivalent_to.deep (α := ℝ) n ()).iso19111_model_CoordinateOperation_is_equivalent_to a.operation b.operation)
        l.steps.toList r.steps.toList (fun a ha b => by rw [i2 _ _ (h a ha)]; simp only [eq_comm])
      rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, z]
      simp only [eq_comm]
    · show CoordinateOperation.is_equivalent_to.once _ l r = CoordinateOperation.is_equivalent_to.once _ r l
      unfold CoordinateOperation.is_equivalent_to.once
      cases h with
      | conversion => cases r <;> simp only; exact (conversion_comm _ _).2.2
      | transformation _ h => cases r <;> simp only; exact transformation_is_equivalent_comm _ _ h
      | concatenated _ h => cases r <;> simp only; exact i1 _ _ h

/-- `CoordinateOperation::is_equivalent_to` does not depend on the order of the two, concatenations in concatenations included, when the systems the
transformations of one side interpolate in are static. -/
theorem operation_is_equivalent_to_comm (l r : CoordinateOperation ℝ) (h : StaticGrids l) : l.is_equivalent_to r = r.is_equivalent_to l :=
  (operation_deep_comm (Rs.loopFuel + 1)).2 l r h

end ProjModel.Gen.iso19111.model

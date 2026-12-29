import ProjProofs.Iso.SameOrder
import ProjModel.Gen.iso19111.model.s10

/-! # `iso19111::equiv`: conversions and operations, compared through functions that call each other -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.equiv

open LotC Gen.iso19111.model

/-- What `Strict` compares in two conversions: the names, the method codes, the parameters in their order. -/
noncomputable def strictly (l r : Conversion ℝ) : Bool :=
  same_name (α := ℝ) l.name r.name && decide (l.method'.code' = r.method'.code') && decide (Int.ofNat l.parameters'.size = Int.ofNat r.parameters'.size) &&
    (l.parameters'.zip r.parameters').all fun x => parameter_equivalent x.1 x.2

theorem strictly_comm (l r : Conversion ℝ) : strictly l r = strictly r l := by
  unfold strictly
  have z := zip_all_comm (parameter_equivalent (α := ℝ)) parameter_equivalent_comm l.parameters'.toList r.parameters'.toList
  rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, same_name_comm, z]
  simp only [eq_comm]

theorem strictly_refl (l : Conversion ℝ) : strictly l l = true := by
  unfold strictly
  rw [← Array.all_toList, Array.toList_zip, zip_all_refl _ parameter_equivalent_refl, same_name_refl]
  simp

theorem conversion_for_strict (rec' : Unit → conversion_equivalent.Cycle ℝ) (l r : Conversion ℝ) : conversion_equivalent_for.once rec' l r .Strict = strictly l r := by
  unfold conversion_equivalent_for.once strictly
  simp only [ne_eq, not_true, false_and, if_false, id_run, id_pure]

/-- The four functions that compare two conversions call each other; under `Strict` all four answer the same comparison of the names, the method codes and
the parameters, for any two conversions: the recursion ends. -/
theorem conversion_strict_all (l r : Conversion ℝ) : conversion_equivalent l r = strictly l r ∧ conversion_equivalent_for l r .Strict = strictly l r ∧
    l.is_equivalent_to r = strictly l r ∧ l.is_equivalent_to_with r .Strict = strictly l r := by
  have a (n : ℕ) : conversion_equivalent.once (conversion_equivalent.deep (n + 1)) l r = strictly l r := conversion_for_strict (conversion_equivalent.deep n) l r
  have b (n : ℕ) : Conversion.is_equivalent_to.once (conversion_equivalent.deep (n + 2)) l r = strictly l r := a n
  have c (n : ℕ) : Conversion.is_equivalent_to_with.once (conversion_equivalent.deep (n + 3)) l r .Strict = strictly l r := b n
  exact ⟨a 999999, conversion_for_strict _ l r, b 999998, c 999997⟩

/-- Under `Strict` the order of two conversions never decides, and a conversion is equivalent to itself. -/
theorem conversion_strict_comm (l r : Conversion ℝ) : l.is_equivalent_to r = r.is_equivalent_to l := by
  rw [(conversion_strict_all l r).2.2.1, (conversion_strict_all r l).2.2.1, strictly_comm]
theorem conversion_strict_refl (l : Conversion ℝ) : l.is_equivalent_to l = true := by
  rw [(conversion_strict_all l l).2.2.1, strictly_refl]

/-- `Strict` does not look at the side a conversion is taken on: exchanging its ends, or its `inverted` mark, changes nothing. -/
theorem conversion_strict_ignores (l r : Conversion ℝ) (b : Bool) (s t : Option (Crs ℝ)) :
    Conversion.is_equivalent_to { l with inverted := b, source := s, target := t } r = l.is_equivalent_to r := by
  rw [(conversion_strict_all _ r).2.2.1, (conversion_strict_all l r).2.2.1]; rfl

theorem transformation_refl (t : Transformation ℝ) : transformation_equivalent t t = true := by
  unfold transformation_equivalent
  rw [← Array.all_toList, Array.toList_zip, zip_all_refl _ parameter_equivalent_refl, same_name_refl]
  simp

/-- Concatenations at most `n` deep. -/
inductive Nested : ℕ → CoordinateOperation ℝ → Prop
  | conversion (n) (c) : Nested n (.Conversion c)
  | transformation (n) (t) : Nested n (.Transformation t)
  | concatenated (n) (c : ConcatenatedOperation ℝ) : (∀ s ∈ c.steps.toList, Nested n s.operation) → Nested (n + 1) (.Concatenated c)

theorem operations_deep_comm (n : ℕ) : ∀ l r : CoordinateOperation ℝ, operations_equivalent.deep n l r = operations_equivalent.deep n r l := by
  induction n with
  | zero => intro l r; rfl
  | succ n ih =>
    intro l r
    show operations_equivalent.once _ l r = operations_equivalent.once _ r l
    unfold operations_equivalent.once
    cases l <;> cases r <;> simp only
    · exact conversion_strict_comm _ _
    · exact Same.transformation_comm _ _
    · rename_i l r
      have z := zip_all_comm (fun a b : ConcatenatedStep ℝ => operations_equivalent.deep (α := ℝ) n a.operation' b.operation') (fun a b => ih _ _)
        l.steps'.toList r.steps'.toList
      rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, same_name_comm, z]
      simp only [eq_comm]

/-- `operations_equivalent` never depends on the order of the two operations, concatenations in concatenations included. -/
theorem operations_equivalent_comm (l r : CoordinateOperation ℝ) : operations_equivalent l r = operations_equivalent r l :=
  operations_deep_comm (Rs.loopFuel + 1) l r

theorem operations_deep_refl (n : ℕ) : ∀ o : CoordinateOperation ℝ, Nested n o → operations_equivalent.deep (n + 1) o o = true := by
  induction n with
  | zero =>
    intro o h
    cases h
    · exact conversion_strict_refl _
    · exact transformation_refl _
  | succ n ih =>
    intro o h
    cases h with
    | conversion => exact conversion_strict_refl _
    | transformation => exact transformation_refl _
    | concatenated _ c h =>
      show operations_equivalent.once (operations_equivalent.deep (n + 1)) (.Concatenated c) (.Concatenated c) = true
      unfold operations_equivalent.once
      simp only [same_name_refl, decide_true, Bool.true_and]
      rw [← Array.all_toList, Array.toList_zip, List.all_eq_true]
      rintro ⟨a, b⟩ hx
      have e : a = b := by
        obtain ⟨i, h1, h2⟩ := List.mem_iff_getElem.mp hx
        rw [List.getElem_zip] at h2
        exact (Prod.ext_iff.mp h2).1.symm.trans (Prod.ext_iff.mp h2).2
      subst e
      exact ih a.operation (h a (List.of_mem_zip hx).1)

/-- An operation is equivalent to itself, whatever is in it (concatenations less than a million deep). -/
theorem operations_equivalent_refl (o : CoordinateOperation ℝ) (h : Nested Rs.loopFuel o) : operations_equivalent o o = true :=
  operations_deep_refl Rs.loopFuel o h

/-- `operations_equivalent` does not look at the direction of the steps: two concatenations of the same steps, some of them taken backwards in one only,
are equivalent to it. `CoordinateOperation::is_equivalent_to` tells them apart (`concatenated_needs_reverse`). -/
theorem operations_equivalent_ignores_reverse (c : ConcatenatedOperation ℝ) (o : CoordinateOperation ℝ) (f : ConcatenatedStep ℝ → Bool) :
    operations_equivalent (.Concatenated { c with steps := c.steps.map fun s => { s with reverse := f s } }) o = operations_equivalent (.Concatenated c) o := by
  unfold operations_equivalent operations_equivalent.once
  cases o with
  | Conversion | Transformation => rfl
  | Concatenated d =>
    simp only [ConcatenatedOperation.steps', ConcatenatedOperation.name, Array.size_map]
    congr 1
    rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, Array.toList_map]
    generalize c.steps.toList = l
    generalize d.steps.toList = r
    induction l generalizing r with
    | nil => rfl
    | cons a l ih => cases r <;> simp_all [ConcatenatedStep.operation']

/-- `CoordinateOperation::is_equivalent_to` says yes only for two operations of one kind. For two concatenations it wants as many steps, each in the same
direction as the one of the other side. -/
theorem concatenated_needs_reverse (c d : ConcatenatedOperation ℝ) (h : CoordinateOperation.is_equivalent_to (.Concatenated c) (.Concatenated d) = true) :
    c.steps.map (·.reverse) = d.steps.map (·.reverse) := by
  have h : ConcatenatedOperation.is_equivalent_to.once (ConcatenatedOperation.is_equivalent_to.deep 999999) c d = true := h
  unfold ConcatenatedOperation.is_equivalent_to.once at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_inj] at h
  obtain ⟨h1, h2⟩ := h
  rw [Array.all_eq_true] at h2
  apply Array.ext (by simpa using h1)
  intro i a b
  simp only [Array.size_map] at a b
  have := h2 i (by simp; omega)
  simp only [Array.getElem_zip, Bool.and_eq_true, decide_eq_true_eq] at this
  simpa using this.1

theorem is_equivalent_kind (l r : CoordinateOperation ℝ) (c : Equivalence) (h : l.is_equivalent_to_with r c = true) : l.ctorIdx = r.ctorIdx := by
  unfold CoordinateOperation.is_equivalent_to_with CoordinateOperation.is_equivalent_to_with.once at h
  split_ifs at h
  · unfold CoordinateOperation.is_equivalent_to CoordinateOperation.is_equivalent_to.once at h
    cases l <;> cases r <;> first | rfl | simp at h
  · cases l <;> cases r <;> first | rfl | simp at h

end ProjModel.Gen.iso19111.equiv

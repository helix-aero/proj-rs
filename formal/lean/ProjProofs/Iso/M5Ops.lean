import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.bound_ops.s03
import ProjModel.Gen.iso19111.bound_ops.s04
import ProjModel.Gen.iso19111.bound_ops.s09

/-! # `iso19111::bound_ops`: the ends of an operation, before and after they are replaced -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.bound_ops
open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- After `set_endpoints`, the operation goes from the given source to the given target, whatever its kind. -/
theorem m5_set_endpoints_ends (op : CoordinateOperation α) (s t : Crs α) :
    operation_source (set_endpoints op s t) = some s ∧ operation_target (set_endpoints op s t) = some t := by
  cases op <;> exact ⟨rfl, rfl⟩

/-- The last ends win: setting them twice is setting them once with the second pair. -/
theorem m5_set_endpoints_last (op : CoordinateOperation α) (s t s' t' : Crs α) :
    set_endpoints (set_endpoints op s t) s' t' = set_endpoints op s' t' := by
  cases op <;> rfl

/-- The ends of a step are those of its operation, exchanged when the step is run backwards. -/
theorem m5_step_ends (step : ConcatenatedStep α) :
    step_source step = (if step.reverse then operation_target step.operation else operation_source step.operation) ∧
    step_target step = (if step.reverse then operation_source step.operation else operation_target step.operation) := by
  unfold step_source step_target
  rcases step with ⟨op, _ | _⟩ <;> cases op <;> exact ⟨rfl, rfl⟩

/-- Turning a step around exchanges its ends. -/
theorem m5_step_flip (step : ConcatenatedStep α) :
    step_source { step with reverse := !step.reverse } = step_target step ∧
    step_target { step with reverse := !step.reverse } = step_source step := by
  rcases step with ⟨op, _ | _⟩ <;> exact ⟨rfl, rfl⟩

/-- The deep version sets the two ends as well, at any depth of calls above the first. -/
theorem m5_update_inverse_ends_once (rec' : Unit → set_endpoints_update_inverse.Cycle α) (op : CoordinateOperation α)
    (s t : Crs α) :
    operation_source (set_endpoints_update_inverse.once rec' op s t) = some s ∧
    operation_target (set_endpoints_update_inverse.once rec' op s t) = some t := by
  unfold set_endpoints_update_inverse.once
  cases op with
  | Conversion c => exact ⟨rfl, rfl⟩
  | Transformation c => exact ⟨rfl, rfl⟩
  | Concatenated c =>
    simp only [set_endpoints, Crs.share, id_run, id_bind, id_pure]
    have last : ∀ c' : ConcatenatedOperation α, c'.source = some s → c'.target = some t →
        ∀ (P : Prop) [Decidable P] (o : Option (Crs α)) (st : Crs α → Array (ConcatenatedStep α)),
        operation_source (if P then (match o with
          | some l => CoordinateOperation.Concatenated { c' with steps := st l }
          | _ => .Concatenated c') else .Concatenated c') = some s ∧
        operation_target (if P then (match o with
          | some l => CoordinateOperation.Concatenated { c' with steps := st l }
          | _ => .Concatenated c') else .Concatenated c') = some t := by
      intro c' h1 h2 P _ o st
      by_cases p : P
      · simp only [p, ite_true]
        cases o <;> exact ⟨h1, h2⟩
      · simp only [p, ite_false]
        exact ⟨h1, h2⟩
    split
    · split
      · exact last _ rfl rfl _ _ _
      · exact last _ rfl rfl _ _ _
    · exact last _ rfl rfl _ _ _

/-- `set_endpoints_update_inverse` leaves an operation from the given source to the given target. -/
theorem m5_update_inverse_ends (op : CoordinateOperation α) (s t : Crs α) :
    operation_source (set_endpoints_update_inverse op s t) = some s ∧
    operation_target (set_endpoints_update_inverse op s t) = some t :=
  m5_update_inverse_ends_once _ op s t

/-- On an operation that is not a concatenation it does the same thing as `set_endpoints`. -/
theorem m5_update_inverse_single (op : CoordinateOperation α) (s t : Crs α)
    (h : ∀ c, op ≠ .Concatenated c) : set_endpoints_update_inverse op s t = set_endpoints op s t := by
  cases op with
  | Conversion c => rfl
  | Transformation c => rfl
  | Concatenated c => exact (h c rfl).elim

/-- A step takes the ends it is given in its own direction: run backwards or not, it now goes from `s` to `t`. -/
theorem m5_step_endpoints (step : ConcatenatedStep α) (s t : Crs α) :
    step_source (set_step_endpoints step s t) = some s ∧ step_target (set_step_endpoints step s t) = some t ∧
    (set_step_endpoints step s t).reverse = step.reverse := by
  have H : ∀ st : ConcatenatedStep α, set_step_endpoints st s t =
      { st with operation := if st.reverse then
          set_endpoints_update_inverse.once (set_endpoints_update_inverse.deep 999999) st.operation t s else
          set_endpoints_update_inverse.once (set_endpoints_update_inverse.deep 999999) st.operation s t } := by
    intro st
    rcases st with ⟨op, _ | _⟩ <;> rfl
  rw [H, (m5_step_ends _).1, (m5_step_ends _).2]
  rcases step with ⟨op, _ | _⟩
  · exact ⟨(m5_update_inverse_ends_once _ op s t).1, (m5_update_inverse_ends_once _ op s t).2, rfl⟩
  · exact ⟨(m5_update_inverse_ends_once _ op t s).2, (m5_update_inverse_ends_once _ op t s).1, rfl⟩

/-- `extract_geodetic` answers with a geographic or geodetic CRS only, and asking again changes nothing. -/
theorem m5_extract_geodetic (crs g : Crs α) (h : extract_geodetic crs = some g) :
    ((∃ x, g = .Geographic x) ∨ ∃ x, g = .Geodetic x) ∧ extract_geodetic g = some g := by
  cases crs <;> simp only [extract_geodetic, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact ⟨.inl ⟨_, rfl⟩, rfl⟩
  · exact ⟨.inr ⟨_, rfl⟩, rfl⟩
  · exact ⟨.inr ⟨_, rfl⟩, rfl⟩

/-- The number of axes of one single CRS: 3 for a geocentric one, 1 for a vertical one, the length of the list of axes for
a geographic or a projected one, and no answer for a compound or a bound one. -/
theorem m5_single_axis_count (g : GeographicCRS α) (c : GeocentricCRS α) (p : ProjectedCRS α) (v : VerticalCRS α)
    (k : CompoundCRS α) (b : BoundCRS α) :
    single_axis_count (.Geographic g) = some (g.coordinate_system.axes.size : ℤ) ∧
    single_axis_count (.Geodetic (.Geographic g)) = some (g.coordinate_system.axes.size : ℤ) ∧
    single_axis_count (.Geodetic (.Geocentric c)) = some 3 ∧
    single_axis_count (.Projected p) = some (p.coordinate_system.axes.size : ℤ) ∧
    single_axis_count (.Vertical v) = some 1 ∧
    single_axis_count (.Compound k) = none ∧ single_axis_count (.Bound b) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The transformation of a bound CRS always has two ends once `with_endpoints` ran, and a target it already had, or a
source that is not a projected CRS, is kept. -/
theorem m5_with_endpoints (b : BoundCRS α) (tr : Transformation α) (h : b.transformation = .Transformation tr) :
    ∃ tr', with_endpoints b = .Transformation tr' ∧ tr'.source.isSome = true ∧ tr'.target.isSome = true ∧
      (∀ t, tr.target = some t → tr'.target = some t) ∧ (tr.target = none → tr'.target = some b.target) ∧
      (∀ s, tr.source = some s → (∀ p, s ≠ .Projected p) → tr'.source = some s) ∧ tr'.parameters = tr.parameters ∧
      tr'.method = tr.method := by
  unfold with_endpoints BoundCRS.transformation'
  rw [h]
  simp only [id_run, id_bind, id_pure, BoundCRS.target_crs]
  rcases tr with ⟨a1, a2, a3, src, tgt, a6, a7⟩
  cases src with
  | none => cases tgt <;> simp
  | some s => cases s <;> cases tgt <;> simp

/-- The Clarke 1866 step is named after its two ends, and goes from one to the other. -/
theorem m5_clarke_66 (op : CoordinateOperation α) (s t : Crs α) :
    operation_source (clarke_66_transformation op s t) = some s ∧
    operation_target (clarke_66_transformation op s t) = some t ∧
    (match clarke_66_transformation op s t with
      | .Conversion c => c.identified.name
      | .Transformation c => c.identified.name
      | .Concatenated c => c.identified.name) = "Transformation from " ++ s.name ++ " to " ++ t.name := by
  cases op <;> exact ⟨rfl, rfl, rfl⟩

/-- Without a geodetic frame on the left there is no equivalence of datums, and no NAD27 to NAD83 step of the Clarke 1866
kind. -/
theorem m5_datums_need_frame (l r t : Crs α) (h : equiv.geodetic_frame l = none) :
    datums_equivalent l r = false ∧ is_clarke_66_nad27_to_nad83 l r t = false := by
  unfold datums_equivalent is_clarke_66_nad27_to_nad83
  simp [h]

end ProjModel.Gen.iso19111.bound_ops

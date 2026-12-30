import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # Two operations in a row: name, ends, accuracy, extent -/

namespace ProjModel.M8Chain

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.compound

variable {α : Type} [Num α]

/-- `chain`: one operation is given as it is; several become a concatenation whose name joins theirs with ` + `, from the source
of the first to the target of the last, each step forward, valid on the extent given. -/
theorem m8_chain (l : Array (CoordinateOperation α)) (o : CoordinateOperation α) (x : Option (ObjectDomain α)) :
    chain #[o] x = o
      ∧ (l.size ≠ 1 → ∃ k, chain l x = .Concatenated k ∧ k.identified.name = Rs.join (l.map CoordinateOperation.name) " + "
          ∧ k.steps = l.map (fun o => ⟨o, false⟩) ∧ k.source = (l[0]?).bind bound_ops.operation_source
          ∧ k.target = l.back?.bind bound_ops.operation_target ∧ k.identified.domains = x.toArray ∧ k.computed_name = true) := by
  constructor
  · unfold chain chain.once; rfl
  · intro h
    unfold chain
    generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
    unfold chain.once
    simp only [h, ite_false]
    refine ⟨_, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
    · exact Option.map_id'
    · exact Option.map_id'

/-- `compute_metadata` refuses exactly the operations without a common extent, when the context does not want them. -/
theorem m8_compute_metadata (l : Array (CoordinateOperation α)) (c : factory.CoordinateOperationContext α) :
    compute_metadata l c = none ↔ derived.joint_extent (kept_steps l) = none ∧ c.disallows_empty_intersection = true := by
  unfold compute_metadata
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold compute_metadata.once
  simp only []
  by_cases h : (derived.joint_extent (kept_steps l)).isNone = true ∧ c.disallows_empty_intersection = true
  · rw [ite_eq_left h]
    exact ⟨fun _ => ⟨Option.isNone_iff_eq_none.mp h.1, h.2⟩, fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun k => (by cases k), fun k => absurd ⟨Option.isNone_iff_eq_none.mpr k.1, k.2⟩ h⟩

/-- `get_accuracy`: 0 for a conversion, the stored value when there is one, -1 for a transformation without any. -/
theorem m8_get_accuracy (c : Conversion α) (t : Transformation α) (o : CoordinateOperation α) (a : α) (h : t.accuracy = none) :
    get_accuracy (.Conversion c) = 0.0 ∧ get_accuracy (.Transformation t) = -1.0
      ∧ ((∀ c, o ≠ .Conversion c) → o.accuracy = some a → get_accuracy o = a) := by
  unfold get_accuracy
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  refine ⟨rfl, ?_, ?_⟩
  · unfold get_accuracy.once CoordinateOperation.accuracy Transformation.accuracy'
    simp only [h]
  · intro k g
    unfold get_accuracy.once
    cases o with
    | Conversion c => exact absurd rfl (k c)
    | _ => simp only [g]

/-- A conversion is never the operation that does nothing, even when its PROJ string would be `+proj=noop`. -/
theorem m8_is_noop (c : Conversion α) : is_noop (.Conversion c) = false := by
  unfold is_noop
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  rfl

/-- `concatenate_vertical_steps`: a concatenation it gives goes from the vertical CRS to the geographic CRS asked for. -/
theorem m8_concatenate_vertical (l : Array (CoordinateOperation α)) (v : Crs α) (g : GeographicCRS α) (k : ConcatenatedOperation α)
    (h : concatenate_vertical_steps l v g = .Concatenated k) : k.source = some v ∧ k.target = some (.Geographic g) := by
  unfold concatenate_vertical_steps at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r at h
  unfold concatenate_vertical_steps.once at h
  simp only [] at h
  generalize (r ()).part0.iso19111_compound_compute_metadata_unchecked l = o at h
  cases o <;> cases h
  exact ⟨rfl, rfl⟩

/-- `bound_cancels`: only a bound CRS, geographic on both sides, before a geographic target. -/
theorem m8_bound_cancels (c t : Crs α) (i : GeographicCRS α) (h : bound_cancels c t i = true) :
    ∃ b x y z, c = .Bound b ∧ factory.geographic_of b.source_crs = some x ∧ factory.geographic_of b.target_crs = some y
      ∧ factory.geographic_of t = some z := by
  unfold bound_cancels at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r at h
  unfold bound_cancels.once at h
  cases c with
  | Bound b =>
    simp only [] at h
    cases hx : factory.geographic_of b.source_crs with
    | none => simp only [hx] at h; cases h
    | some x =>
      cases hz : factory.geographic_of t with
      | none => simp only [hx, hz] at h; cases h
      | some z =>
        cases hy : factory.geographic_of b.target_crs with
        | none => simp only [hx, hy, hz] at h; cases h
        | some y => exact ⟨b, x, y, z, rfl, hx, hy, rfl⟩
  | _ => cases h

/-- `horizontal_only`: a horizontal part that is not geographic gives no operation, and that is not an error. -/
theorem m8_horizontal_only (f : factory.CoordinateOperationFactory) (s t c : Crs α) (x : factory.CoordinateOperationContext α)
    (h : factory.geographic_of c = none) : horizontal_only f s t c x = .ok #[] := by
  unfold horizontal_only
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold horizontal_only.once
  rw [ite_eq_left (by rw [h]; rfl)]; rfl

/-- `proj_based_operation`: the operation has the name, the ends and the steps given, each step forward, and only exists when its
PROJ string can be written. -/
theorem m8_proj_based_operation (n : String) (s t : Crs α) (l : Array (CoordinateOperation α)) (a : Option α) (p : ProjBased α)
    (o : CoordinateOperation α) (h : proj_based_operation n s t l a p = some o) :
    ∃ k, o = .Concatenated k ∧ k.identified.name = n ∧ k.source = some s ∧ k.target = some t ∧ k.proj_based = some p
      ∧ k.steps = l.map (fun o => ⟨o, false⟩) ∧ k.computed_name = false := by
  unfold proj_based_operation at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r at h
  unfold proj_based_operation.once at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  cases h
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `promote_with_axis`: the first two axes, then the height given, in the place of the one that was there. -/
theorem m8_promote_with_axis (g : GeographicCRS α) (x y z a : Axis α) (h : g.coordinate_system.axes = #[x, y, z]) :
    (promote_with_axis g (some a)).coordinate_system.axes = #[x, y, a]
      ∧ (promote_with_axis g none).coordinate_system.axes = #[x, y, Axis.new "Ellipsoidal height" "h" "up" .metre] := by
  obtain ⟨i, d, m, ⟨j, l⟩, c⟩ := g
  cases h
  have e (n : ℕ) (b : Option (Axis α)) :
      (promote_with_axis.once (Gen.crs.ignf_definition.deep (α := α) (n + 1)) ⟨i, d, m, ⟨j, #[x, y, z]⟩, c⟩ b).coordinate_system.axes
        = #[x, y, b.getD (Axis.new "Ellipsoidal height" "h" "up" .metre)] := by
    cases b <;> rfl
  constructor
  · unfold promote_with_axis
    rw [show Rs.loopFuel = 999999 + 1 from rfl, e]; rfl
  · unfold promote_with_axis
    rw [show Rs.loopFuel = 999999 + 1 from rfl, e]; rfl

end ProjModel.M8Chain

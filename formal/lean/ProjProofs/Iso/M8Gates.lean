import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # When the compound and vertical builders apply, and what they link -/

namespace ProjModel.M8Gates

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.compound

variable {α : Type} [Num α]

/-- `compound_point_motion` applies to two compound CRS at two different epochs; otherwise there is no candidate, and no error. -/
theorem m8_compound_point_motion (f : factory.CoordinateOperationFactory) (s t : Crs α) (e : factory.Epochs α)
    (x : factory.CoordinateOperationContext α)
    (h : (∀ k, s ≠ .Compound k) ∨ (∀ k, t ≠ .Compound k) ∨ e.differing = none) : compound_point_motion f s t e x = .ok #[] := by
  unfold compound_point_motion
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold compound_point_motion.once
  cases s with
  | Compound a =>
    cases t with
    | Compound b =>
      rcases h with h | h | h
      · exact absurd rfl (h a)
      · exact absurd rfl (h b)
      · simp only [h]; rfl
    | _ => rfl
  | _ => rfl

/-- `geog_to_compound` applies to a geographic source and a compound target only. -/
theorem m8_geog_to_compound (f : factory.CoordinateOperationFactory) (s t : Crs α) (e : factory.Epochs α)
    (x : factory.CoordinateOperationContext α) (h : (∀ k, t ≠ .Compound k) ∨ factory.geographic_of s = none) :
    geog_to_compound f s t e x = .ok #[] := by
  unfold geog_to_compound
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold geog_to_compound.once
  rw [ite_eq_left]
  · rfl
  · rcases h with h | h
    · left
      cases t <;> first | exact Bool.false_ne_true | exact absurd rfl (h _)
    · right; rw [h]; rfl

/-- `vertical_pivot` looks for a common vertical CRS between two vertical CRS only, and never inside its own search. -/
theorem m8_vertical_pivot (f : factory.CoordinateOperationFactory) (s t : Crs α) (x : factory.CoordinateOperationContext α)
    (h : (∀ v, s ≠ .Vertical v) ∨ (∀ v, t ≠ .Vertical v) ∨ x.has_guard (factory.GUARD_VERTICAL_PIVOT (α := α)) = true) :
    vertical_pivot f s t x = .ok #[] := by
  unfold vertical_pivot
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold vertical_pivot.once
  cases s with
  | Vertical a =>
    cases t with
    | Vertical b =>
      rcases h with h | h | h
      · exact absurd rfl (h a)
      · exact absurd rfl (h b)
      · simp only [h, ite_true]; rfl
    | _ => rfl
  | _ => rfl

/-- The special case of NAD83(CSRS)v7 needs a geographic source and the two epochs. -/
theorem m8_nad83_hack (f : factory.CoordinateOperationFactory) (s t h v : Crs α) (g : GeographicCRS α) (e : factory.Epochs α)
    (x : factory.CoordinateOperationContext α)
    (k : factory.geographic_of h = none ∨ e.source = none ∨ e.target = none) :
    nad83_csrs_v7_epoch_hack f s t h v g e x = .ok none := by
  unfold nad83_csrs_v7_epoch_hack
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold nad83_csrs_v7_epoch_hack.once
  cases hg : factory.geographic_of h with
  | none => rfl
  | some a =>
    rcases k with k | k | k
    · rw [hg] at k; cases k
    · simp only [k]; rfl
    · simp only [k]; cases e.source <;> rfl

/-- `spherical_planetocentric_operations` applies to a spherical planetocentric source only. -/
theorem m8_spherical (f : factory.CoordinateOperationFactory) (s t : Crs α) (x : factory.CoordinateOperationContext α)
    (h : ∀ g, s ≠ .Geodetic (.Spherical g)) : geodetic_ops.spherical_planetocentric_operations f s t x = .ok #[] := by
  unfold geodetic_ops.spherical_planetocentric_operations
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold geodetic_ops.spherical_planetocentric_operations.once
  cases s with
  | Geodetic g =>
    cases g with
    | Spherical k => exact absurd rfl (h k)
    | _ => rfl
  | _ => rfl

/-- `vertical_geog_fallback` applies to a vertical CRS and a geographic one, in either order. -/
theorem m8_vertical_geog_fallback (f : factory.CoordinateOperationFactory) (s t : Crs α) (x : factory.CoordinateOperationContext α)
    (h : (∀ v, s ≠ .Vertical v) ∧ (∀ v, t ≠ .Vertical v)) : vertical_geog_fallback f s t x = .ok #[] := by
  unfold vertical_geog_fallback
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold vertical_geog_fallback.once
  cases s <;> first | exact absurd rfl (h.1 _) | (cases t <;> first | exact absurd rfl (h.2 _) | rfl)

/-- Between two vertical CRS: a conversion on the same datum, else a transformation; between any other CRS, nothing. -/
theorem m8_vertical_to_vertical (s t : Crs α) (db : factory.DatabaseContext α) (o : CoordinateOperation α)
    (h : vertical_to_vertical s t db = some o) :
    ∃ a b, s = .Vertical a ∧ t = .Vertical b
      ∧ (a.same_datum b db = true → ∃ c, o = .Conversion c ∧ c.source = some s ∧ c.target = some t)
      ∧ (a.same_datum b db = false → ∃ c, o = .Transformation c) := by
  unfold vertical_to_vertical at h
  cases s with
  | Vertical a =>
    cases t with
    | Vertical b =>
      refine ⟨a, b, rfl, rfl, ?_, ?_⟩
      · intro k
        simp only [k, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨z, -, h⟩ := h
        rw [ite_eq_right (by simp)] at h
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨c, -, h⟩ := h
        cases h
        exact ⟨_, rfl, rfl, rfl⟩
      · intro k
        simp only [k, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨z, -, h⟩ := h
        rw [ite_eq_left (by simp)] at h
        generalize Except.toOption _ = c at h
        cases c with
        | none => cases h
        | some c => cases h; exact ⟨_, rfl⟩
    | _ => cases h
  | _ => cases h

end ProjModel.M8Gates

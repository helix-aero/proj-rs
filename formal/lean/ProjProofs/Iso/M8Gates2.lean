import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # Compound CRS and geographic CRS: which pairs give candidates -/

namespace ProjModel.M8Gates2

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.compound

variable {α : Type} [Num α]

/-- `compound_to_compound` applies to two compound CRS with the same number of components. -/
theorem m8_compound_to_compound (f : factory.CoordinateOperationFactory) (s t : Crs α) (e : factory.Epochs α)
    (x : factory.CoordinateOperationContext α)
    (h : ∀ a b, s = .Compound a → t = .Compound b → a.components.size ≠ b.components.size) :
    compound_to_compound f s t e x = .ok #[] := by
  unfold compound_to_compound
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold compound_to_compound.once
  cases s with
  | Compound a =>
    cases t with
    | Compound b =>
      have k := h a b rfl rfl
      have k' : (CompoundCRS.components' a).isEmpty = true
          ∨ Int.ofNat (CompoundCRS.components' a).size ≠ Int.ofNat (CompoundCRS.components' b).size :=
        Or.inr (fun g => k (Int.ofNat.inj g))
      exact ite_eq_left k'
    | _ => rfl
  | _ => rfl

/-- `compound_to_geog3d` and `bound_compound_to_geog3d` apply to a compound source of two components and a geographic target. -/
theorem m8_compound_to_geog3d (f : factory.CoordinateOperationFactory) (s t : Crs α) (e : factory.Epochs α)
    (x : factory.CoordinateOperationContext α)
    (h : (∀ a, s = .Compound a → a.components.size ≠ 2) ∨ factory.geographic_of t = none) :
    compound_to_geog3d f s t e x = .ok #[] ∧ bound_compound_to_geog3d f s t x = .ok #[] := by
  unfold compound_to_geog3d bound_compound_to_geog3d
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold compound_to_geog3d.once bound_compound_to_geog3d.once
  cases s with
  | Compound a =>
    rcases h with h | h
    · have k : ¬ (CompoundCRS.components' a).size = 2 := h a rfl
      simp only [k, not_false_eq_true, ite_true]
      cases factory.geographic_of t <;> exact ⟨rfl, rfl⟩
    · simp only [h]
      refine ⟨rfl, ?_⟩
      split <;> rfl
  | _ => exact ⟨rfl, rfl⟩

/-- `bound_horizontal_and_vertical_to_other_datum` leaves the pair to the others unless the source is compound. -/
theorem m8_bound_both (f : factory.CoordinateOperationFactory) (s t : Crs α) (x : factory.CoordinateOperationContext α)
    (h : ∀ a, s = .Compound a → a.components.size ≠ 2) : bound_horizontal_and_vertical_to_other_datum f s t x = .ok none := by
  unfold bound_horizontal_and_vertical_to_other_datum
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold bound_horizontal_and_vertical_to_other_datum.once
  cases s with
  | Compound a =>
    have k : ¬ (CompoundCRS.components' a).size = 2 := h a rfl
    simp only [k, false_and, not_false_eq_true, ite_true]
    rfl
  | _ => rfl

/-- The search by another geographic CRS needs a geographic CRS; the search by another vertical CRS needs a vertical CRS. -/
theorem m8_geog_to_vertical (f : factory.CoordinateOperationFactory) (g v : Crs α) (x : factory.CoordinateOperationContext α)
    (e : factory.SortExtents α) :
    (factory.geographic_of g = none → geog_to_vertical_alternative f g v x e = .ok #[])
      ∧ ((∀ w, v ≠ .Vertical w) → geog_to_vertical_intermediate f g v x = .ok #[])
      ∧ (∀ w, v = .Vertical w → w.datum = none → geog_to_vertical_intermediate f g v x = .ok #[]) := by
  unfold geog_to_vertical_alternative geog_to_vertical_intermediate
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  refine ⟨?_, ?_, ?_⟩
  · intro h
    unfold geog_to_vertical_alternative.once
    simp only [h]; rfl
  · intro h
    unfold geog_to_vertical_intermediate.once
    cases v <;> first | rfl | exact absurd rfl (h _)
  · rintro w rfl h
    unfold geog_to_vertical_intermediate.once
    simp only [VerticalCRS.datum', h]; rfl

/-- `geoid_vertical`: a vertical CRS on one side, a geographic CRS on the other; otherwise no candidate. -/
theorem m8_geoid_vertical (s t : Crs α) (x : factory.CoordinateOperationContext α)
    (h : ((∀ v, s ≠ .Vertical v) ∧ ∀ v, t ≠ .Vertical v) ∨ (factory.geographic_of s = none ∧ factory.geographic_of t = none)) :
    geoid_vertical s t x = .ok #[] := by
  unfold geoid_vertical
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold geoid_vertical.once
  rcases h with h | ⟨h, k⟩
  · cases s <;> first | exact absurd rfl (h.1 _) | (cases t <;> first | exact absurd rfl (h.2 _) | rfl)
  · cases s with
    | Vertical v => simp only [k]; rfl
    | _ => cases t <;> simp only [h] <;> rfl

/-- A conversion has no interpolation CRS. -/
theorem m8_interpolation (c : Conversion α) (db : Option (factory.DatabaseContext α)) :
    interpolation_geographic (.Conversion c) db = none ∧ interpolation_geographic_2d (.Conversion c) = none := by
  constructor
  · unfold interpolation_geographic
    generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
    rfl
  · have e (n : ℕ) : interpolation_geographic_2d.once (Gen.crs.ignf_definition.deep (α := α) (n + 1)) (.Conversion c) = none := rfl
    unfold interpolation_geographic_2d
    rw [show Rs.loopFuel = 999999 + 1 from rfl, e]

/-- Between two geographic CRS whose prime meridians give no offset, there is no candidate, and no error. -/
theorem m8_geographic_to_geographic (s t : Crs α) (a b : GeographicCRS α) (u : geodetic_ops.BallparkRule)
    (h : geodetic_ops.prime_meridian_offset s t = none) : geodetic_ops.geographic_to_geographic s t a b u = .ok #[] := by
  unfold geodetic_ops.geographic_to_geographic
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold geodetic_ops.geographic_to_geographic.once
  simp only [h]; rfl

/-- `proj_based_horiz_vertical`: the operation goes from the source to the target asked for; a null horizontal step is left out
of its name. -/
theorem m8_proj_based_horiz_vertical (s t : Crs α) (h v o : CoordinateOperation α) (g : GeographicCRS α)
    (k : proj_based_horiz_vertical s t h v g = some o) :
    ∃ c, o = .Concatenated c ∧ c.source = some s ∧ c.target = some t
      ∧ c.identified.name = (if is_null_offset h = true then v.name else h.name ++ " + " ++ v.name) := by
  have e (n : ℕ) (o : CoordinateOperation α)
      (k : proj_based_horiz_vertical.once (Gen.crs.ignf_definition.deep (α := α) (n + 1)) s t h v g = some o) :
      ∃ c, o = .Concatenated c ∧ c.source = some s ∧ c.target = some t
        ∧ c.identified.name = (if is_null_offset h = true then v.name else h.name ++ " + " ++ v.name) := by
    unfold proj_based_horiz_vertical.once at k
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨q, hq, k⟩ := k
    change proj_based_operation.once (Gen.crs.ignf_definition.deep (α := α) n) _ _ _ _ _ _ = some q at hq
    unfold proj_based_operation.once at hq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hq
    obtain ⟨_, -, hq⟩ := hq
    cases hq
    cases k
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    change (if is_null_offset h = true then _ else _ : String × Array (CoordinateOperation α)).1 = _
    split <;> rfl
  unfold proj_based_horiz_vertical at k
  rw [show Rs.loopFuel = 999999 + 1 from rfl] at k
  exact e _ o k

end ProjModel.M8Gates2

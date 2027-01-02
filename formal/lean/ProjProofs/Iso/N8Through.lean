import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.coordinate_metadata.s16

/-! # Derived and engineering CRS, coordinate epochs: where each operation comes from

`r` stands for the functions these ones call back: the statements hold whatever they answer, so at every depth of the recursion. -/

set_option linter.unusedSectionVars false

namespace ProjModel.N8Through

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

/-- Every operation of `derived_to`: the inverse of the conversion alone when the base is the target; otherwise this inverse,
then one of the operations from the base to the target. -/
theorem n8_derived_to (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : factory.CoordinateOperationFactory) (c : Conversion α)
    (base target : Crs α) (e : factory.Epochs α) (x : factory.CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (h : derived.derived_to.once r f c base target e x = .ok l) :
    (base.is_equivalent_to target = true ∧ l = #[.Conversion c.inverse]) ∨
      (base.is_equivalent_to target = false ∧
        ∃ found, (r ()).part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs f base e target x = .ok found ∧
          ∀ o ∈ l, ∃ second ∈ (r ()).part1.iso19111_factory_append_vertical_ballpark found base target x,
            (r ()).part0.iso19111_compound_compute_metadata #[.Conversion c.inverse, second] x = some o) := by
  unfold derived.derived_to.once at h
  simp only [] at h
  split at h
  · next g => cases h; exact Or.inl ⟨g, rfl⟩
  next g =>
  obtain ⟨found, h1, h⟩ := LotC.bind_eq_ok h
  refine Or.inr ⟨by simpa using g, found, h1, ?_⟩
  obtain ⟨m, h2, h⟩ := LotC.bind_eq_ok h
  cases h
  refine LotC.array_inv_e _ _ _ _ (fun _ m => ∀ o ∈ m, ∃ second ∈ (r ()).part1.iso19111_factory_append_vertical_ballpark found base target x,
    (r ()).part0.iso19111_compound_compute_metadata #[.Conversion c.inverse, second] x = some o) _ (by simp) (fun _ h => h) ?_ h2
  intro i hi s t hs ht
  split at ht
  · next o ho =>
    cases ht
    intro o' h'
    rcases Array.mem_push.1 h' with h' | rfl
    · exact hs _ h'
    · exact ⟨_, Array.getElem_mem hi, ho⟩
  · cases ht; exact hs

/-- `derived_candidates` leaves a pair to the others exactly when neither CRS is derived. -/
theorem n8_derived_candidates_none (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : factory.CoordinateOperationFactory)
    (s t : Crs α) (e : factory.Epochs α) (x : factory.CoordinateOperationContext α) (l : Option (Array (CoordinateOperation α)))
    (h : derived.derived_candidates.once r f s t e x = .ok l) :
    l = none ↔ derived.is_derived s = false ∧ derived.is_derived t = false := by
  unfold derived.derived_candidates.once at h
  unfold derived.is_derived
  cases hs : derived.derived_parts s with
  | some p =>
    obtain ⟨c, b⟩ := p
    rw [hs] at h
    obtain ⟨m, h1, h⟩ := LotC.bind_eq_ok h
    cases h
    cases hq : (r ()).part0.iso19111_derived_derived_to f c b t e x <;> rw [hq] at h1 <;> cases h1
    simp
  | none =>
    rw [hs] at h
    simp only [LotC.except_pure] at h
    split at h
    · next g => cases h; simpa using g
    · next g =>
      obtain ⟨m, _, h⟩ := LotC.bind_eq_ok h
      cases h
      simp only [Option.isNone_iff_eq_none] at g
      simp [g]

/-- When only the target is derived, every operation of `derived_candidates` is the inverse of one found from the target to the
source with the epochs exchanged. -/
theorem n8_derived_candidates_reverse (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : factory.CoordinateOperationFactory)
    (s t : Crs α) (e : factory.Epochs α) (x : factory.CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (hs : derived.is_derived s = false) (h : derived.derived_candidates.once r f s t e x = .ok (some l)) :
    ∃ m, (r ()).part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs f t e.swapped s x = .ok m
      ∧ l = m.map CoordinateOperation.inverse := by
  unfold derived.derived_candidates.once at h
  unfold derived.is_derived at hs
  rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hs
  rw [hs] at h
  simp only [LotC.except_pure] at h
  split at h
  · cases h
  · obtain ⟨m, h1, h⟩ := LotC.bind_eq_ok h
    cases h
    exact ⟨m, h1, rfl⟩

/-- The context of the calls inside: the guard on engineering CRS is on. -/
def Inner (x : factory.CoordinateOperationContext α) : factory.CoordinateOperationContext α :=
  { x with guards := Rs.bitOr x.guards (factory.GUARD_ENGINEERING_INTERMEDIATE (α := α)) }

/-- Every operation of `through_registered_crs`: a registered operation taken backwards, to a CRS that is not the target
already, then one of the operations from there to the target. -/
theorem n8_through_registered_crs (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : factory.CoordinateOperationFactory)
    (s t : Crs α) (e : factory.Epochs α) (x : factory.CoordinateOperationContext α) (z : factory.SortExtents α)
    (l : Array (CoordinateOperation α)) (h : engineering.through_registered_crs.once r f s t e x z = .ok l) :
    ∃ found, (r ()).part1.iso19111_factory_find_ops_in_registry_direct_to (Inner x) s z = .ok found ∧
      ∀ o ∈ l, ∃ g ∈ found, ∃ mid, g.inverse.target_crs = some mid ∧ mid.is_equivalent_to t = false ∧
        ∃ m, (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates_at f mid t e (Inner x) = .ok m ∧
          ∃ second ∈ m, (r ()).part0.iso19111_compound_compute_metadata #[g.inverse, second] (Inner x) = some o := by
  unfold engineering.through_registered_crs.once at h
  obtain ⟨found, h1, h⟩ := LotC.bind_eq_ok h
  refine ⟨found, h1, ?_⟩
  obtain ⟨m, h2, h⟩ := LotC.bind_eq_ok h
  cases h
  let P (l : Array (CoordinateOperation α)) : Prop := ∀ o ∈ l, ∃ g ∈ found, ∃ mid, g.inverse.target_crs = some mid ∧ mid.is_equivalent_to t = false ∧
        ∃ m, (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates_at f mid t e (Inner x) = .ok m ∧
          ∃ second ∈ m, (r ()).part0.iso19111_compound_compute_metadata #[g.inverse, second] (Inner x) = some o
  refine LotC.array_inv_e _ _ _ _ (fun _ => P) P (by simp [P]) (fun _ h => h) ?_ h2
  intro i hi s u hs hu
  simp only [] at hu
  split at hu
  · next mid hm =>
    split at hu
    · cases hu; exact hs
    · next hq =>
      obtain ⟨cands, h3, hu⟩ := LotC.bind_eq_ok hu
      obtain ⟨w, h4, hu⟩ := LotC.bind_eq_ok hu
      cases hu
      refine LotC.array_inv_e _ _ _ _ (fun _ => P) P hs (fun _ h => h) ?_ h4
      intro j hj v q hv hq'
      cases hq'
      intro o ho
      rcases Array.mem_append.1 ho with ho | ho
      · exact hv o ho
      · refine ⟨found[i], Array.getElem_mem hi, mid, hm, by simpa using hq, cands, h3, cands[j], Array.getElem_mem hj, ?_⟩
        simpa [Inner] using ho
  · cases hu; exact hs

theorem is_engineering (t : Crs α) (h : (match t with | .Engineering _ => true | _ => false) = true) : ∃ c, t = .Engineering c := by
  cases t <;> first | exact ⟨_, rfl⟩ | cases h

/-- The three answers of `engineering_operations`: nothing; the operations from the engineering source; or, for an engineering
target, those from the target to the source with the epochs exchanged, each taken backwards. -/
theorem n8_engineering_operations (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : factory.CoordinateOperationFactory)
    (s t : Crs α) (e : factory.Epochs α) (x : factory.CoordinateOperationContext α) (z : factory.SortExtents α)
    (l : Array (CoordinateOperation α)) (h : engineering.engineering_operations.once r f s t e x z = .ok l) :
    l = #[] ∨
      ((∃ c, s = .Engineering c) ∧ derived.is_derived t = false ∧
        (r ()).part0.iso19111_engineering_through_registered_crs f s t e x z = .ok l) ∨
      ((∃ c, t = .Engineering c) ∧ ∃ m,
        (r ()).part0.iso19111_engineering_through_registered_crs f t s ⟨e.target, e.source⟩ x z = .ok m ∧
          l = m.map CoordinateOperation.inverse) := by
  unfold engineering.engineering_operations.once at h
  have back : ∀ b : Bool, (b = true → ∃ c, t = .Engineering c) → (if b = true then
      ((r ()).part0.iso19111_engineering_through_registered_crs f t s ⟨e.target, e.source⟩ x z >>= fun t2 => pure (t2.map CoordinateOperation.inverse))
      else pure #[]) = .ok l → l = #[] ∨ (∃ c, t = .Engineering c) ∧ ∃ m,
        (r ()).part0.iso19111_engineering_through_registered_crs f t s ⟨e.target, e.source⟩ x z = .ok m ∧
          l = m.map CoordinateOperation.inverse := by
    intro b hb h
    rcases ite_eq_iff.1 h with ⟨g, h⟩ | ⟨g, h⟩
    · obtain ⟨m, h1, h⟩ := LotC.bind_eq_ok h
      cases h
      exact Or.inr ⟨hb g, m, h1, rfl⟩
    · cases h; exact Or.inl rfl
  rcases ite_eq_iff.1 h with ⟨g, h⟩ | ⟨g, h⟩
  · cases h; exact Or.inl rfl
  rcases ite_eq_iff.1 h with ⟨g, h⟩ | ⟨g, h⟩
  · obtain ⟨m, h1, h⟩ := LotC.bind_eq_ok h
    rcases ite_eq_iff.1 h with ⟨g3, h⟩ | ⟨g3, h⟩
    · cases h
      exact Or.inr (Or.inl ⟨is_engineering s g.1, by simpa using g.2, h1⟩)
    · exact (back _ (is_engineering t) h).imp id Or.inr
  · exact (back _ (is_engineering t) h).imp id Or.inr

/-- `CoordinateMetadata::checked` keeps the CRS and the epoch, and accepts exactly a dynamic CRS, WGS 84 being one, or a CRS
for which the database has a point motion operation. -/
theorem n8_checked (r : Unit → Gen.crs.ignf_definition.Cycle α) (c : Crs α) (e : α) (db : Option (factory.DatabaseContext α))
    (m : coordinate_metadata.CoordinateMetadata α) :
    coordinate_metadata.CoordinateMetadata.checked.once r c e db = .ok m ↔
      m = ⟨c, some e⟩ ∧ (c.is_dynamic_with crs_ops.Wgs84Dynamic.TreatAsDynamic = true ∨
        ∃ d, db = some d ∧ (r ()).part0.iso19111_coordinate_metadata_has_point_motion c d = .ok true) := by
  unfold coordinate_metadata.CoordinateMetadata.checked.once
  cases c.is_dynamic_with crs_ops.Wgs84Dynamic.TreatAsDynamic
  · cases db with
    | none => simp [LotC.except_pure, LotC.except_throw, LotC.except_bind_error]
    | some d =>
      rcases hq : (r ()).part0.iso19111_coordinate_metadata_has_point_motion c d with e | _ | _ <;>
        simp [hq, LotC.except_pure, LotC.except_throw, LotC.except_bind_ok, LotC.except_bind_error, eq_comm]
  · simp [LotC.except_pure, eq_comm]

/-- Without a database, an epoch is accepted exactly for a dynamic CRS. -/
theorem n8_checked_without_database (c : Crs α) (e : α) (m : coordinate_metadata.CoordinateMetadata α) :
    coordinate_metadata.CoordinateMetadata.checked c e none = .ok m ↔
      m = ⟨c, some e⟩ ∧ c.is_dynamic_with crs_ops.Wgs84Dynamic.TreatAsDynamic = true := by
  unfold coordinate_metadata.CoordinateMetadata.checked
  rw [n8_checked]
  simp

/-- `has_point_motion` is false for a CRS without a geodetic part, else it says whether the database gives an operation. -/
theorem n8_has_point_motion (r : Unit → Gen.crs.ignf_definition.Cycle α) (c : Crs α) (d : factory.DatabaseContext α) (b : Bool)
    (h : coordinate_metadata.has_point_motion.once r c d = .ok b) :
    b = true ↔ ∃ g l, coordinate_metadata.extract_geodetic c = some g ∧
      (r ()).part1.iso19111_factory_AuthorityFactory_get_point_motion_operations_for (factory.AuthorityFactory.create d "") g
        factory.AlternativeGridNames.Official = .ok l ∧ l ≠ #[] := by
  unfold coordinate_metadata.has_point_motion.once at h
  cases hg : coordinate_metadata.extract_geodetic c with
  | none => rw [hg] at h; cases h; simp
  | some g =>
    rw [hg] at h
    obtain ⟨l, h1, h⟩ := LotC.bind_eq_ok h
    cases h
    simp [h1]

/-- Without an epoch, a CRS is accepted exactly when it is not dynamic, WGS 84 not being one, and it is kept. -/
theorem n8_create_without_epoch (c : Crs α) (m : coordinate_metadata.CoordinateMetadata α) :
    coordinate_metadata.CoordinateMetadata.create_without_epoch c = .ok m ↔
      m = ⟨c, none⟩ ∧ c.is_dynamic_with crs_ops.Wgs84Dynamic.Static = false := by
  unfold coordinate_metadata.CoordinateMetadata.create_without_epoch
  cases c.is_dynamic_with crs_ops.Wgs84Dynamic.Static <;> simp [LotC.except_pure, LotC.except_throw, LotC.except_bind_error, eq_comm]

/-- A text that does not start with `urn:ogc:def:coordinateMetadata:` is left to the other readers; one that does is never. -/
theorem n8_coordinate_metadata_from_urn (text : String) (db : factory.DatabaseContext α) (o : Option (coordinate_metadata.CoordinateMetadata α))
    (h : coordinate_metadata.coordinate_metadata_from_urn text db = .ok o) :
    (o = none ↔ Rs.stripPrefix text (Rs.pStr "urn:ogc:def:coordinateMetadata:") = none) ∧
      ∀ rest, Rs.stripPrefix text (Rs.pStr "urn:ogc:def:coordinateMetadata:") = some rest → (Rs.split rest (Rs.pChar ':')).size = 3 := by
  unfold coordinate_metadata.coordinate_metadata_from_urn at h
  cases hp : Rs.stripPrefix text (Rs.pStr "urn:ogc:def:coordinateMetadata:") with
  | none => rw [hp] at h; cases h; simp
  | some rest =>
    rw [hp] at h
    simp only [] at h
    split at h
    · cases h
    · next g =>
      have g2 : (Rs.split rest (Rs.pChar ':')).size = 3 := by simpa [Rs.slice] using g
      refine ⟨?_, fun _ e => by cases e; exact g2⟩
      have last : ∀ q : Except FactoryError (coordinate_metadata.CoordinateMetadata α), Except.map some q = .ok o → o ≠ none := by
        rintro (e | m) hq <;> cases hq
        simp
      split at h
      · simpa using last _ h
      · obtain ⟨a, _, h⟩ := LotC.bind_eq_ok h
        simpa using last _ h

end ProjModel.N8Through

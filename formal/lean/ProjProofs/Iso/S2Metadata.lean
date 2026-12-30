import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.coordinate_metadata.s16

/-! # Coordinate epochs given to a CRS, and the first two answers of the search of operations -/

set_option linter.unusedSectionVars false

namespace ProjModel.S2Metadata

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.coordinate_metadata

variable {α : Type} [Num α]

private abbrev S2deep (α : Type) [Num α] := Gen.crs.ignf_definition.deep (α := α)

/-- The CRS has a geodetic part, and the database gives at least one point motion operation for it. -/
def S2Moves (c : Crs α) (d : factory.DatabaseContext α) : Prop :=
  ∃ g l, extract_geodetic c = some g ∧
    factory.AuthorityFactory.get_point_motion_operations_for.once (S2deep α 999997) (factory.AuthorityFactory.create d "") g
      factory.AlternativeGridNames.Official = .ok l ∧ l ≠ #[]

private theorem s2motion (n : ℕ) (c : Crs α) (d : factory.DatabaseContext α) :
    ((S2deep α (n + 2)) ()).part0.iso19111_coordinate_metadata_has_point_motion c d = match extract_geodetic c with
      | none => .ok false
      | some g => (factory.AuthorityFactory.get_point_motion_operations_for.once (S2deep α n) (factory.AuthorityFactory.create d "") g
          factory.AlternativeGridNames.Official).map (fun l => !l.isEmpty) := by
  change has_point_motion.once (S2deep α (n + 1)) c d = _
  unfold has_point_motion.once
  cases extract_geodetic c with
  | none => rfl
  | some g =>
    change (factory.AuthorityFactory.get_point_motion_operations_for.once (S2deep α n) _ g _ >>= _) = Except.map _
      (factory.AuthorityFactory.get_point_motion_operations_for.once (S2deep α n) _ g _)
    cases factory.AuthorityFactory.get_point_motion_operations_for.once (S2deep α n) (factory.AuthorityFactory.create d "") g
      factory.AlternativeGridNames.Official <;> rfl

private theorem s2checked (n : ℕ) (c : Crs α) (e : α) (db : Option (factory.DatabaseContext α)) :
    ((S2deep α (n + 1)) ()).part0.iso19111_coordinate_metadata_CoordinateMetadata_checked c e db =
      CoordinateMetadata.checked.once (S2deep α n) c e db := rfl

private theorem s2with (r : Unit → Gen.crs.ignf_definition.Cycle α) (c : Crs α) (e : α) (d : factory.DatabaseContext α) :
    CoordinateMetadata.checked.once r c e (some d) =
      if c.is_dynamic_with crs_ops.Wgs84Dynamic.TreatAsDynamic = true then .ok ⟨c, some e⟩
      else (r ()).part0.iso19111_coordinate_metadata_has_point_motion c d >>= fun b =>
        if b = true then .ok ⟨c, some e⟩ else .error (.Invalid "Coordinate epoch should not be provided for a static CRS") := by
  unfold CoordinateMetadata.checked.once
  cases c.is_dynamic_with crs_ops.Wgs84Dynamic.TreatAsDynamic with
  | true => rfl
  | false =>
    rcases hq : (r ()).part0.iso19111_coordinate_metadata_has_point_motion c d with _ | _ | _ <;>
      simp [hq, LotC.except_pure, LotC.except_throw, LotC.except_bind_ok, LotC.except_bind_error]

/-- An epoch goes with a CRS exactly when the CRS is dynamic, WGS 84 being one, or when the database has a point motion operation for its
geodetic part; the CRS and the epoch are then kept as given. A refusal is the message for a static CRS, or the error of the database. -/
theorem s2_create (c : Crs α) (e : α) (d : factory.DatabaseContext α) :
    (∀ m, CoordinateMetadata.create c e d = .ok m ↔
      m = ⟨c, some e⟩ ∧ (c.is_dynamic_with crs_ops.Wgs84Dynamic.TreatAsDynamic = true ∨ S2Moves c d)) ∧
    ∀ x, CoordinateMetadata.create c e d = .error x →
      c.is_dynamic_with crs_ops.Wgs84Dynamic.TreatAsDynamic = false ∧
        (x = .Invalid "Coordinate epoch should not be provided for a static CRS" ∨ ∃ g, extract_geodetic c = some g ∧
          factory.AuthorityFactory.get_point_motion_operations_for.once (S2deep α 999997) (factory.AuthorityFactory.create d "") g
            factory.AlternativeGridNames.Official = .error x) := by
  have h : CoordinateMetadata.create c e d = CoordinateMetadata.checked.once (S2deep α 999999) c e (some d) := s2checked 999999 c e (some d)
  rw [h, s2with]
  unfold S2Moves
  have k : ((S2deep α 999999) ()).part0.iso19111_coordinate_metadata_has_point_motion c d = _ := s2motion 999997 c d
  rw [k]
  cases c.is_dynamic_with crs_ops.Wgs84Dynamic.TreatAsDynamic with
  | true => simp [eq_comm]
  | false =>
    cases extract_geodetic c with
    | none => simp [LotC.except_bind_ok, eq_comm]
    | some g =>
      rcases hq : factory.AuthorityFactory.get_point_motion_operations_for.once (S2deep α 999997) (factory.AuthorityFactory.create d "") g
        factory.AlternativeGridNames.Official with x | l
      · simp [hq, LotC.except_bind_error, Except.map]
      · by_cases hl : l = #[]
        · simp only [hq, hl, Except.map, LotC.except_bind_ok]
          exact ⟨fun m => ⟨fun h => by simp at h, fun h => by simp [hq, hl] at h⟩, fun x h => ⟨trivial, .inl (by simpa using h.symm)⟩⟩
        · have hb : (!l.isEmpty) = true := by simpa using hl
          simp only [hq, hb, Except.map, LotC.except_bind_ok]
          exact ⟨fun m => ⟨fun h => ⟨by simpa using h.symm, .inr ⟨g, l, rfl, hq, hl⟩⟩, fun h => by simp [h.1]⟩, fun x h => by simp at h⟩

/-- Without a database the choice is the CRS alone: accepted, with the CRS and the epoch as given, exactly when it is dynamic, WGS 84 being
one, and refused with one message otherwise. -/
theorem s2_create_without_database (c : Crs α) (e : α) :
    CoordinateMetadata.create_without_database c e =
      if c.is_dynamic_with crs_ops.Wgs84Dynamic.TreatAsDynamic = true then .ok ⟨c, some e⟩
      else .error (.Invalid "Coordinate epoch should not be provided for a static CRS") := by
  have h : CoordinateMetadata.create_without_database c e = CoordinateMetadata.checked.once (S2deep α 999999) c e none := s2checked 999999 c e none
  rw [h]
  unfold CoordinateMetadata.checked.once
  cases c.is_dynamic_with crs_ops.Wgs84Dynamic.TreatAsDynamic <;> rfl

/-- What was put in is read back, by any of the three constructors; a promotion to 3D changes the CRS alone, never the epoch. -/
theorem s2_metadata_read_back (c : Crs α) (e : α) (d : factory.DatabaseContext α) (db : Option (factory.DatabaseContext α))
    (m : CoordinateMetadata α) :
    (CoordinateMetadata.create c e d = .ok m → m.crs' = c ∧ m.coordinate_epoch = some e) ∧
      (CoordinateMetadata.create_without_database c e = .ok m → m.crs' = c ∧ m.coordinate_epoch = some e) ∧
      (CoordinateMetadata.create_without_epoch c = .ok m → m.crs' = c ∧ m.coordinate_epoch = none) ∧
      (m.promote_to_3d db).crs' = m.crs'.promote_to_3d db ∧ (m.promote_to_3d db).coordinate_epoch = m.coordinate_epoch := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, rfl, rfl⟩
  · obtain ⟨rfl, -⟩ := ((s2_create c e d).1 m).1 h; exact ⟨rfl, rfl⟩
  · rw [s2_create_without_database] at h
    split at h <;> cases h; exact ⟨rfl, rfl⟩
  · unfold CoordinateMetadata.create_without_epoch at h
    split at h <;> cases h; exact ⟨rfl, rfl⟩

private theorem s2at (n : ℕ) (f : factory.CoordinateOperationFactory) (s t : Crs α) (e : factory.Epochs α) (x : factory.CoordinateOperationContext α) :
    ((Gen.crs.ignf_definition.deep (α := α) (n + 1)) ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates_at f s t e x =
      factory.CoordinateOperationFactory.create_candidates_at.once (Gen.crs.ignf_definition.deep (α := α) n) f s t e x := by
  rw [Gen.crs.ignf_definition.deep]

private theorem s2back (n : ℕ) (f : factory.CoordinateOperationFactory) (s t : Crs α) (x : factory.CoordinateOperationContext α) :
    ((Gen.crs.ignf_definition.deep (α := α) (n + 1)) ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates f s t x =
      factory.CoordinateOperationFactory.create_candidates.once (Gen.crs.ignf_definition.deep (α := α) n) f s t x := by
  rw [Gen.crs.ignf_definition.deep]

private theorem s2spherical (r : Unit → Gen.crs.ignf_definition.Cycle α) (f : factory.CoordinateOperationFactory) (s t : Crs α) (e : factory.Epochs α)
    (x : factory.CoordinateOperationContext α) (hn : projstring.operation_from_proj_extensions s t = .ok none)
    (hs : geodetic_ops.is_spherical_planetocentric s = false) (ht : geodetic_ops.is_spherical_planetocentric t = true) :
    factory.CoordinateOperationFactory.create_candidates_at.once r f s t e x =
      ((r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates f t s x).map (·.map CoordinateOperation.inverse) := by
  unfold factory.CoordinateOperationFactory.create_candidates_at.once
  rw [hn, hs, ht]
  cases (r ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates f t s x <;> rfl

private theorem s2first (f : factory.CoordinateOperationFactory) (s t : Crs α) (x : factory.CoordinateOperationContext α) :
    f.create_candidates s t x =
      factory.CoordinateOperationFactory.create_candidates_at.once (Gen.crs.ignf_definition.deep (α := α) 999999) f s t ⟨none, none⟩ x := by
  unfold factory.CoordinateOperationFactory.create_candidates factory.CoordinateOperationFactory.create_candidates.once
  rw [show Rs.loopFuel = 999999 + 1 from rfl, show (default : factory.Epochs α) = ⟨none, none⟩ from rfl]
  exact s2at 999999 f s t ⟨none, none⟩ x

/-- The candidates between two CRS are looked for without any epoch. An operation written in the PROJ extensions of the two CRS is the only
candidate, and an error in them is the answer. Without one, the candidates towards a spherical planetocentric CRS, from one that is not,
are those of the way back, each taken backwards. -/
theorem s2_create_candidates (f : factory.CoordinateOperationFactory) (s t : Crs α) (x : factory.CoordinateOperationContext α) :
    f.create_candidates s t x =
        factory.CoordinateOperationFactory.create_candidates_at.once (Gen.crs.ignf_definition.deep (α := α) 999999) f s t ⟨none, none⟩ x ∧
    (∀ e, projstring.operation_from_proj_extensions s t = .error e → f.create_candidates s t x = .error e) ∧
    (∀ o, projstring.operation_from_proj_extensions s t = .ok (some o) → f.create_candidates s t x = .ok #[o]) ∧
    (projstring.operation_from_proj_extensions s t = .ok none → geodetic_ops.is_spherical_planetocentric s = false →
      geodetic_ops.is_spherical_planetocentric t = true →
      f.create_candidates s t x = (factory.CoordinateOperationFactory.create_candidates.once (Gen.crs.ignf_definition.deep (α := α) 999998) f t s x).map
        (·.map CoordinateOperation.inverse)) := by
  rw [s2first]
  refine ⟨rfl, fun e he => ?_, fun o ho => ?_, fun hn hs ht => ?_⟩
  · unfold factory.CoordinateOperationFactory.create_candidates_at.once
    rw [he]; rfl
  · unfold factory.CoordinateOperationFactory.create_candidates_at.once
    rw [ho]; rfl
  · rw [s2spherical _ f s t _ x hn hs ht]
    have k := s2back 999998 f t s x
    rw [show 999998 + 1 = 999999 from rfl] at k
    rw [k]

end ProjModel.S2Metadata

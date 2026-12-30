import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.insert
import ProjModel.Gen.iso19111.factory.s04

/-! # `iso19111::factory` and `iso19111::insert`: end points, natures and names -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.factory.M2

open Gen.iso19111 Gen.iso19111.factory

variable {α : Type} [Num α]

/-- The end points given to an operation are the ones read from a step that holds it, whatever its kind, and the last ones
given are the ones kept. -/
theorem with_endpoints_read_back (o : model.CoordinateOperation α) (a b c d : model.Crs α) (r : Bool) :
    step_endpoints { operation := with_endpoints_of o a b, reverse := r } = (some a.share, some b.share)
      ∧ owned_endpoints { operation := with_endpoints_of o a b, reverse := r } = some (a.share, b.share)
      ∧ with_endpoints_of (with_endpoints_of o a b) c d = with_endpoints_of o c d := by
  cases o <;> exact ⟨rfl, rfl, rfl⟩

/-- Both end points are needed: with one of the two missing there is no pair. -/
theorem owned_endpoints_iff (s : model.ConcatenatedStep α) (a b : model.Crs α) :
    owned_endpoints s = some (a, b) ↔ step_endpoints s = (some a, some b) := by
  unfold owned_endpoints
  rcases h : step_endpoints s with ⟨x, y⟩
  cases x <;> cases y <;> simp

/-- A CRS that has a geographic part has a geodetic one, and this part is that geographic CRS. -/
theorem geodetic_of_geographic (c : model.Crs α) (g : model.GeographicCRS α) (h : geographic_of c = some g) :
    geodetic_of_crs c = some (.Geographic g) := by
  unfold geographic_of at h
  unfold geodetic_of_crs
  split at h
  · injection h with h; subst h; rfl
  · injection h with h; subst h; rfl
  · cases h

/-- The nature of a CRS: geographic in two dimensions exactly when it has a geographic part of two axes, geocentric exactly
when it has no geographic part. -/
theorem geodetic_nature_iff (c : model.Crs α) :
    (geodetic_nature c = .Geographic2D ↔ ∃ g, geographic_of c = some g ∧ g.coordinate_system'.axes'.size = 2)
      ∧ (geodetic_nature c = .Geocentric ↔ geographic_of c = none) := by
  unfold geodetic_nature
  cases h : geographic_of c with
  | none => simp
  | some g =>
    by_cases k : g.coordinate_system'.axes'.size = 2
    · simp [k]
    · have : ¬ (Int.ofNat g.coordinate_system'.axes'.size = 2) := by
        simp only [Int.ofNat_eq_natCast]; omega
      have t2 : ¬ ((g.coordinate_system'.axes'.size : ℤ) = 2) := by omega
      simp [k, t2]

/-- The motion of a point gets both epochs; the operation keeps its end points and its identifiers. -/
theorem point_motion_epochs (t : model.Transformation α) (a b : α) :
    (point_motion_with_epochs t a b).source_epoch = some a ∧ (point_motion_with_epochs t a b).target_epoch = some b
      ∧ (point_motion_with_epochs t a b).source = t.source ∧ (point_motion_with_epochs t a b).target = t.target
      ∧ (point_motion_with_epochs t a b).identified.identifiers = t.identified.identifiers := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A CRS without an identifier has the empty identity; the empty identity is not a missing answer. -/
theorem identity_of_spec (c : model.Crs α) :
    (c.identifiers = #[] → identity_of c = ("", "")) ∧ ∀ i, Rs.getO c.identifiers 0 = some i
      → identity_of c = (i.code_space' (α := α), i.code' (α := α)) := by
  unfold identity_of
  constructor
  · intro h; rw [h]; rfl
  · intro i h; rw [h]; rfl

/-- No operation in the list: nothing replaces nothing, and no query is made. -/
theorem superseded_by_listed_empty (db : DatabaseContext α) : superseded_by_listed db #[] = .ok #[] := by
  unfold superseded_by_listed
  simp
  rfl

/-- Two CRSs of different names are both named without a qualifier. -/
theorem operation_crs_name_distinct (kind : String) (a b : model.Crs α) (h : a.name ≠ b.name) :
    operation_crs_name kind a b = kind ++ " from " ++ a.name ++ " to " ++ b.name := by
  unfold operation_crs_name
  simp [h, Id.run]

/-- Two CRSs of the same name are told apart by their qualifiers when these differ. -/
theorem operation_crs_name_same (kind : String) (a b : model.Crs α) (h : a.name = b.name)
    (q : crs_qualifier a ≠ crs_qualifier b) : operation_crs_name kind a b
      = kind ++ " from " ++ a.name ++ crs_qualifier a ++ " to " ++ b.name ++ crs_qualifier b := by
  unfold operation_crs_name
  simp [h, q, Id.run]

/-- A CRS without an ensemble has no member. -/
theorem member_of_no_ensemble (m e : model.Crs α) (h : ensemble_of e = none) : member_of_ensemble m e = false := by
  unfold member_of_ensemble
  cases k : equiv.geodetic_frame m <;> simp [h, k, Id.run]

/-- A new context asks for nothing: any accuracy, no area, no intermediate CRS named, ballpark operations allowed. -/
theorem context_create (db : DatabaseContext α) (a : String) :
    (CoordinateOperationContext.create db a).authority = canonical_authority (α := α) a
      ∧ (CoordinateOperationContext.create db a).area_of_interest = none
      ∧ (CoordinateOperationContext.create db a).intermediates = #[]
      ∧ (CoordinateOperationContext.create db a).ballpark = .Allow
      ∧ (CoordinateOperationContext.create db a).inherited_extents = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A versioned authority that the query does not know gives nothing; an error of the query too. -/
theorem authority_and_version_spec (db : DatabaseContext α) (v : String) :
    (∀ e, db.query "SELECT auth_name, version FROM versioned_auth_name_mapping WHERE versioned_auth_name = ?" #[v] = .error e
        → db.authority_and_version v = none)
      ∧ ∀ rows, db.query "SELECT auth_name, version FROM versioned_auth_name_mapping WHERE versioned_auth_name = ?" #[v] = .ok rows
        → db.authority_and_version v = (Rs.getO rows 0).map fun row => ((Rs.idx row 0).text, (Rs.idx row 1).text) := by
  unfold DatabaseContext.authority_and_version
  constructor
  · intro e h; rw [h]; rfl
  · intro rows h; rw [h]
    simp only [Except.toOption, Option.bind_eq_bind, Option.bind_some]
    cases Rs.getO rows 0 <;> rfl

/-- NULL and a blob are read as an empty cell; an integer is read as its decimal digits, a real number as it is. -/
theorem cell_read_spec (row : Gen.outside.Row α) (i : ℤ) :
    (row.get_ref i = .ok .Null → Cell.read row i = .ok .Empty)
      ∧ (∀ n, row.get_ref i = .ok (.Integer n) → Cell.read row i = .ok (.Text (toString n)))
      ∧ (∀ v, row.get_ref i = .ok (.Real v) → Cell.read row i = .ok (.Real v))
      ∧ ∀ e, row.get_ref i = .error e → Cell.read row i = .error (.Sql (Gen.outside.SqlError.to_string (α := α) e)) := by
  unfold Cell.read
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; rw [h]; rfl
  · intro n h; rw [h]; rfl
  · intro v h; rw [h]; rfl
  · intro e h; rw [h]; rfl

end ProjModel.Gen.iso19111.factory.M2

namespace ProjModel.Gen.iso19111.insert.M2

open Gen.iso19111 Gen.iso19111.insert

variable {α : Type} [Num α]

/-- An existing object is looked for among five kinds; a CRS, a unit or an operation is refused without a query. -/
theorem same_kind_refuses (f : factory.AuthorityFactory α) (code : String) :
    (∀ c, same_kind f (.Crs c) code = .error (unsupported (α := α) "this kind of object"))
      ∧ (∀ u, same_kind f (.Unit u) code = .error (unsupported (α := α) "this kind of object"))
      ∧ ∀ o, same_kind f (.Operation o) code = .error (unsupported (α := α) "this kind of object") :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- When it answers, the object read has the kind of the object given: an ellipsoid for an ellipsoid. -/
theorem same_kind_ellipsoid (f : factory.AuthorityFactory α) (e : model.Ellipsoid α) (code : String)
    (r : factory.AuthorityObject α) (h : same_kind f (.Ellipsoid e) code = .ok r) :
    ∃ x, r = .Ellipsoid x ∧ f.create_ellipsoid code = .ok x := by
  unfold same_kind at h
  obtain ⟨x, hx, h⟩ := LotC.bind_eq_ok h
  cases h
  exact ⟨x, rfl, hx⟩

/-- Two systems are the same only when they have the same type. -/
theorem same_system_type (a b : model.CoordinateSystem α) (h : same_system a b = true) :
    model.CoordinateSystem.wkt2_type a = model.CoordinateSystem.wkt2_type b := by
  unfold same_system at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

end ProjModel.Gen.iso19111.insert.M2

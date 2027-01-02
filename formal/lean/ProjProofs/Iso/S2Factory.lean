import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s05
import ProjModel.Gen.iso19111.factory.s06
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the handles on the database, the context of a search, and the small questions it asks -/

set_option linter.unusedSectionVars false

namespace ProjModel.S2Factory

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

variable {α : Type} [Num α]

/-! ## The handles -/

/-- A factory is made of the database and the authority it was given, which are read back; nothing else is in it. -/
theorem s2_authority_factory (db : DatabaseContext α) (authority : String) (f : AuthorityFactory α) :
    (AuthorityFactory.create db authority).authority' = authority ∧ (AuthorityFactory.create db authority).database_context = db ∧
      AuthorityFactory.create f.database_context f.authority' = f := ⟨rfl, rfl, rfl⟩

/-- A context made from a connection owns it and shares none. No search runs on it: its cache is empty, answers nothing and gives no ticket to
store anything. No insertion of objects is open, and the tables are read the way that was asked: by their own name, or in the database
attached as `db_0`. -/
theorem s2_from_connection (conn : Gen.outside.Connection α) (attachment : Attachment) (sql : String) (params : Array String) (key : String × String) :
    let db := DatabaseContext.from_connection conn attachment
    db.conn.own = some conn ∧ db.conn.shared = none ∧ db.attachment = attachment ∧ db.insert_session_flag = false ∧
      (db.conn.search.state'.crs = #[] ∧ db.conn.search.state'.rows = #[] ∧ db.conn.search.state'.row_bytes = 0) ∧
      db.conn.search.rows sql params = none ∧ db.conn.search.crs key = none ∧ db.conn.search.ticket = ⟨none⟩ ∧
      (Attachment.main_schema (α := α) attachment = "" ↔ attachment = .Direct) ∧
      (Attachment.main_schema (α := α) attachment = "db_0." ↔ attachment = .Auxiliary) := by
  refine ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · cases attachment <;> simp [Attachment.main_schema]
  · cases attachment <;> simp [Attachment.main_schema]

/-- The state behind the lock of the cache is the one it was made with. -/
theorem s2_cache_state (searching generation hits : ℤ) (state : search_cache.State α) :
    (search_cache.SearchCache.mk searching generation state hits).state' = state := rfl

/-- A search of operations is the outermost one of its thread exactly when no CRS is registered yet; a call that only looks things up never
is. Both keep the database they were given. -/
theorem s2_search_scope (db : DatabaseContext α) :
    (SearchScope.begin db).db = db ∧ ((SearchScope.begin db).outermost = true ↔ shared.is_registered (α := α) = false) ∧
      SearchScope.lookups db = ⟨db, false⟩ := by
  refine ⟨rfl, ?_, rfl⟩
  show (!shared.is_registered (α := α)) = true ↔ _
  simp

/-- Two errors of the database with two texts of their own stay two errors, kept as errors of SQL. -/
theorem s2_db_error (e : Gen.outside.SqlError) (a b : String) :
    db_error (α := α) e = .Sql (e.to_string (α := α)) ∧ (db_error (α := α) (.Other a) = db_error (α := α) (.Other b) ↔ a = b) :=
  ⟨rfl, ⟨fun h => by injection h, fun h => by rw [h]⟩⟩

/-- A question on a context is asked to the connection that the lock gives: when this one refuses, the context refuses with its text as an error of
SQL; when it has no row, the context has none. -/
theorem s2_lock (db : DatabaseContext α) (sql : String) (params : Array String) :
    (∀ e, db.lock.ask sql (params.map fun x => .Text (Rs.bytes x)) = .error e → db.query sql params = .error (db_error (α := α) e)) ∧
      (db.lock.ask sql (params.map fun x => .Text (Rs.bytes x)) = .ok #[] → db.query sql params = .ok #[]) := by
  constructor
  · intro e h
    have q : Gen.outside.Statement.query (α := α) ⟨db.lock, sql⟩ (params.map fun x => .Text (Rs.bytes x)) = .error e := by
      unfold Gen.outside.Statement.query; dsimp only; rw [h]; rfl
    unfold DatabaseContext.query
    change (Except.mapError _ (Gen.outside.Statement.query (α := α) ⟨db.lock, sql⟩ (params.map fun x => .Text (Rs.bytes x))) >>= _) = _
    rw [q]; rfl
  · intro h
    have q : Gen.outside.Statement.query (α := α) ⟨db.lock, sql⟩ (params.map fun x => .Text (Rs.bytes x)) = .ok ⟨#[]⟩ := by
      unfold Gen.outside.Statement.query; dsimp only; rw [h]; rfl
    unfold DatabaseContext.query
    change (Except.mapError _ (Gen.outside.Statement.query (α := α) ⟨db.lock, sql⟩ (params.map fun x => .Text (Rs.bytes x))) >>= _) = _
    rw [q]
    simp only [Except.mapError, LotC.except_bind_ok, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
    rw [show (Rs.loopFuel - 0 + 1 - 1) / 1 = 999999 + 1 from rfl, List.range'_succ, List.forIn_cons]
    rfl

/-- The stripped image of the registry is known by one question to the database, on the schema of the main one: whether it holds the view
`conversion`. Yes exactly when the first cell of the first row is not the text 0; no without a row; a refused question is a refusal. -/
theorem s2_is_stripped (db : DatabaseContext α) :
    let answer := db.query ("SELECT count(*) FROM " ++ Attachment.main_schema (α := α) db.attachment ++
      "sqlite_master WHERE type = 'view' AND name = 'conversion'") #[]
    (∀ e, db.is_stripped_embedded_image = .error e ↔ answer = .error e) ∧
      (db.is_stripped_embedded_image = .ok true ↔ ∃ rows row, answer = .ok rows ∧ rows[0]? = some row ∧ (Rs.idx row 0).text ≠ "0") ∧
      (db.is_stripped_embedded_image = .ok false ↔ ∃ rows, answer = .ok rows ∧ ∀ row, rows[0]? = some row → (Rs.idx row 0).text = "0") := by
  intro answer
  have h : db.is_stripped_embedded_image = answer >>= fun rows =>
      .ok ((Option.map (fun row => decide ((Rs.idx row 0).text ≠ "0")) rows[0]?).getD false) := rfl
  rw [h]
  cases answer with
  | error e => simp [LotC.except_bind_error]
  | ok rows =>
    rw [LotC.except_bind_ok]
    cases h0 : rows[0]? <;> simp [h0]

/-! ## The context of a search -/

/-- What a context was made with is read back; a new one names the grids as PROJ does and has no guard. A setting changes its own field and
no other, and the context changed is the one given back. -/
theorem s2_context (db : DatabaseContext α) (authority : String) (c : CoordinateOperationContext α) (area : Option (ObjectDomain α))
    (codes : Array (String × String)) (guard : ℤ) :
    (CoordinateOperationContext.create db authority).database = db ∧
      (CoordinateOperationContext.create db authority).alternative_grid_names = .Proj ∧
      (CoordinateOperationContext.create db authority).has_guard guard = false ∧
      ({ c with db := db }).database = db ∧ (∀ names, ({ c with grid_names := names }).alternative_grid_names = names) ∧
      c.set_area_of_interest area = ({ c with area_of_interest := area }, { c with area_of_interest := area }) ∧
      c.set_intermediate_crs codes = ({ c with intermediates := codes }, { c with intermediates := codes }) := by
  refine ⟨rfl, rfl, ?_, rfl, fun _ => rfl, rfl, rfl⟩
  simp [CoordinateOperationContext.has_guard, CoordinateOperationContext.create, Rs.bitAnd]

/-- A guard added is seen, and what is seen of any other question does not change when the two have no bit in common. -/
theorem s2_guard_added (c : CoordinateOperationContext α) (g h : ℤ) :
    ({ c with guards := Rs.bitOr c.guards g }).has_guard h = (c.has_guard h || decide (Rs.bitAnd g h ≠ 0)) := by
  simp only [CoordinateOperationContext.has_guard, Rs.bitAnd, Rs.bitOr, Int.ofNat_eq_natCast, Int.toNat_natCast]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.or_eq_true, ne_eq, Int.natCast_eq_zero]
  rw [Nat.and_or_distrib_right, Nat.or_eq_zero_iff]
  tauto

/-- The guards of the program that are set on a context. -/
def S2Guards (α : Type) [Num α] : List ℤ :=
  [GUARD_VERTICAL_INTERMEDIATE (α := α), GUARD_ALTERNATIVE_GEOG (α := α), GUARD_DATUM_INTERMEDIATE (α := α), GUARD_DATUM_PIVOT (α := α),
    GUARD_VERTICAL_PIVOT (α := α), GUARD_GEOG_ALTERNATIVE (α := α), GUARD_SKIP_HORIZONTAL (α := α), GUARD_ENGINEERING_INTERMEDIATE (α := α)]

/-- Setting one of the eight guards of the program, on any context, makes it seen and changes none of the seven others. -/
theorem s2_guards_apart (c : CoordinateOperationContext α) (g h : ℤ) (hg : g ∈ S2Guards α) (hh : h ∈ S2Guards α) :
    ({ c with guards := Rs.bitOr c.guards g }).has_guard h = if g = h then true else c.has_guard h := by
  have apart : ∀ a ∈ ([1, 2, 4, 8, 16, 32, 64, 128] : List ℤ), ∀ b ∈ ([1, 2, 4, 8, 16, 32, 64, 128] : List ℤ),
      Rs.bitAnd a b ≠ 0 ↔ a = b := by decide
  rw [s2_guard_added]
  by_cases e : g = h
  · simp [e, (apart h hh h hh).2 rfl]
  · have n : Rs.bitAnd g h = 0 := by simpa [e] using apart g hg h hh
    simp [e, n]

/-- The factory of operations has nothing in it: any two are the same one. -/
theorem s2_operation_factory (f : CoordinateOperationFactory) : f = CoordinateOperationFactory.create (α := α) := by cases f; rfl

/-! ## The names and the identifiers a search looks at -/

/-- The five kinds of object found by their name give the name and the identifiers kept in them, the same as when the object is held as a
result of a search on all kinds. -/
theorem s2_named (f : GeodeticReferenceFrame α) (g : GeodeticCRS α) (p : ProjectedCRS α) (v : VerticalCRS α) (c : CompoundCRS α) :
    (f.NamedAuthorityObject_name = f.identified.name ∧ f.NamedAuthorityObject_name = (AuthorityObject.Datum (.Geodetic f)).name ∧
      f.NamedAuthorityObject_identifiers = f.identified.identifiers ∧
      f.NamedAuthorityObject_identifiers = (AuthorityObject.Datum (.Geodetic f)).identifiers) ∧
    (g.NamedAuthorityObject_name = (AuthorityObject.Crs (.Geodetic g)).name ∧
      g.NamedAuthorityObject_identifiers = (AuthorityObject.Crs (.Geodetic g)).identifiers ∧
      ∀ i : Identified α, (with_identified g i).NamedAuthorityObject_name = i.name ∧
        (with_identified g i).NamedAuthorityObject_identifiers = i.identifiers) ∧
    (p.NamedAuthorityObject_name = p.identified.name ∧ p.NamedAuthorityObject_name = (AuthorityObject.Crs (.Projected p)).name ∧
      p.NamedAuthorityObject_identifiers = p.identified.identifiers ∧
      p.NamedAuthorityObject_identifiers = (AuthorityObject.Crs (.Projected p)).identifiers) ∧
    (v.NamedAuthorityObject_name = v.identified.name ∧ v.NamedAuthorityObject_name = (AuthorityObject.Crs (.Vertical v)).name ∧
      v.NamedAuthorityObject_identifiers = v.identified.identifiers ∧
      v.NamedAuthorityObject_identifiers = (AuthorityObject.Crs (.Vertical v)).identifiers) ∧
    (c.NamedAuthorityObject_name = c.identified.name ∧ c.NamedAuthorityObject_name = (AuthorityObject.Crs (.Compound c)).name ∧
      c.NamedAuthorityObject_identifiers = c.identified.identifiers ∧
      c.NamedAuthorityObject_identifiers = (AuthorityObject.Crs (.Compound c)).identifiers) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, fun i => ?_⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  cases g <;> exact ⟨rfl, rfl⟩

/-- The name of a result of a search is the name kept in the object, whatever its kind; an area of use and a unit have none here. -/
theorem s2_object_name (e : Ellipsoid α) (f : GeodeticReferenceFrame α) (v : VerticalReferenceFrame α) (n : EngineeringDatum α)
    (d : DatumEnsemble α) (c : Crs α) (m : PrimeMeridian α) (o : CoordinateOperation α) (x : ObjectDomain α) (u : UnitOfMeasure α) :
    (AuthorityObject.Ellipsoid e).name = e.name ∧ (AuthorityObject.Datum (.Geodetic f)).name = f.name ∧
      (AuthorityObject.Datum (.Vertical v)).name = v.name ∧ (AuthorityObject.Datum (.Engineering n)).name = n.name ∧
      (AuthorityObject.DatumEnsemble d).name = d.name ∧ (AuthorityObject.Crs c).name = c.name ∧ (AuthorityObject.PrimeMeridian m).name = m.name ∧
      (AuthorityObject.Operation o).name = o.name ∧ (AuthorityObject.Extent x).name = "" ∧ (AuthorityObject.Unit u).name = "" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A reference frame is known by the authority and the code of its first identifier, whatever the others are; it is unknown exactly when it
has none. -/
theorem s2_frame_identity (f : GeodeticReferenceFrame α) :
    (frame_identity f = none ↔ f.identified.identifiers = #[]) ∧
      ∀ authority code, frame_identity f = some (authority, code) ↔
        ∃ i, f.identified.identifiers[0]? = some i ∧ i.code_space = authority ∧ i.code = code := by
  have h : frame_identity f = f.identified.identifiers[0]?.map fun i => (i.code_space, i.code) := rfl
  rw [h]
  constructor
  · simp
  · intro a c
    simp [Option.map_eq_some_iff, Prod.ext_iff]

/-- A step can only be the projection of its source run backwards exactly when it is a conversion equivalent to the one that defines the
projected CRS it starts from, this one being the source itself or the first part of a compound source. -/
theorem s2_undoes_projection (step : CoordinateOperation α) (source : Crs α) :
    undoes_projection step source = true ↔ ∃ conversion projected, step = .Conversion conversion ∧
      conversion.is_equivalent_to projected.conversion = true ∧
      (source = .Projected projected ∨ ∃ c : CompoundCRS α, source = .Compound c ∧ c.components[0]? = some (.Projected projected)) := by
  cases step with
  | Transformation o => simp [undoes_projection]
  | Concatenated o => simp [undoes_projection]
  | Conversion o =>
    cases source with
    | Projected p =>
      show (if o.is_equivalent_to p.conversion = true then true else false) = true ↔ _
      simp
    | Compound c =>
      unfold undoes_projection
      show (match (CoordinateOperation.Conversion o, c.components[0]?) with
        | (CoordinateOperation.Conversion conversion, some (Crs.Projected projected)) =>
          (if conversion.is_equivalent_to projected.conversion = true then true else false)
        | _ => false) = true ↔ _
      rcases hx : c.components[0]? with _ | x
      · simp [hx]
      · cases x <;> simp [hx]
    | _ => simp [undoes_projection]

/-- The other methods with two ESRI names: the oblique Mercators are told apart by the angle of the rectified grid, a polar stereographic B by the sign
of its standard parallel, and an equal area cylinder is the one of Behrmann when its parallel is within 1e-10 degree of 30. -/
theorem s2_esri_method_pairs (c : Conversion α) (name : String) (code : ℤ) (row : esri_parammap.EsriMethod)
    (hr : esri_parammap.first_mapping (α := α) name code = some row) :
    (row.epsg_code = 9812 → esri_method c name code =
      if esri_parammap.rectified_angle_is_azimuth c = true then
        some ⟨"Hotine_Oblique_Mercator_Azimuth_Natural_Origin", esri_parammap.PARAMS_HOTINE_OBLIQUE_MERCATOR_AZIMUTH_NATURAL_ORIGIN (α := α)⟩
      else some ⟨"Rectified_Skew_Orthomorphic_Natural_Origin", esri_parammap.PARAMS_RECTIFIED_SKEW_ORTHOMORPHIC_NATURAL_ORIGIN (α := α)⟩) ∧
    (row.epsg_code = 9815 → esri_method c name code =
      if esri_parammap.rectified_angle_is_azimuth c = true then
        some ⟨"Hotine_Oblique_Mercator_Azimuth_Center", esri_parammap.PARAMS_HOTINE_OBLIQUE_MERCATOR_AZIMUTH_CENTER (α := α)⟩
      else some ⟨"Rectified_Skew_Orthomorphic_Center", esri_parammap.PARAMS_RECTIFIED_SKEW_ORTHOMORPHIC_CENTER (α := α)⟩) ∧
    (row.epsg_code = 9829 → esri_method c name code =
      if esri_parammap.si_value c 8832 > (0.0 : α) then some ⟨"Stereographic_North_Pole", row.params⟩
      else some ⟨"Stereographic_South_Pole", row.params⟩) ∧
    (row.epsg_code = 9834 ∨ row.epsg_code = 9835 → esri_method c name code =
      if Num.abs (esri_parammap.numeric c 8823 (UnitOfMeasure.degree (α := α)) - (30.0 : α)) < (1.0e-10 : α) then some ⟨"Behrmann", row.params⟩
      else some ⟨"Cylindrical_Equal_Area", row.params⟩) := by
  unfold esri_method esri_parammap.esri_method
  rw [hr]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases k : esri_parammap.rectified_angle_is_azimuth c = true <;> simp [h, k]
  · by_cases k : esri_parammap.rectified_angle_is_azimuth c = true <;> simp [h, k]
  · by_cases k : esri_parammap.si_value c 8832 > (0.0 : α) <;> simp [h, k]
  · by_cases k : Num.abs (esri_parammap.numeric c 8823 (UnitOfMeasure.degree (α := α)) - (30.0 : α)) < (1.0e-10 : α) <;>
      rcases h with h | h <;> simp [h, k]

/-- The ESRI name of a method when the CRS it leads to is not told. There is one exactly when a row of the table answers to the method.
Then the choices that need the name of that CRS are never taken: an equidistant cylindrical is never Plate Carree, a transverse Mercator is Gauss
Kruger only by the name of the conversion, a polar stereographic A is never the one of UPS; and a method with one ESRI name has that of
its row, with its parameters. -/
theorem s2_esri_method (c : Conversion α) (name : String) (code : ℤ) :
    (esri_method c name code = none ↔ esri_parammap.first_mapping (α := α) name code = none) ∧
      ∀ row, esri_parammap.first_mapping (α := α) name code = some row →
        (row.epsg_code = 1028 ∨ row.epsg_code = 1029 →
          esri_method c name code = some ⟨"Equidistant_Cylindrical", esri_parammap.PARAMS_EQUIDISTANT_CYLINDRICAL (α := α)⟩) ∧
        (row.epsg_code = 9807 → esri_method c name code =
          if esri_parammap.contains_ci (α := α) c.name "Gauss Kruger" = true then some ⟨"Gauss_Kruger", esri_parammap.PARAMS_GAUSS_KRUGER (α := α)⟩
          else some ⟨"Transverse_Mercator", esri_parammap.PARAMS_TRANSVERSE_MERCATOR (α := α)⟩) ∧
        (row.epsg_code = 9810 → esri_method c name code = some ⟨"Stereographic", row.params⟩) ∧
        (row.epsg_code ∉ [1028, 1029, 9807, 9812, 9815, 9810, 9829, 9834, 9835] → esri_method c name code = some ⟨row.esri_name, row.params⟩) := by
  unfold esri_method esri_parammap.esri_method
  cases esri_parammap.first_mapping (α := α) name code with
  | none => simp
  | some row =>
    refine ⟨by simp, fun r hr => ?_⟩
    cases hr
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases h with h | h <;> simp [h]
    · by_cases k : esri_parammap.contains_ci (α := α) c.name "Gauss Kruger" = true <;> simp [h, k]
    · simp [h]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h
      show some _ = some _
      congr 1
      split
      all_goals first | (exfalso; first | exact g1 ‹_› | exact g2 ‹_› | exact g3 ‹_› | exact g4 ‹_› | exact g5 ‹_› | exact g6 ‹_› | exact g7 ‹_› | exact g8 ‹_› | exact g9 ‹_›) | rfl

private theorem s2each {ε σ β : Type} (g : σ → β → σ) (a : Array β) (w : σ) :
    (forIn a w fun x s => (Except.ok (ForInStep.yield (g s x)) : Except ε _)) = .ok (a.foldl g w) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  induction a.toList generalizing w with
  | nil => rfl
  | cons x l ih => rw [List.forIn_cons]; exact ih _

/-- The PROJ text of an operation without a database: refused exactly when its steps are, for the same reason. Towards a CRS that is not
geographic, and with no step that swaps axes backwards, the steps are written as they are; otherwise they go one by one, in their order, through the
writer of pipelines, on one line. -/
theorem s2_operation_proj_string (f : CoordinateOperationFactory) (s t : Crs α) :
    (∀ e, f.create_operation_proj_string s t = .error e ↔ projstring.projection_steps s t = .error e) ∧
      ∀ steps, projstring.projection_steps s t = .ok steps → f.create_operation_proj_string s t = .ok
        (if (projstring.geographic_of t).isSome = true ∨ (steps.any fun step => Rs.startsWith step (Rs.pStr "+inv +proj=axisswap")) = true then
          (steps.foldl (fun (w : pipeline.PipelineFormatter) step => w.ingest_proj_string (α := α) step) default).finish (α := α) .Single
        else projstring.pipeline (α := α) steps) := by
  unfold CoordinateOperationFactory.create_operation_proj_string projstring.operation_proj_string
  cases projstring.projection_steps s t with
  | error e => simp [LotC.except_bind_error]
  | ok steps =>
    simp only [LotC.except_bind_ok]
    constructor
    · intro e
      split <;> simp [LotC.except_pure, LotC.except_bind_ok, s2each]
    · intro l h
      cases h
      split <;> simp [LotC.except_pure, LotC.except_bind_ok, s2each]

end ProjModel.S2Factory

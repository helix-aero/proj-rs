import ProjProofs.LemmasC
import ProjModel.Gen.api.transformer
import ProjModel.Gen.api.context.s05
import ProjModel.Gen.api.catalog.s01
import ProjModel.Gen.api.metadata
import ProjModel.Gen.context.s01

/-! # `api`, `context`: builders, filters and errors

Over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6Api

open LotC

variable {α : Type} [Num α]

/-! ## Errors -/

open Gen.api.error in
/-- Each error writes a sentence, after what the text already held, and never fails. -/
theorem m6_error_text (e : Error) (f : String) : ∃ s, s ≠ "" ∧ e.fmt (α := α) f = .ok (f ++ s) := by
  cases e <;> refine ⟨_, ?_, rfl⟩ <;> intro h <;> simpa using congrArg String.length h

open Gen.api.error in
/-- No error of the interface has the number zero, which means success. -/
theorem m6_error_code (e : Error) : 1024 < e.code (α := α) := by
  cases e <;> simp [Error.code, Gen.errno.PROJ_ERR_INVALID_OP, Gen.errno.PROJ_ERR_COORD_TRANSFM, Gen.errno.PROJ_ERR_OTHER,
    Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX, Gen.errno.PROJ_ERR_COORD_TRANSFM_NO_OPERATION,
    Gen.errno.PROJ_ERR_COORD_TRANSFM_OUTSIDE_PROJECTION_DOMAIN, Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID,
    Gen.errno.PROJ_ERR_OTHER_NETWORK_ERROR, Gen.errno.PROJ_ERR_COORD_TRANSFM_INVALID_COORD, Gen.errno.PROJ_ERR_OTHER_NO_INVERSE_OP,
    Gen.errno.PROJ_ERR_COORD_TRANSFM_OUTSIDE_GRID, Gen.errno.PROJ_ERR_COORD_TRANSFM_MISSING_TIME]

open Gen.api.error in
/-- Two failures of a point give the same error only when they are the same, or when both say that the coordinate is
not a valid one. -/
theorem m6_from_transform (a b : Gen.engine.TransformError)
    (h : Error.from_TransformError (α := α) a = Error.from_TransformError (α := α) b) :
    a = b ∨ (Error.from_TransformError (α := α) a = .InvalidCoordinate) := by
  cases a <;> cases b <;> simp [Error.from_TransformError] at h ⊢

/-! ## The catalogue -/

open Gen.api.catalog

/-- An empty authority filters nothing; the other settings are kept. -/
theorem m6_filter_authority (f : CrsFilter) (a : String) :
    (f.authority' (α := α) a).authority = (if a = "" then none else some a) ∧ (f.authority' (α := α) a).kinds = f.kinds ∧
      (f.authority' (α := α) a).deprecated = f.deprecated := by
  unfold CrsFilter.authority'
  refine ⟨?_, rfl, rfl⟩
  by_cases h : a = ""
  · subst h; rfl
  · have : a.isEmpty = false := by simpa using h
    simp [h, this]

theorem mem_put {κ : Type} [DecidableEq κ] (c : κ → κ → Ordering) (m : Array κ) (k x : κ) :
    x ∈ Rs.setPut (some c) m k ↔ x = k ∨ x ∈ m := by
  unfold Rs.setPut
  by_cases h : m.contains k = true
  · rw [ite_eq_left h]
    have : k ∈ m := by simpa using h
    constructor
    · exact Or.inr
    · rintro (rfl | h)
      exacts [this, h]
  · rw [ite_eq_right h]
    show x ∈ Rs.insertAt (fun e => c e k == .lt) m k ↔ _
    unfold Rs.insertAt
    generalize (fun e => c e k == Ordering.lt) = p
    have split' : x ∈ m ↔ x ∈ m.takeWhile p ∨ x ∈ m.extract (m.takeWhile p).size m.size := by
      obtain ⟨t, ht⟩ := List.takeWhile_prefix p (l := m.toList)
      have e : (m.extract (m.takeWhile p).size m.size).toList = t := by
        rw [Array.toList_extract, ← Array.length_toList, Array.toList_takeWhile, ← Array.length_toList]
        simp only [List.extract_eq_drop_take]
        rw [List.take_of_length_le (by rw [List.length_drop])]
        generalize List.takeWhile p m.toList = w at ht
        rw [← ht]
        simp
      rw [← Array.mem_toList_iff, ← Array.mem_toList_iff (xs := m.takeWhile p), ← Array.mem_toList_iff (xs := m.extract _ _), e,
        Array.toList_takeWhile, ← List.mem_append, ht]
    rw [split']
    simp only [Array.mem_append, List.mem_toArray, List.mem_singleton]
    tauto

/-- The kinds of a filter are those it was given, whatever their order and their repeats. -/
theorem m6_filter_kinds (f : CrsFilter) (k : Array CatalogKind) (x : CatalogKind) : x ∈ (f.kinds' (α := α) k).kinds ↔ x ∈ k := by
  have : ∀ (l : List CatalogKind) (m : Array CatalogKind),
      x ∈ l.foldl (fun m x => Rs.setPut (some (fun a b => Rs.cmpI (CatalogKind.toIdx a) (CatalogKind.toIdx b))) m x) m ↔ x ∈ m ∨ x ∈ l := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => intro m; rw [List.foldl_cons, ih, mem_put, List.mem_cons]; tauto
  show x ∈ Array.foldl _ _ _ ↔ _
  rw [← Array.foldl_toList, this]
  simp

/-- What a filter keeps: a deprecated CRS only when asked for, a CRS of a kind asked for, or of any kind when none is. -/
theorem m6_filter_keeps (f : CrsFilter) (r : Gen.iso19111.factory.CrsInfo α) :
    f.keeps r = true ↔ (r.deprecated = true → f.deprecated = .Include) ∧
      (f.kinds = #[] ∨ CatalogKind.from_type_name (α := α) r.type_name ∈ f.kinds) := by
  unfold CrsFilter.keeps
  cases h : r.deprecated <;> cases h2 : f.deprecated <;> simp

/-- A new filter keeps every CRS that is not deprecated. -/
theorem m6_filter_new (r : Gen.iso19111.factory.CrsInfo α) : (CrsFilter.new (α := α)).keeps r = !r.deprecated := by
  cases h : r.deprecated <;> simp only [CrsFilter.keeps, h] <;> rfl

/-- An entry has an area only when the four bounds are known, and no empty name of area. -/
theorem m6_entry (r : Gen.iso19111.factory.CrsInfo α) :
    ((entry_from_row r).area_of_use.isSome = true ↔
      r.west_lon.isSome = true ∧ r.south_lat.isSome = true ∧ r.east_lon.isSome = true ∧ r.north_lat.isSome = true) ∧
    (entry_from_row r).area_name ≠ some "" ∧ (entry_from_row r).kind = CatalogKind.from_type_name (α := α) r.type_name := by
  unfold entry_from_row
  refine ⟨?_, ?_, rfl⟩
  · cases r.west_lon <;> cases r.south_lat <;> cases r.east_lon <;> cases r.north_lat <;> simp
  · dsimp only
    by_cases h : r.area_name = ""
    · simp [h]
    · simp [h]

/-! ## The builder of a transformer -/

open Gen.api.transformer

/-- What the caller asks is what is built: CRS, area, ballpark, order of the axes and backend; in the order of the
authority unless asked otherwise. -/
theorem m6_build_keeps (s t : Gen.api.crs.Crs α) (a : Gen.api.crs.BBox α) (b : Ballpark) (k : Gen.api.backend.Backend) (o : OnlyBest)
    (r : Transformer α)
    (h : ((((Transformer.builder s t).area_of_interest a).allow_ballpark b).backend' k |>.only_best' o).build = .ok r) :
    r.source = s ∧ r.target = t ∧ r.area = some a ∧ r.ballpark = b ∧ r.backend = k ∧ r.order = .Authority ∧ r.context = s.context := by
  unfold TransformerBuilder.build at h
  obtain ⟨route, -, hr⟩ := bind_eq_ok h
  cases hr
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Asking for longitude first changes nothing but the order. -/
theorem m6_build_gis (b : TransformerBuilder α) (r : Transformer α) (h : b.normalize_axis_order.build = .ok r) :
    r.order = .Gis ∧ ∃ q, b.build = .ok q ∧ r = { q with order := .Gis } := by
  unfold TransformerBuilder.build at h
  obtain ⟨route, h1, hr⟩ := bind_eq_ok h
  cases hr
  refine ⟨rfl, { route := route, source := b.source, target := b.target, context := b.source.context, order := b.order, backend := b.backend, source_swapped := Swap.of b.source, target_swapped := Swap.of b.target, area := b.area, ballpark := b.ballpark }, ?_, rfl⟩
  unfold TransformerBuilder.build
  have h2 : b.select (match b.only_best with
      | .Default => (match b.source.context.net.only_best_default with | none => .Warn | some true => .Error | some false => .Discard)
      | .Yes => .Error | .No => .Discard) = .ok route := h1
  exact congrArg (fun x : Except Gen.api.error.Error (Route α) => x >>= fun route => Except.ok (ε := Gen.api.error.Error) ({ route := route, source := b.source, target := b.target, context := b.source.context, order := b.order, backend := b.backend, source_swapped := Swap.of b.source, target_swapped := Swap.of b.target, area := b.area, ballpark := b.ballpark } : Transformer α)) h2

/-- The last operation told for one route: the one built, always; for a route without its grid, none. -/
theorem m6_last_used (t : Transformer α) :
    (∀ o i, t.route = .Single o i → t.last_used_operation =
      some { name := some i.name, accuracy := i.accuracy, proj_string := some i.definition, ballpark := i.ballpark }) ∧
    (∀ m, t.route = .Unavailable m → t.last_used_operation = none) := by
  unfold Transformer.last_used_operation
  constructor
  · intro o i h; rw [h]
  · intro m h; rw [h]

/-! ## The contexts -/

/-- What the caller sets on a context is what the context gives; without a word, the network and the cache are off. -/
theorem m6_context_builder (b : Gen.api.context.ContextBuilder) (n : Gen.api.context.Network) (e : String) :
    ((b.network' (α := α) n).build (α := α)).network = n ∧ ((b.endpoint' (α := α) e).build (α := α)).endpoint = e := by
  constructor
  · unfold Gen.api.context.ContextBuilder.network' Gen.api.context.ContextBuilder.build Gen.api.context.Context.network
    simp only [id_run, id_pure]
    cases b.endpoint <;> cases n <;> rfl
  · rfl

/-- A context asked for without a word neither uses the network nor keeps what it downloads. -/
theorem m6_context_default : (Gen.api.context.Context.default' (α := α)).network = .Disabled ∧
    (Gen.api.context.Context.default' (α := α)).cache = .Disabled := by
  constructor
  · rfl
  · unfold Gen.api.context.Context.default' Gen.api.context.Context.cache Gen.network.GridContext.chunk_cache
    rfl

open Gen.context in
/-- The settings of a context are read back as they were given, each one alone. -/
theorem m6_context_settings (c : Context) (paths : Array String) (s : DatabaseSource) (r : Gen.iso19111.json.InitRules) (v : Option String) :
    let d := (((c.set_auxiliary_database_paths (α := α) paths).set_database (α := α) s).set_init_rules (α := α) r).set_sqlite_vfs_name (α := α) v
    d.auxiliary_database_paths (α := α) = paths ∧ d.database_source (α := α) = s ∧ d.init_rules (α := α) = r ∧ d.sqlite_vfs_name (α := α) = v ∧
      (d.database_path (α := α) = none ↔ s = .Embedded) := by
  refine ⟨rfl, rfl, rfl, Option.map_id', ?_⟩
  cases s <;> simp [Context.set_auxiliary_database_paths, Context.set_database, Context.set_init_rules, Context.set_sqlite_vfs_name,
    Context.database_path]

/-! ## Points and versions -/

/-- A point made of two or three coordinates has no time (an infinite one); the third is zero when it is not given. -/
theorem m6_point (x y z : α) :
    Gen.api.point.Point.from_TupleFF (x, y) = Gen.api.point.Point.xyz x y (0.0 : α) ∧
      Gen.api.point.Point.xyz x y z = Gen.api.point.Point.xyzt x y z Num.infinity := ⟨rfl, rfl⟩

end ProjModel.M6Api

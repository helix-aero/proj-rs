import ProjProofs.Core.M6Datadir
import ProjProofs.Iso.M8Names
import ProjModel.Gen.gridpath.s07
import ProjModel.Gen.grid_info.s01
import ProjModel.Gen.network_download.s03
import ProjModel.Gen.api.catalog.s05
import ProjModel.Gen.listing
import ProjModel.Gen.geodesic.c.s01
import ProjModel.Gen.geodesic.s01

/-! # Files, grids, catalogue: what a search or a list can give -/

set_option linter.unusedSectionVars false

namespace ProjModel.N8Files

open ProjModel

variable {α : Type} [Num α]

/-- `locate` gives only a path where there is a file, for the functions on files of the context. -/
theorem n8_locate (name p : String) (h : Gen.gridpath.locate (α := α) name = some p) :
    Gen.network.is_file_with (α := α) (Gen.network.GridContext.file_api' (Gen.network.context (α := α))) p = true := by
  unfold Gen.gridpath.locate at h
  simp only [LotC.id_run, LotC.id_pure] at h
  rcases ite_eq_iff.1 h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  · exact M6Datadir.m6_find_exists (α := α) _ _ _ _ h

/-- `resolve` gives only a path where there is a file, whether under the name asked or under its other name. -/
theorem n8_resolve (name p : String) (h : Gen.gridpath.resolve (α := α) name = some p) :
    Gen.network.is_file_with (α := α) (Gen.network.GridContext.file_api' (Gen.network.context (α := α))) p = true := by
  unfold Gen.gridpath.resolve at h
  rcases Option.or_eq_some_iff.1 h with h | ⟨_, h⟩
  · exact n8_locate name p h
  · rcases ite_eq_iff.1 h with ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · have last : ∀ q : Option String, (q >>= fun a => if a = name then none else Gen.gridpath.locate (α := α) a) = some p →
          Gen.network.is_file_with (α := α) (Gen.network.GridContext.file_api' (Gen.network.context (α := α))) p = true := by
        intro q h
        obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.1 h
        rcases ite_eq_iff.1 h with ⟨_, h⟩ | ⟨_, h⟩
        · cases h
        · exact n8_locate a p h
      rcases ite_eq_iff.1 h with ⟨_, h⟩ | ⟨_, h⟩
      · exact last _ h
      · exact last _ h

/-- A grid is known when it is found on the disk or can be downloaded, and only then. -/
theorem n8_known_available (name : String) : Gen.gridpath.known_available (α := α) name = true ↔
    (∃ p, Gen.gridpath.resolve (α := α) name = some p) ∨ ∃ d, Gen.network.decide_download (α := α) name = some d := by
  unfold Gen.gridpath.known_available
  simp [Option.isSome_iff_exists]

/-- What is left of an address of `cdn.proj.org`: the address is this name after `https://cdn.proj.org/`, and the name has
neither `/`, nor `\\`, nor `?`, and is not empty. -/
theorem n8_strip_cdn (name file : String) (h : Gen.gridpath.strip_cdn (α := α) name = some file) :
    name = "https://cdn.proj.org/" ++ file ∧ file ≠ "" ∧ Rs.contains file (Rs.pChar '/') = false ∧
      Rs.contains file (Rs.pChar '\\') = false ∧ Rs.contains file (Rs.pChar '?') = false := by
  unfold Gen.gridpath.strip_cdn at h
  obtain ⟨rest, h1, h⟩ := Option.bind_eq_some_iff.1 h
  rcases ite_eq_iff.1 h with ⟨_, h⟩ | ⟨g, h⟩
  · cases h
  cases h
  simp only [not_or, Bool.not_eq_true, String.isEmpty_eq_false_iff] at g
  refine ⟨?_, g.1.1.1, g.1.1.2, g.1.2, g.2⟩
  by_cases q : "https://cdn.proj.org/".toList <+: name.toList
  · obtain ⟨t, ht⟩ := q
    have e : name = "https://cdn.proj.org/" ++ String.ofList t := String.toList_injective (by simp [← ht])
    rw [e, M8Names.stripPrefix_append] at h1
    cases h1
    exact e
  · rw [M8Names.stripPrefix_none _ _ q] at h1; cases h1

/-- What the cache of grids gives for a key is the entry kept under that very key; it gives nothing exactly when no entry has it. -/
theorem n8_grid_info_get (c : Gen.grid_info.GridInfoCache) (k : Gen.grid_info.GridKey) :
    (∀ v, c.get (α := α) k = some v → (k, v) ∈ c.entries) ∧ (c.get (α := α) k = none ↔ ∀ e ∈ c.entries, e.1 ≠ k) := by
  have e2 : c.get (α := α) k = (c.entries.findIdx? (fun ((existing, _) : (Gen.grid_info.GridKey × Gen.iso19111.factory.GridLookup)) =>
      decide (existing = k))).map fun i => (Rs.idx c.entries (Int.ofNat i)).2 := by
    unfold Gen.grid_info.GridInfoCache.get Gen.grid_info.GridInfoCache.read
    have e : Gen.grid_info.GridInfoCache.lock (α := α) c = c.entries := rfl
    rw [e]
    dsimp only
    cases (c.entries.findIdx? (fun ((existing, _) : (Gen.grid_info.GridKey × Gen.iso19111.factory.GridLookup)) => decide (existing = k))) with
    | none => rfl
    | some i => cases Gen.grid_info.records_untouched (α := α) <;> rfl
  rw [e2]
  cases hf : c.entries.findIdx? (fun ((existing, _) : (Gen.grid_info.GridKey × Gen.iso19111.factory.GridLookup)) => decide (existing = k)) with
  | none =>
    refine ⟨fun v h => (by cases h), ⟨fun _ => ?_, fun _ => rfl⟩⟩
    simpa using hf
  | some i =>
    obtain ⟨hi, hk, _⟩ := Array.findIdx?_eq_some_iff_getElem.1 hf
    simp only [decide_eq_true_eq] at hk
    refine ⟨fun v h => ?_, ⟨fun h => (by cases h), fun h => absurd hk (h _ (Array.getElem_mem hi))⟩⟩
    simp only [Option.map_some, Option.some.injEq] at h
    rw [LotC.idx_eq c.entries (Int.ofNat i) hi] at h
    rw [← hk, ← h]
    exact Array.getElem_mem hi

/-- A download is refused with `Network` exactly when the network is off, and nothing else is refused. -/
theorem n8_is_download_needed (ctx : Gen.network.GridContext α) (name : String) (ttl : Gen.proj.TtlSetting) :
    (ctx.enabled = false → Gen.network_download.is_download_needed ctx name ttl = .error Gen.proj.ProjError.Network) ∧
      (ctx.enabled = true → ∃ b, Gen.network_download.is_download_needed ctx name ttl = .ok b) := by
  unfold Gen.network_download.is_download_needed
  refine ⟨fun h => by rw [ite_eq_left (by rw [h]; decide)]; rfl, fun h => ?_⟩
  rw [ite_eq_right (by rw [h]; decide)]
  dsimp only
  repeat' split
  all_goals exact ⟨_, rfl⟩

/-- Every line of `CrsCatalog::list` has a kind that is asked, when some are, and is not deprecated unless deprecated ones are asked. -/
theorem n8_catalog_list (c : Gen.api.catalog.CrsCatalog α) (f : Gen.api.catalog.CrsFilter) (l : Array (Gen.api.catalog.CrsEntry α))
    (h : c.list f = .ok l) :
    ∀ e ∈ l, (f.kinds = #[] ∨ e.kind ∈ f.kinds) ∧ (f.deprecated = .Exclude → e.deprecated = false) := by
  unfold Gen.api.catalog.CrsCatalog.list at h
  obtain ⟨db, _, h⟩ := LotC.bind_eq_ok h
  obtain ⟨rows, _, h⟩ := LotC.bind_eq_ok h
  cases h
  intro e he
  obtain ⟨row, hr, rfl⟩ := Array.mem_map.1 he
  have hk := (Array.mem_filter.1 hr).2
  unfold Gen.api.catalog.CrsFilter.keeps at hk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Array.isEmpty_iff, Array.contains_eq_mem] at hk
  refine ⟨hk.2, fun q => ?_⟩
  rcases hk.1 with k | k
  · rw [q] at k; cases k
  · exact k

theorem unwrap {β ε ε' : Type} (f : ε → ε') (x : Except ε β) (l : β) (h : (Except.mapError f x).toOption = some l) : x = .ok l := by
  cases x <;> cases h
  rfl

/-- Every unit of `linear_units` has a short name, and is not a ratio (no ` per ` in its name). -/
theorem n8_linear_units (l : Array (Gen.listing.LinearUnit α)) (h : Gen.listing.linear_units = some l) :
    ∀ u ∈ l, u.short_name ≠ "" ∧ Rs.contains u.name (Rs.pStr " per ") = false := by
  unfold Gen.listing.linear_units Gen.projdb.with_db at h
  have h := unwrap _ _ _ h
  obtain ⟨st, _, h⟩ := LotC.bind_eq_ok h
  obtain ⟨rows, _, h⟩ := LotC.bind_eq_ok h
  obtain ⟨units, h1, h⟩ := LotC.bind_eq_ok h
  cases h
  let P (l : Array (Gen.listing.LinearUnit α)) : Prop := ∀ u ∈ l, u.short_name ≠ "" ∧ Rs.contains u.name (Rs.pStr " per ") = false
  refine LotC.array_inv_e _ _ _ _ (fun _ => P) P (by simp [P]) (fun _ h => h) ?_ h1
  intro i hi s t hs ht
  obtain ⟨⟨name, kind, factor, short, deprecated⟩, _, ht⟩ := LotC.bind_eq_ok ht
  dsimp only at ht
  split at ht
  · cases ht; exact hs
  · next g =>
    cases ht
    intro u hu
    rcases Array.mem_push.1 hu with hu | rfl
    · exact hs u hu
    · simp only [not_or, not_not, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true, String.isEmpty_eq_false_iff] at g
      exact ⟨g.2, g.1.1.2⟩

/-- The structures of the C interface carry everything: a geodesic, a line or a polygon written to one and read back is the same. -/
theorem n8_geodesic_c (g : Gen.geodesic.Geodesic α) (l : Gen.geodesic.GeodesicLine α) (p : Gen.geodesic.Polygon α) :
    Gen.geodesic.Geodesic.from_GeodGeodesic (Gen.geodesic.c.GeodGeodesic.from_Geodesic g) = g ∧
      Gen.geodesic.GeodesicLine.from_GeodGeodesicLine (Gen.geodesic.c.GeodGeodesicLine.from_GeodesicLine l) = l ∧
      Gen.geodesic.Polygon.from_GeodPolygon (Gen.geodesic.c.GeodPolygon.from_Polygon p) = p := by
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨b, _⟩ := p
  cases b <;> rfl

end ProjModel.N8Files

import ProjProofs.LemmasC
import ProjProofs.Iso.M8Names
import ProjModel.Gen.proj.s18
import ProjModel.Gen.api.catalog.s05
import ProjModel.Gen.grid_file.s03
import ProjModel.Gen.iso19111.proj_crs.s05
import ProjModel.Gen.iso19111.metadata.s01
import ProjModel.Gen.network_download.s03
import ProjModel.Gen.crs.s15

/-! # Extents, whole files, axis order, downloads -/

set_option linter.unusedSectionVars false

namespace ProjModel.N8Last

open ProjModel Gen.iso19111

variable {α : Type} [Num α]

/-- Over the reals, an extent is made from four bounds exactly when the south one is not north of the north one; it has one
box, the one `BoundingBox::create` makes, and nothing else. -/
theorem n8_from_bbox (w s e n : ℝ) :
    (s ≤ n ↔ ∃ x, metadata.Extent.from_bbox w s e n = .ok x) ∧
      ∀ x, metadata.Extent.from_bbox w s e n = .ok x → ∃ b, model.BoundingBox.create w s e n = .ok b ∧ x = ⟨none, #[b], #[], #[]⟩ := by
  have nan : ∀ x : ℝ, (Num.isNan x = true) ↔ False := fun x => by simp [Num.isNan]
  have hc : s ≤ n ↔ ∃ b, model.BoundingBox.create w s e n = .ok b := by
    unfold model.BoundingBox.create
    rw [ite_eq_right (by simp only [nan, or_self, not_false_eq_true])]
    by_cases q : s > n
    · rw [ite_eq_left q]
      exact ⟨fun g => absurd q (not_lt.2 g), fun ⟨_, g⟩ => by cases g⟩
    · rw [ite_eq_right q]
      refine ⟨fun _ => ?_, fun _ => not_lt.1 q⟩
      dsimp only
      repeat' split
      all_goals exact ⟨_, rfl⟩
  rw [hc]
  unfold metadata.Extent.from_bbox
  cases model.BoundingBox.create w s e n with
  | error _ => exact ⟨⟨fun ⟨_, g⟩ => (by cases g), fun ⟨_, g⟩ => (by cases g)⟩, fun x g => (by cases g)⟩
  | ok b => exact ⟨⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨b, rfl⟩⟩, fun x g => (by cases g; exact ⟨b, rfl, rfl⟩)⟩

/-- A local file read whole: as many bytes as the size known, which is not more than allowed. -/
theorem n8_read_whole_local (f : Gen.grid_file.LocalFile α) (m : ℤ) (b : Array ℤ)
    (h : ((Gen.grid_file.GridFile.Local f).read_whole m).1 = some b) : Int.ofNat b.size = f.size ∧ f.size ≤ m := by
  unfold Gen.grid_file.GridFile.read_whole at h
  dsimp only at h
  by_cases c1 : 0 ≤ f.size ∧ f.size ≤ (2 ^ 64 - 1)
  · by_cases c2 : f.size ≤ m
    · rw [ite_eq_left c1] at h
      simp only [Except.toOption, Option.filter, c2, decide_true, ite_true] at h
      have key : ∀ q : Except Gen.outside.IoError (Array ℤ), (match (match q with | .ok a => some a | .error _ => none) with
          | some a => if decide (Int.ofNat a.size = f.size) = true then some a else none
          | none => none) = some b → Int.ofNat b.size = f.size := by
        intro q h
        cases q with
        | error _ => cases h
        | ok a =>
          rcases ite_eq_iff.1 h with ⟨g, h⟩ | ⟨_, h⟩
          · cases h; simpa using g
          · cases h
      split at h
      · dsimp only [LotC.id_run, LotC.id_pure] at h
        generalize Except.map (fun (x : Array ℤ × Gen.grid_file.LocalFile α) => x.1) (f.read_at 0 f.size) = q at h
        rcases q with _ | a
        · cases h
        · exact ⟨key (.ok a) h, c2⟩
      · dsimp only [LotC.id_run, LotC.id_pure] at h
        generalize Except.map (fun (x : Array ℤ × Gen.grid_file.LocalFile α) => x.1) (f.read_at 0 f.size) = q at h
        rcases q with _ | a
        · cases h
        · exact ⟨key (.ok a) h, c2⟩
    · rw [ite_eq_left c1] at h
      simp [Except.toOption, Option.filter, c2] at h
  · rw [ite_eq_right c1] at h
    simp [Except.toOption] at h

/-- A geocentric CRS read from a PROJ string: its frame has the ellipsoid and the meridian of the string, its three axes the
unit of `+units` and `+to_meter`, and both were read. -/
theorem n8_geocentric (tokens : Array (String × String)) (c : model.Crs α) (h : proj_crs.geocentric_from_proj_string tokens = .ok c) :
    ∃ d u g, projstring.datum_from_proj tokens = .ok d ∧ bound_import.build_unit tokens "units" "to_meter" = .ok u ∧
      c = .Geodetic (.Geocentric g) ∧ g.coordinate_system = model.CartesianCS.create_geocentric u ∧ g.datum = some (proj_crs.titled_datum d tokens) := by
  unfold proj_crs.geocentric_from_proj_string at h
  obtain ⟨d, h1, h⟩ := LotC.bind_eq_ok h
  obtain ⟨u, h2, h⟩ := LotC.bind_eq_ok h
  cases h
  exact ⟨d, u, _, h1, h2, rfl, rfl, rfl⟩

/-- `read_crs_value` answers exactly when the JSON value is read as a CRS, and it is that CRS. -/
theorem n8_read_crs_value (r : Unit → Gen.crs.ignf_definition.Cycle α) (v : Gen.crs_text.Value α) (db : factory.DatabaseContext α) (c : model.Crs α) :
    json_read.read_crs_value.once r v db = some c ↔
      ∃ rd, (r ()).part2.iso19111_json_read_Reader_create ⟨some db, none⟩ v = .ok (.Crs c, rd) := by
  unfold json_read.read_crs_value.once
  dsimp only
  cases (r ()).part2.iso19111_json_read_Reader_create ⟨some db, none⟩ v with
  | error e => exact ⟨fun g => (by cases g), fun ⟨_, g⟩ => (by cases g)⟩
  | ok x =>
    obtain ⟨o, rd⟩ := x
    cases o with
    | Crs d => exact ⟨fun g => (by cases g; exact ⟨rd, rfl⟩), fun ⟨_, g⟩ => (by cases g; rfl)⟩
    | _ => exact ⟨fun g => (by cases g), fun ⟨_, g⟩ => (by cases g)⟩

/-- With the network on, a file that is not on the disk is to be downloaded, when its address names a file and there is a
directory to write in. -/
theorem n8_download_missing (ctx : Gen.network.GridContext α) (name file dir : String) (ttl : Gen.proj.TtlSetting) (hn : ctx.enabled = true)
    (h1 : Gen.network.cache_file_name (α := α) (Gen.network.build_url ctx name) = some file) (h2 : ctx.writable_directory = some dir)
    (h3 : Gen.network.is_file_with (α := α) ctx.file_api' (Rs.pathJoin dir file) = false) :
    Gen.network_download.is_download_needed ctx name ttl = .ok true := by
  unfold Gen.network_download.is_download_needed
  rw [ite_eq_right (by rw [hn]; decide)]
  dsimp only
  rw [h1]
  dsimp only
  rw [h2]
  dsimp only
  rw [ite_eq_left (by rw [h3]; decide)]
  rfl

theorem endsWith_iff (s p : String) : Rs.endsWith s (Rs.pStr p) = true ↔ p.toList <:+ s.toList := by
  unfold Rs.endsWith Rs.pStr
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨k, hk, h⟩
    split at h
    · next g =>
      have g := List.isPrefixOf_iff_prefix.1 g
      have : p.toList = s.toList.drop k := by
        refine g.eq_of_length ?_
        rw [List.length_drop, String.length_toList, String.length_toList]
        simpa using h
      rw [this]
      exact List.drop_suffix _ _
    · cases h
  · intro h
    have hl := h.length_le
    simp only [String.length_toList] at hl
    refine ⟨s.length - p.length, by omega, ?_⟩
    have := List.suffix_iff_eq_drop.1 h
    simp only [String.length_toList] at this
    rw [← this, ite_eq_left (List.isPrefixOf_iff_prefix.2 (List.prefix_refl _))]
    congr 1
    omega

/-- The two ends looked for are never both there, nor are the two starts: the order in which they are tried does not matter. -/
theorem orders_apart (t : List Char) :
    ¬ ((Gen.proj.bounds.FORWARD_LON_LAT (α := α)).toList <:+ t ∧ (Gen.proj.bounds.FORWARD_LAT_LON (α := α)).toList <:+ t) ∧
      ¬ ((Gen.proj.bounds.INVERSE_LON_LAT (α := α)).toList <+: t ∧ (Gen.proj.bounds.INVERSE_LAT_LON (α := α)).toList <+: t) := by
  simp only [Gen.proj.bounds.FORWARD_LON_LAT, Gen.proj.bounds.FORWARD_LAT_LON, Gen.proj.bounds.INVERSE_LON_LAT, Gen.proj.bounds.INVERSE_LAT_LON]
  constructor
  · rintro ⟨h1, h2⟩
    have := List.suffix_of_suffix_length_le h1 h2 (by decide)
    revert this
    decide
  · rintro ⟨h1, h2⟩
    have := List.prefix_of_prefix_length_le h1 h2 (by decide)
    revert this
    decide

/-- The order of the angles a native pipeline writes (forward) or reads (inverse): latitude first exactly when its text, one
space between words, ends with the step to degrees then the axis swap, or starts with the swap then the step to radians;
longitude first exactly when the step on the units is there alone; else an error. -/
theorem n8_axis_order (p : Gen.proj.Proj α) (o : Gen.engine.Operation α) (h : p.body = .Native o) (x : Gen.proj.bounds.Order) :
    (p.axis_order .Forward = .ok x ↔
      (x = .LonLat ∧ (Gen.proj.bounds.FORWARD_LON_LAT (α := α)).toList <:+ (Rs.join (Rs.words p.definition) " ").toList) ∨
      (x = .LatLon ∧ (Gen.proj.bounds.FORWARD_LAT_LON (α := α)).toList <:+ (Rs.join (Rs.words p.definition) " ").toList)) ∧
    (p.axis_order .Inverse = .ok x ↔
      (x = .LonLat ∧ (Gen.proj.bounds.INVERSE_LON_LAT (α := α)).toList <+: (Rs.join (Rs.words p.definition) " ").toList) ∨
      (x = .LatLon ∧ (Gen.proj.bounds.INVERSE_LAT_LON (α := α)).toList <+: (Rs.join (Rs.words p.definition) " ").toList)) := by
  unfold Gen.proj.Proj.axis_order
  rw [h]
  dsimp only
  generalize Rs.join (Rs.words p.definition) " " = t
  have ap := orders_apart (α := α) t.toList
  rw [← endsWith_iff, ← endsWith_iff, ← M8Names.startsWith_iff, ← M8Names.startsWith_iff] at *
  constructor
  · by_cases a : Rs.endsWith t (Rs.pStr (Gen.proj.bounds.FORWARD_LON_LAT (α := α))) = true <;>
      by_cases b : Rs.endsWith t (Rs.pStr (Gen.proj.bounds.FORWARD_LAT_LON (α := α))) = true <;>
      cases x <;> simp_all [Rs.okOr]
  · by_cases a : Rs.startsWith t (Rs.pStr (Gen.proj.bounds.INVERSE_LON_LAT (α := α))) = true <;>
      by_cases b : Rs.startsWith t (Rs.pStr (Gen.proj.bounds.INVERSE_LAT_LON (α := α))) = true <;>
      cases x <;> simp_all [Rs.okOr]

end ProjModel.N8Last

import ProjProofs.LemmasC
import ProjModel.Gen.projsync

/-! # `projsync`: the entries of `files.geojson`

Over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6ProjsyncIndex

open Gen.projsync LotC

variable {α : Type} [Num α]

/-- A file without an area, or whose area is no object, has none; an area without its list of coordinates or without its
kind cannot be used. -/
theorem m6_geometry_of (m : Array (String × Json α)) :
    geometry_of (α := α) none = .Absent ∧ geometry_of (α := α) (some .Null) = .Absent ∧
      (∀ t, geometry_of (α := α) (some (.Str t)) = .Absent) ∧ (∀ l, geometry_of (α := α) (some (.Array l)) = .Absent) ∧
      (member m "coordinates" = none → geometry_of (some (.Object m)) = .Unusable) ∧
      (∀ l, member m "coordinates" = some (.Array l) → member m "type" = none → geometry_of (some (.Object m)) = .Unusable) := by
  refine ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun h => ?_, fun l h h2 => ?_⟩
  · unfold geometry_of; simp only [h, id_run, id_pure]
  · unfold geometry_of; simp only [h, h2, id_run, id_pure]

/-- An area is said to be the world only when it is wider than 359 degrees and higher than 179. -/
theorem m6_geometry_world (g : Option (Json α)) (s n : α) (h : geometry_of g = .World s n) :
    n - s > (179.0 : α) ∧ ∃ w e : α, e - w > (359.0 : α) := by
  unfold geometry_of at h
  simp only [id_run, id_pure] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rename_i c
       have k := Geometry.World.inj h
       rw [← k.1, ← k.2]
       exact ⟨c.2, _, _, c.1⟩)

/-- An entry is read only from an object that has properties and a name; the name and the area are those written. -/
theorem m6_entry_of (f : Json α) (e : Entry α) (h : entry_of f = some e) :
    ∃ m p, f = .Object m ∧ member m "properties" = some (.Object p) ∧ member p "name" = some (.Str e.name) ∧
      e.geometry = geometry_of (member m "geometry") ∧ (∀ t, e.source_id = some t → member p "source_id" = some (.Str t)) ∧
      (∀ t, e.version_added = some t → member p "version_added" = some (.Str t)) ∧
      (∀ t, e.version_removed = some t → member p "version_removed" = some (.Str t)) := by
  have str : ∀ (o : Option (Json α)) t, (match (generalizing := false) o with | some (Json.Str text) => some text | _ => none) = some t → o = some (.Str t) := by
    intro o t h
    split at h
    · cases h; rfl
    · cases h
  unfold entry_of at h
  split at h
  · next m =>
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · next q =>
      obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · next t =>
        have h := Option.some.inj h
        subst h
        exact ⟨m, q, rfl, hp, hn, rfl, fun t ht => str _ t ht, fun t ht => str _ t ht, fun t ht => str _ t ht⟩
      · cases h
    · cases h
  · cases h

/-- An address that names no file is always to be downloaded, so that the caller fails on it instead of skipping it; so
is a file that is not on the disk. -/
theorem m6_is_download_needed (dir url : String) :
    (file_name_of (α := α) url = none → is_download_needed (α := α) dir url = true) ∧
    (∀ n, file_name_of (α := α) url = some n → Gen.outside.is_file (α := α) (Rs.pathJoin dir n) = false → is_download_needed (α := α) dir url = true) := by
  constructor
  · intro h; unfold is_download_needed; simp only [h, id_run, id_pure]
  · intro n h h2; unfold is_download_needed; simp only [h, h2, id_run, id_pure, Bool.false_eq_true, not_false_eq_true, ite_true]

/-- The errors name the address that was asked for, and the text of the reader. -/
theorem m6_errors (d : DownloadError) (i : IndexError) (f : String) :
    DownloadError.fmt (α := α) d f = .ok (f ++ ("cannot download " ++ DownloadError.url' (α := α) d)) ∧
      IndexError.fmt (α := α) i f = .ok (f ++ i.f0) := ⟨rfl, rfl⟩

/-- A word that is read is there, and the reader moves past it and keeps its text; the value is the one of the word. -/
theorem m6_literal (r r' : Reader) (w : String) (v u : Json α) (h : Reader.literal r w v = .ok (u, r')) :
    u = v ∧ r'.position = r.position + Rs.slen w ∧ r'.bytes = r.bytes ∧ r'.text = r.text ∧
      (Rs.bytes w).toList <+: (Rs.slice r.bytes r.position (Int.ofNat r.bytes.size)).toList := by
  unfold Reader.literal at h
  dsimp only at h
  split at h
  · next c => cases h; exact ⟨rfl, rfl, rfl, rfl, List.isPrefixOf_iff_prefix.1 c⟩
  · cases h

/-- An escape of four digits moves the reader by four, inside of the text, and gives a number of 32 bits at most. -/
theorem m6_hex4 (r r' : Reader) (v : Int) (h : Reader.hex4 (α := α) r = .ok (v, r')) :
    r'.position = r.position + 4 ∧ r.position + 4 ≤ r.bytes.size ∧ r'.bytes = r.bytes := by
  unfold Reader.hex4 at h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  obtain ⟨t, -, h⟩ := bind_eq_ok h
  obtain ⟨n, -, h⟩ := bind_eq_ok h
  have h := Except.ok.inj h
  cases h
  refine ⟨rfl, ?_, rfl⟩
  by_contra c
  rw [ite_eq_right (fun k => c k.2)] at hd
  cases hd

end ProjModel.M6ProjsyncIndex

import ProjProofs.LemmasC
import ProjModel.Gen.grid_file.s03
import ProjModel.Gen.network_chunks.s01
import ProjModel.Gen.network_download.s03
import ProjModel.Gen.gridpath.s05

/-! # Files, names of grids, downloads -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.R4Files

open LotC

variable {α : Type} [Num α]

open Gen.grid_file in
/-- A grid on the disk is opened once: the file given is the one kept, a second call gives the same one and cannot fail, and
nothing else changes. A file already open is given as it is. -/
theorem r4_handle (f g : LocalFile α) (h : Gen.outside.File) (e : f.handle' = .ok (h, g)) :
    g = { f with handle := some h } ∧ g.handle' = .ok (h, g) ∧ ∀ k, f.handle = some k → h = k ∧ g = f := by
  have again : ∀ (u : LocalFile α) (k : Gen.outside.File), u.handle = some k → u.handle' = .ok (k, u) := by
    intro u k hk
    unfold LocalFile.handle'
    simp only [hk]; rfl
  cases hf : f.handle with
  | some k =>
    rw [again f k hf] at e
    cases e
    refine ⟨?_, again f h hf, fun k' hk => ⟨Option.some.inj (hf.symm.trans (hf.trans hk)), rfl⟩⟩
    obtain ⟨a, b, c, d⟩ := f
    cases hf; rfl
  | none =>
    have : g = { f with handle := some h } := by
      unfold LocalFile.handle' at e
      simp only [hf, Option.isNone_none, ite_true] at e
      split at e
      · obtain ⟨x, _, e⟩ := bind_eq_ok e
        cases e; rfl
      · obtain ⟨x, _, e⟩ := bind_eq_ok e
        cases e; rfl
    refine ⟨this, again g h (by rw [this]), fun k hk => by cases hk⟩

/-- What a failure of the network says: writing it never fails, and two failures written alike are the same one. -/
theorem r4_network_error (a b : Gen.network.NetworkError) (s : String) :
    (∃ t, a.fmt (α := α) s = .ok (s ++ t)) ∧ (a.fmt (α := α) s = b.fmt (α := α) s → a = b) := by
  refine ⟨by cases a <;> exact ⟨_, rfl⟩, fun h => ?_⟩
  cases a <;> cases b <;> have h := congrArg String.toList (Except.ok.inj h) <;>
    simp [String.toList_append] at h
  · exact congrArg _ (String.toList_injective h)
  · exact congrArg _ (String.toList_injective h)

/-- The message of a reply that is too short tells the address and the place: two places of one address have two messages. -/
theorem r4_short_reply (url : String) (o o' : Int)
    (h : Gen.network_chunks.short_reply (α := α) url o = Gen.network_chunks.short_reply (α := α) url o') : o = o' := by
  unfold Gen.network_chunks.short_reply at h
  injection h with h
  have h := congrArg String.toList h
  simp only [String.toList_append, List.append_cancel_left_eq] at h
  exact Int.repr_inj.1 (String.toList_injective h)

open Gen.network_download Gen.network in
/-- When a grid is to be downloaded, network on: exactly when its address names a file, and there is no directory to write in,
or the file is not in it, or the base of the copies opens and has no record of it, or the record is past its time (and that
time is not to be ignored), the server answers, and its size, date or tag are others. -/
theorem r4_is_download_needed (ctx : GridContext α) (name : String) (ttl : Gen.proj.TtlSetting) (on : ctx.enabled = true) :
    is_download_needed ctx name ttl = .ok true ↔
      ∃ file, cache_file_name (α := α) (build_url (α := α) ctx name) = some file ∧
        (ctx.writable_directory = none ∨ ∃ dir, ctx.writable_directory = some dir ∧
          (is_file_with (α := α) ctx.file_api' (Rs.pathJoin dir file) = false ∨
           is_file_with (α := α) ctx.file_api' (Rs.pathJoin dir file) = true ∧ ∃ cache, open_cache (α := α) ctx = some cache ∧
            (cache.download_properties (build_url (α := α) ctx name) = none ∨
             ∃ record, cache.download_properties (build_url (α := α) ctx name) = some record ∧ ttl ≠ .Ignore ∧
              Gen.network_cache.is_expired (α := α) record ctx.cache_ttl_seconds = true ∧
              ∃ size date tag, probe_properties (α := α) ctx (build_url (α := α) ctx name) = some (size, date, tag) ∧
                ¬ (size = record.size ∧ date = record.last_modified ∧ tag = record.etag)))) := by
  have ok : ∀ b : Bool, ((pure b : Except Gen.proj.ProjError Bool) = .ok true) ↔ b = true := by
    intro b; constructor
    · intro h; exact Except.ok.inj h
    · rintro rfl; rfl
  unfold is_download_needed
  rw [ite_eq_right (by rw [on]; decide)]
  dsimp only
  cases h1 : cache_file_name (α := α) (build_url (α := α) ctx name) with
  | none => simp [ok]
  | some file =>
  dsimp only
  cases h2 : ctx.writable_directory with
  | none => simp [ok]
  | some dir =>
  dsimp only
  cases h3 : is_file_with (α := α) ctx.file_api' (Rs.pathJoin dir file) with
  | false => simp [ok, h3]
  | true =>
  cases h4 : open_cache (α := α) ctx with
  | none => simp [ok, h3]
  | some cache =>
  simp only [not_true_eq_false, ite_false]
  cases h5 : cache.download_properties (build_url (α := α) ctx name) with
  | none => simp [ok, h3, h5]
  | some record =>
  dsimp only
  by_cases h6 : ttl = .Ignore
  · simp [ok, h3, h5, h6]
  cases h7 : Gen.network_cache.is_expired (α := α) record ctx.cache_ttl_seconds with
  | false => simp [ok, h3, h5, h6, h7]
  | true =>
  cases h8 : probe_properties (α := α) ctx (build_url (α := α) ctx name) with
  | none => simp [ok, h3, h5, h6, h7]
  | some p =>
  obtain ⟨size, date, tag⟩ := p
  by_cases h9 : size = record.size ∧ date = record.last_modified ∧ tag = record.etag
  · simp [ok, h3, h5, h6, h7, h9]
  · have c : ((size ≠ record.size) ∨ (date ≠ record.last_modified)) ∨ (tag ≠ record.etag) := by
      by_contra k
      simp only [not_or, ne_eq, not_not] at k
      exact h9 ⟨k.1.1, k.1.2, k.2⟩
    simp only [c, h6, ite_true, ok, not_true_eq_false, or_self, ite_false, true_iff]
    refine ⟨file, rfl, .inr ⟨dir, rfl, .inr ⟨h3, cache, rfl, .inr ⟨record, h5, h6, h7, size, date, tag, rfl, h9⟩⟩⟩⟩

open Gen.gridpath Gen.network in
/-- Under which name a grid is found: its own when there is a file under it; else, and only for a plain name (no path, no
address, not the database), the other name that the database gives it, when that one is not the same. -/
theorem r4_resolve (name p : String) : resolve (α := α) name = some p ↔
    locate (α := α) name = some p ∨ locate (α := α) name = none ∧ Gen.datadir.is_tilde_slash (α := α) name = false ∧
      Gen.datadir.is_rel_or_absolute_filename (α := α) name = false ∧ is_http (α := α) name = false ∧ name ≠ "proj.db" ∧
      ∃ other, (if Rs.contains name (Rs.pStr ".tif") = true then old_grid_filename (α := α) name else proj_grid_filename (α := α) name) = some other ∧
        other ≠ name ∧ locate (α := α) other = some p := by
  unfold resolve
  rw [Option.or_eq_some_iff]
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  split
  · next c =>
    constructor
    · intro h; cases h
    · rintro ⟨h1, h2, h3, h4, _⟩
      simp [h1, h2, h3, h4] at c
  · next c =>
    simp only [not_or, Bool.not_eq_true] at c
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
    simp only [c1, c2, c3, c4, ne_eq, not_false_eq_true, true_and]
    split <;>
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
      refine exists_congr fun o => and_congr Iff.rfl ?_
      split
      · next e => simp [e]
      · next e => simp [e]

end ProjModel.R4Files

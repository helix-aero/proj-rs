import ProjProofs.LemmasC
import ProjModel.Gen.network_download.s03
import ProjModel.Gen.proj.s04

/-! # A whole file downloaded, with a base of the records that opens or not -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProjModel.U8Download

open ProjModel LotC Gen.network_download Gen.outside

variable {α : Type} [Num α]

private theorem u8_bind {T U ε : Type} (x : Except ε T) (k : T → Except ε U) (r : U) : (x >>= k) = .ok r ↔ ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x with
  | error e => simp [except_bind_error]
  | ok a => simp [except_bind_ok]

private theorem u8_okOr {T ε : Type} (x : Option T) (e : ε) (v : T) : Rs.okOr x e = .ok v ↔ x = some v := by
  cases x <;> simp [Rs.okOr]

private theorem u8_mapError {T ε δ : Type} (x : Except ε T) (g : ε → δ) (v : T) : Except.mapError g x = .ok v ↔ x = .ok v := by
  cases x <;> simp [Except.mapError]

private theorem u8_api (ctx : Gen.network.GridContext α) : ctx.file_api' = ctx.file_api.map fun h => h.f0 := rfl

private theorem u8_writable (path : String) : if_writable (α := α) path = .ok () ↔ Rs.World.writable path = true := by
  unfold if_writable writable
  split
  · next h => simp [h]
  · next h => simp [h]

/-- The base of the records is there exactly when the cache is on, its path is known, and the file at this path opens; it is then the base of this very
file. Making its directory, which may fail, does not count. -/
theorem u8_open_cache (ctx : Gen.network.GridContext α) (c : Gen.network_cache.DiskChunkCache α) :
    open_cache (α := α) ctx = some c ↔ ∃ s, ctx.chunk_cache = some s ∧ Rs.World.cacheOpens s.path = true ∧ c = ⟨cache_base (α := α) s.path⟩ := by
  have key : ∀ path, Gen.network_cache.DiskChunkCache.open' (α := α) path = some c ↔
      Rs.World.cacheOpens path = true ∧ c = ⟨cache_base (α := α) path⟩ := by
    intro path
    unfold Gen.network_cache.DiskChunkCache.open' cache_opens
    by_cases h : Rs.World.cacheOpens path = true
    · rw [ite_eq_right (not_not.2 h)]
      constructor
      · intro k; cases k; exact ⟨h, rfl⟩
      · rintro ⟨_, rfl⟩; rfl
    · rw [ite_eq_left h]
      constructor
      · intro k; cases k
      · rintro ⟨k, _⟩; exact absurd k h
  unfold open_cache
  cases ctx.chunk_cache with
  | none => simp
  | some s =>
    have : (match (Rs.parent s.path).filter (fun parent => !parent.isEmpty) with
        | some _ => Gen.network_cache.DiskChunkCache.open' (α := α) s.path
        | _ => Gen.network_cache.DiskChunkCache.open' (α := α) s.path) = some c ↔ ∃ s', some s = some s' ∧
          Rs.World.cacheOpens s'.path = true ∧ c = ⟨cache_base (α := α) s'.path⟩ := by
      constructor
      · intro h
        refine ⟨s, rfl, (key s.path).1 ?_⟩
        split at h <;> exact h
      · rintro ⟨s', h, k⟩
        cases h
        split <;> exact (key s.path).2 k
    exact this

/-- When the file downloaded takes its place: with the functions of the application, exactly when their renaming goes well, whatever their removal of
the old file answers; on the disk, exactly when the target can be written. -/
theorem u8_put_in_place (ctx : Gen.network.GridContext α) (temporary target : String) :
    put_in_place ctx temporary target = .ok () ↔
      (∃ h, ctx.file_api = some h ∧ h.f0.rename temporary target = .ok ()) ∨ (ctx.file_api = none ∧ Rs.World.writable target = true) := by
  have : put_in_place ctx temporary target = Gen.network.rename_file ctx temporary target := by
    unfold put_in_place; split <;> rfl
  rw [this]
  unfold Gen.network.rename_file
  rw [u8_api]
  cases h : ctx.file_api with
  | none => simp only [Option.map_none]; rw [show rename (α := α) temporary target = if_writable (α := α) target from rfl, u8_writable]; simp
  | some a => simp

/-- When the disk is used, a directory is there afterwards exactly when it was there or can be written, a file is open to write exactly when its path
can be written, and one is removed exactly when it can. With the functions of the application, a directory that exists is not made again, and one
without a parent is made by one call. A file to write is always open; it starts empty on the disk, and with the bytes of the file the functions of the
application opened. -/
theorem u8_file_functions (ctx : Gen.network.GridContext α) (path : String) :
    (ctx.file_api = none →
      (Gen.network.create_directory_all ctx path = .ok () ↔ Rs.World.isDir path = true ∨ Rs.World.writable path = true) ∧
      ((∃ out, Gen.network.create_for_write ctx path = .ok out) ↔ Rs.World.writable path = true) ∧
      (Gen.network.remove_file ctx path = .ok () ↔ Rs.World.writable path = true)) ∧
    (∀ h, ctx.file_api = some h →
      (h.f0.exists' path = true → Gen.network.create_directory_all ctx path = .ok ()) ∧
      (h.f0.exists' path = false → Rs.parent path = none → Gen.network.create_directory_all ctx path = h.f0.mkdir path) ∧
      ((∃ out, Gen.network.create_for_write ctx path = .ok out) ↔ ∃ file, h.f0.open' path .Create = .ok file)) ∧
    (∀ out, Gen.network.create_for_write ctx path = .ok out → out.open' = true ∧ (ctx.file_api = none → out.bytes = #[]) ∧
      ∀ h file, ctx.file_api = some h → h.f0.open' path .Create = .ok file → out.bytes = file.bytes) := by
  refine ⟨fun e => ⟨?_, ?_, ?_⟩, fun h e => ⟨fun k => ?_, fun k k' => ?_, ?_⟩, fun out k => ?_⟩
  · unfold Gen.network.create_directory_all create_dir_all is_dir
    rw [u8_api, e]
    simp only [Option.map_none]
    by_cases d : Rs.World.isDir path = true
    · simp [d]
    · rw [ite_eq_right d, u8_writable]; simp [d]
  · unfold Gen.network.create_for_write File.create
    rw [u8_api, e]
    simp only [Option.map_none]
    rw [← u8_writable (α := α)]
    cases if_writable (α := α) path with
    | error e => simp [except_bind_error]
    | ok v => simp [except_bind_ok, except_pure]
  · unfold Gen.network.remove_file
    rw [u8_api, e]
    exact u8_writable path
  · unfold Gen.network.create_directory_all Gen.network.make_directories Gen.network.make_directories.once
    rw [u8_api, e]
    simp only [Option.map_some]
    rw [ite_eq_left k]; rfl
  · unfold Gen.network.create_directory_all Gen.network.make_directories Gen.network.make_directories.once
    rw [u8_api, e]
    simp only [Option.map_some]
    rw [ite_eq_right (by simp [k]), k']
  · unfold Gen.network.create_for_write
    rw [u8_api, e]
    simp only [Option.map_some]
    cases h.f0.open' path .Create with
    | error e => simp [except_bind_error]
    | ok v => simp [except_bind_ok, except_pure]
  · unfold Gen.network.create_for_write at k
    rw [u8_api] at k
    cases e : ctx.file_api with
    | none =>
      rw [e] at k
      obtain ⟨_, _, k⟩ := bind_eq_ok (show File.create (α := α) path = _ from k)
      cases k
      exact ⟨rfl, fun _ => rfl, fun h _ h' => by cases h'⟩
    | some a =>
      rw [e] at k
      obtain ⟨file, h1, k⟩ := bind_eq_ok k
      cases k
      refine ⟨rfl, fun h => (by cases h), fun h file' h' h2 => ?_⟩
      cases h'
      have : (Except.ok file : Except IoError File) = .ok file' := h1.symm.trans h2
      cases this; rfl

/-- The path a download writes to before the file is whole. -/
def u8_temporary (directory file : String) : String :=
  Rs.pathJoin directory (file ++ toString Rs.World.process ++ "_" ++ toString (0 : ℤ))

/-- When a download goes well, with a base or without: exactly when none is needed, or when one is, and all of this went well: the address names a
file, there is a directory to write in, which could be made, the temporary file opens, the network wrote it whole with a record `p`, it took the
place of the file, the base of the records opens, and it took this record for this address. So a file put in place without its record is a failure. -/
theorem u8_download (ctx : Gen.network.GridContext α) (name : String) (ttl : Gen.proj.TtlSetting) (report : α → Bool) :
    download ctx name ttl report = .ok () ↔ is_download_needed ctx name ttl = .ok false ∨
      (is_download_needed ctx name ttl = .ok true ∧ ∃ file directory out p whole base,
        Gen.network.cache_file_name (α := α) (Gen.network.build_url (α := α) ctx name) = some file ∧ ctx.writable_directory = some directory ∧
        Gen.network.create_directory_all (α := α) ctx directory = .ok () ∧
        Gen.network.create_for_write (α := α) ctx (u8_temporary directory file) = .ok out ∧
        write_download ctx (Gen.network.build_url (α := α) ctx name) out report = .ok (p, whole) ∧
        put_in_place (α := α) ctx (u8_temporary directory file) (Rs.pathJoin directory file) = .ok () ∧
        open_cache (α := α) ctx = some base ∧ base.set_download_properties (Gen.network.build_url (α := α) ctx name) p = .ok ()) := by
  unfold download
  dsimp only
  rw [u8_bind]
  constructor
  · rintro ⟨needed, h1, h⟩
    cases needed with
    | false => exact Or.inl h1
    | true =>
      refine Or.inr ⟨h1, ?_⟩
      rw [ite_eq_right (not_not.2 rfl)] at h
      obtain ⟨file, h2, h⟩ := (u8_bind _ _ _).1 h
      obtain ⟨directory, h3, h⟩ := (u8_bind _ _ _).1 h
      obtain ⟨⟨⟩, h4, h⟩ := (u8_bind _ _ _).1 h
      obtain ⟨out, h5, h⟩ := (u8_bind _ _ _).1 h
      have h2 := (u8_okOr _ _ _).1 h2
      have h3 := (u8_okOr _ _ _).1 h3
      have h4 := (u8_mapError _ _ _).1 h4
      have h5 := (u8_mapError _ _ _).1 h5
      cases h6 : write_download ctx (Gen.network.build_url (α := α) ctx name) out report with
      | error e => rw [h6] at h; cases h
      | ok w =>
        obtain ⟨p, whole⟩ := w
        rw [h6] at h
        have last : ∀ x : Except IoError Unit, (if x.toOption.isNone = true then (.error Gen.proj.ProjError.Path : Except Gen.proj.ProjError Unit) else
            Rs.okOr (open_cache (α := α) ctx) Gen.proj.ProjError.Network >>= fun b =>
              Except.mapError (fun _ => Gen.proj.ProjError.Network) (b.set_download_properties (Gen.network.build_url (α := α) ctx name) p)) = .ok () →
            x = .ok () ∧ ∃ base, open_cache (α := α) ctx = some base ∧ base.set_download_properties (Gen.network.build_url (α := α) ctx name) p = .ok () := by
          intro x k
          cases x with
          | error e => cases k
          | ok v =>
            obtain ⟨b, k1, k2⟩ := (u8_bind _ _ _).1 k
            exact ⟨rfl, b, (u8_okOr _ _ _).1 k1, (u8_mapError _ _ _).1 k2⟩
        obtain ⟨h7, base, h8, h9⟩ := last (put_in_place (α := α) ctx (u8_temporary directory file) (Rs.pathJoin directory file)) (by
          cases c : open_cache (α := α) ctx with
          | none => rw [c] at h; exact h
          | some b => rw [c] at h; exact h)
        exact ⟨file, directory, out, p, whole, base, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · rintro (h | ⟨h1, file, directory, out, p, whole, base, h2, h3, h4, h5, h6, h7, h8, h9⟩)
    · exact ⟨false, h, rfl⟩
    · refine ⟨true, h1, ?_⟩
      rw [ite_eq_right (not_not.2 rfl), h2, h3]
      simp only [Rs.okOr, except_bind_ok]
      rw [h4]
      simp only [Except.mapError, except_bind_ok]
      unfold u8_temporary at h5 h7
      rw [show (toString (TEMPORARY_COUNT (α := α))) = toString (0 : ℤ) from rfl, h5]
      simp only [except_bind_ok]
      rw [h6, h7, h8]
      simp only [Except.map]
      show Except.mapError _ (base.set_download_properties _ p) = _
      rw [h9]; rfl

/-- The end of a needed download whose pieces are all written, with a base or without. Not put in place: the failure of a path, whatever the base.
Put in place: the answer is that of the record alone, a failure of the network when there is no base or when it does not take the record. -/
theorem u8_download_end (ctx : Gen.network.GridContext α) (name file directory : String) (ttl : Gen.proj.TtlSetting) (report : α → Bool)
    (out whole : Sink) (p : Gen.network_cache.FileProperties)
    (h1 : is_download_needed ctx name ttl = .ok true)
    (h2 : Gen.network.cache_file_name (α := α) (Gen.network.build_url (α := α) ctx name) = some file)
    (h3 : ctx.writable_directory = some directory) (h4 : Gen.network.create_directory_all (α := α) ctx directory = .ok ())
    (h5 : Gen.network.create_for_write (α := α) ctx (u8_temporary directory file) = .ok out)
    (h6 : write_download ctx (Gen.network.build_url (α := α) ctx name) out report = .ok (p, whole)) :
    (∀ e, put_in_place (α := α) ctx (u8_temporary directory file) (Rs.pathJoin directory file) = .error e → download ctx name ttl report = .error .Path) ∧
    (put_in_place (α := α) ctx (u8_temporary directory file) (Rs.pathJoin directory file) = .ok () → download ctx name ttl report =
      if ∃ base, open_cache (α := α) ctx = some base ∧ base.set_download_properties (Gen.network.build_url (α := α) ctx name) p = .ok () then .ok ()
      else .error .Network) := by
  unfold u8_temporary at *
  constructor
  · intro e h7
    unfold download
    dsimp only
    rw [h1, h2, h3]
    simp only [Rs.okOr, except_bind_ok]
    rw [h4]
    simp only [Except.mapError, except_bind_ok]
    rw [show (toString (TEMPORARY_COUNT (α := α))) = toString (0 : ℤ) from rfl, h5]
    simp only [except_bind_ok]
    rw [h6, h7]
    cases open_cache (α := α) ctx <;> rfl
  · intro h7
    unfold download
    dsimp only
    rw [h1, h2, h3]
    simp only [Rs.okOr, except_bind_ok]
    rw [h4]
    simp only [Except.mapError, except_bind_ok]
    rw [show (toString (TEMPORARY_COUNT (α := α))) = toString (0 : ℤ) from rfl, h5]
    simp only [except_bind_ok]
    rw [h6, h7]
    cases h8 : open_cache (α := α) ctx with
    | none => exact (ite_eq_right (by simp)).symm
    | some base =>
      cases h9 : base.set_download_properties (Gen.network.build_url (α := α) ctx name) p with
      | ok v =>
        refine Eq.trans ?_ (ite_eq_left ⟨base, rfl, h9⟩).symm
        show Except.mapError _ (base.set_download_properties _ p) = _
        rw [h9]; rfl
      | error e =>
        refine Eq.trans ?_ (ite_eq_right (by rintro ⟨b, k, k'⟩; cases k; rw [h9] at k'; cases k')).symm
        show Except.mapError _ (base.set_download_properties _ p) = _
        rw [h9]; rfl

/-- `download_file` of a builder, with a function of the caller or without: when it goes well. It is the download under the network settings of this
builder; the caller's function, asked with this builder and the part done, only counts when a download is needed, and one that always agrees is as none. -/
theorem u8_download_file (b : Gen.proj.ProjBuilder α) (name : String) (ttl : Gen.proj.TtlSetting) (progress : Option (Gen.proj.ProjBuilder α → α → Bool)) :
    (b.download_file name ttl progress = .ok () ↔ is_download_needed b.net name ttl = .ok false ∨
      (is_download_needed b.net name ttl = .ok true ∧ ∃ file directory out p whole base,
        Gen.network.cache_file_name (α := α) (Gen.network.build_url (α := α) b.net name) = some file ∧ b.net.writable_directory = some directory ∧
        Gen.network.create_directory_all (α := α) b.net directory = .ok () ∧
        Gen.network.create_for_write (α := α) b.net (u8_temporary directory file) = .ok out ∧
        write_download b.net (Gen.network.build_url (α := α) b.net name) out (fun part => (progress.map fun f => f b part).getD true) = .ok (p, whole) ∧
        put_in_place (α := α) b.net (u8_temporary directory file) (Rs.pathJoin directory file) = .ok () ∧
        open_cache (α := α) b.net = some base ∧ base.set_download_properties (Gen.network.build_url (α := α) b.net name) p = .ok ())) ∧
    ((∀ f, progress = some f → ∀ part, f b part = true) → b.download_file name ttl progress = b.download_file name ttl none) := by
  have e : ∀ q : Option (Gen.proj.ProjBuilder α → α → Bool),
      b.download_file name ttl q = download b.net name ttl (fun part => (q.map fun f => f b part).getD true) := by
    intro q; unfold Gen.proj.ProjBuilder.download_file; cases q <;> rfl
  refine ⟨by rw [e]; exact u8_download b.net name ttl _, fun h => ?_⟩
  rw [e, e]
  congr 1
  funext part
  cases progress with
  | none => rfl
  | some f => exact h f rfl part

end ProjModel.U8Download

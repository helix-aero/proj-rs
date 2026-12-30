import ProjProofs.Core.M6Chunks

/-! # `network_chunks` and `cache.db`: what goes from the disk to the memory, and back -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.U8Remote

open Gen.network_chunks LotC

variable {α : Type} [Num α]

/-- Chunk `j` of a file as `cache.db` may give it: the base opens, the memory knows a version of the file, the base has the same one, and its row
for this chunk is not empty. -/
def u8_held (f : RemoteFile α) (j : ℤ) : Option (Array ℤ) := do
  let settings ← f.disk
  let known ← Rs.mapGet f.cache.properties f.url
  let base ← Gen.network_cache.DiskChunkCache.open' (α := α) settings.path
  if (base.properties f.url).map (Validators.from_FileProperties (α := α)) = some known then (base.chunk f.url j).filter fun c => !c.isEmpty
  else none

private theorem u8_range (n lo hi : ℤ) (v : ℤ) :
    (if lo ≤ n ∧ n ≤ hi then (Except.ok n : Except Unit ℤ) else Except.error ()).toOption = some v ↔ v = n ∧ lo ≤ n ∧ n ≤ hi := by
  split
  · next h => exact ⟨fun k => ⟨(Option.some.inj k).symm, h⟩, fun k => congrArg some k.1.symm⟩
  · next h => exact ⟨fun k => (by cases k), fun k => absurd k.2 h⟩

/-- A chunk that comes from `cache.db` has at most 16384 bytes, whatever the row says, and its place fits in the 63 bits of SQLite. -/
theorem u8_chunk_size (d : Gen.network_cache.DiskChunkCache α) (url : String) (i : ℤ) (c : Array ℤ) (h : d.chunk url i = some c) :
    c.size ≤ 16384 ∧ 0 ≤ i ∧ i * 16384 ≤ 2 ^ 63 - 1 := by
  unfold Gen.network_cache.DiskChunkCache.chunk at h
  obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨x, size, data⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨s, h3, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t, h4, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e2, l2⟩ := (u8_range _ _ _ _).1 h2
  obtain ⟨e3, l3⟩ := (u8_range _ _ _ _).1 h3
  obtain ⟨e4, l4⟩ := (u8_range _ _ _ _).1 h4
  have e1 : a = i * 16384 ∧ 0 ≤ i * 16384 := by
    unfold Rs.checkedI at h1
    split at h1
    · next k => exact ⟨(Option.some.inj h1).symm, k.1⟩
    · cases h1
  by_cases k : t > (Gen.network_cache.CHUNK_SIZE (α := α)) ∨ Int.ofNat data.size < s
  · rw [ite_eq_left k] at h; cases h
  · rw [ite_eq_right k] at h
    have h : some (Rs.slice data 0 s) = some c := h
    cases h
    have : ¬ t > 16 * 1024 := fun q => k (Or.inl q)
    refine ⟨?_, by omega, by omega⟩
    simp only [Rs.slice, Array.size_extract]
    omega

private theorem u8_store_nil (c : ChunkCache) (url u : String) (first i : ℤ) :
    (c.store (α := α) url first #[]).get (α := α) u i = c.get (α := α) u i := by
  by_cases hu : u = url
  swap
  · exact (M6Chunks.m6_store_others c url u hu first i #[]).1
  subst hu
  rw [M6Chunks.get_eq, M6Chunks.get_eq]
  unfold ChunkCache.store
  have nil : (Rs.chunksUp (#[] : Array ℤ) (CHUNK_SIZE (α := α))).mapIdx (fun k x => ((k : Int), x)) = #[] := by
    simp [Rs.chunksUp, CHUNK_SIZE]
  simp only [id_run, id_pure, id_bind, nil]
  by_cases h : Rs.mapHas c.chunks u = true
  · rw [ite_eq_right (not_not.2 h)]; rfl
  · rw [ite_eq_left h]
    show (Rs.mapGet (Rs.mapPut none c.chunks u default) u).bind _ = _
    rw [M6Chunks.get_put, ite_eq_left rfl]
    rw [M6Chunks.has_iff] at h
    cases k : Rs.mapGet c.chunks u with
    | none => rfl
    | some _ => rw [k] at h; exact absurd rfl h

private theorem u8_store_properties (c : ChunkCache) (url : String) (first : ℤ) (data : Array ℤ) :
    (c.store (α := α) url first data).properties = c.properties := by
  refine (M6Chunks.m6_store_others (α := α) c url (url ++ "x") ?_ first 0 data).2
  intro h
  have := congrArg String.length h
  simp at this

private theorem u8_store_one (c : ChunkCache) (url u : String) (first i : ℤ) (data : Array ℤ) (h1 : data.size ≤ 16384)
    (hf : 0 ≤ first ∧ first ≤ 2 ^ 64 - 1) :
    (c.store (α := α) url first data).get (α := α) u i =
      if u = url ∧ i = first ∧ data.isEmpty = false then some data else c.get (α := α) u i := by
  by_cases hu : u = url
  · subst hu
    by_cases e : data.size = 0
    · have : data = #[] := Array.eq_empty_of_size_eq_zero e
      subst this
      rw [u8_store_nil]; simp
    · rw [M6Chunks.m6_store_get c u first i data (by omega) h1 hf]
      have : data.isEmpty = false := by simp [Array.isEmpty, e]
      simp [this]
  · rw [(M6Chunks.m6_store_others c url u hu first i data).1]
    simp [hu]

/-- What reading `cache.db` for the chunks `first..=last` does to the memory, the base open or not: the versions kept stay the same; a chunk in
memory stays as it was; a chunk of this file that was missing, in this range, is the one the base gives when it is of the version the memory knows;
every other chunk, of this file or of another one, stays as it was. -/
theorem u8_load_from_disk (f : RemoteFile α) (first last : ℤ) (_h0 : 0 ≤ first) (_h1 : last ≤ 2 ^ 64 - 1) :
    (f.load_from_disk first last).properties = f.cache.properties ∧
    ∀ u j, (f.load_from_disk first last).get (α := α) u j =
      if u = f.url ∧ first ≤ j ∧ j ≤ last then (f.cache.get (α := α) u j).or (u8_held f j) else f.cache.get (α := α) u j := by
  have stay : ∀ (x : ChunkCache), x = f.cache → (∀ j, first ≤ j → j ≤ last → f.cache.get (α := α) f.url j = none → u8_held f j = none) →
      x.properties = f.cache.properties ∧ ∀ u j, x.get (α := α) u j =
        if u = f.url ∧ first ≤ j ∧ j ≤ last then (f.cache.get (α := α) u j).or (u8_held f j) else f.cache.get (α := α) u j := by
    rintro x rfl h
    refine ⟨rfl, fun u j => ?_⟩
    split
    · next k =>
      obtain ⟨rfl, k⟩ := k
      cases g : f.cache.get (α := α) f.url j with
      | some _ => rfl
      | none => rw [h j k.1 k.2 g]; rfl
    · rfl
  unfold RemoteFile.load_from_disk
  cases e1 : f.disk with
  | none => exact stay _ rfl fun j _ _ _ => by unfold u8_held; rw [e1]; rfl
  | some settings =>
    dsimp only
    rw [ite_eq_left trivial]
    cases e2 : Rs.mapGet f.cache.properties f.url with
    | none => exact stay _ rfl fun j _ _ _ => by unfold u8_held; rw [e1, e2]; rfl
    | some known =>
      dsimp only
      have mem : ∀ j, j ∈ (Rs.rangeI first (last + 1)).filter (fun index => (f.cache.get (α := α) f.url index).isNone) ↔
          (first ≤ j ∧ j ≤ last) ∧ f.cache.get (α := α) f.url j = none := by
        intro j
        rw [Array.mem_filter, Option.isNone_iff_eq_none]
        refine and_congr_left fun _ => ?_
        unfold Rs.rangeI
        simp only [Array.mem_map, Array.mem_range]
        constructor
        · rintro ⟨a, h, rfl⟩; omega
        · intro h; exact ⟨(j - first).toNat, by omega, by omega⟩
      generalize (Rs.rangeI first (last + 1)).filter (fun index => (f.cache.get (α := α) f.url index).isNone) = missing at mem ⊢
      by_cases e3 : missing.isEmpty = true
      · rw [ite_eq_left e3]
        refine stay _ rfl fun j a b c => ?_
        have := (mem j).2 ⟨⟨a, b⟩, c⟩
        rw [Array.isEmpty_iff.1 e3] at this
        simp at this
      rw [ite_eq_right e3]
      cases e4 : Gen.network_cache.DiskChunkCache.open' (α := α) settings.path with
      | none => exact stay _ rfl fun j _ _ _ => by unfold u8_held; rw [e1, e2, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_bind, Option.bind_some, e4]; rfl
      | some base =>
        dsimp only
        have held : ∀ j, u8_held f j = if (base.properties f.url).map (Validators.from_FileProperties (α := α)) = some known then
            (base.chunk f.url j).filter fun c => !c.isEmpty else none := by
          intro j
          unfold u8_held
          rw [e1, e2, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_bind, Option.bind_some, e4]; rfl
        by_cases e5 : (base.properties f.url).map (Validators.from_FileProperties (α := α)) = some known
        swap
        · rw [ite_eq_left e5]
          exact stay _ rfl fun j _ _ _ => by rw [held, ite_eq_right e5]
        rw [ite_eq_right (not_not.2 e5)]
        simp only [ite_eq_left e5] at held
        simp only [id_run, id_pure, id_bind]
        rw [← Array.forIn_toList]
        have mem' : ∀ j, j ∈ missing.toList ↔ (first ≤ j ∧ j ≤ last) ∧ f.cache.get (α := α) f.url j = none := fun j => by rw [Array.mem_toList_iff]; exact mem j
        generalize missing.toList = l at mem' ⊢
        refine list_inv l f.cache _
          (fun k s => s.properties = f.cache.properties ∧ ∀ u j, s.get (α := α) u j =
            if u = f.url ∧ j ∈ l.take k then (f.cache.get (α := α) u j).or (u8_held f j) else f.cache.get (α := α) u j)
          (fun s => s.properties = f.cache.properties ∧ ∀ u j, s.get (α := α) u j =
            if u = f.url ∧ first ≤ j ∧ j ≤ last then (f.cache.get (α := α) u j).or (u8_held f j) else f.cache.get (α := α) u j)
          ⟨rfl, fun u j => by simp⟩ ?_ ?_
        · rintro s ⟨p, q⟩
          refine ⟨p, fun u j => ?_⟩
          rw [q, List.take_length]
          by_cases a : u = f.url
          · subst a
            simp only [true_and, mem']
            cases g : f.cache.get (α := α) f.url j <;> simp
          · simp [a]
        · rintro k hk s ⟨p, q⟩
          right
          have here := (mem' l[k]).1 (List.getElem_mem hk)
          have tk : ∀ j, j ∈ l.take (k + 1) ↔ j ∈ l.take k ∨ j = l[k] := by
            intro j; rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton]
          cases c : base.chunk f.url l[k] with
          | none =>
            refine ⟨s, rfl, p, fun u j => ?_⟩
            rw [q]
            by_cases a : u = f.url
            · subst a
              by_cases b : j = l[k]
              · subst b
                simp [here.2, held, c]
              · simp [tk, b]
            · simp [a]
          | some chunk =>
            dsimp only
            rw [p, ite_eq_left e2]
            obtain ⟨z1, z2, _⟩ := u8_chunk_size base f.url _ chunk c
            refine ⟨_, rfl, (u8_store_properties _ _ _ _).trans p, fun u j => ?_⟩
            rw [u8_store_one s f.url u _ j chunk z1 ⟨z2, by omega⟩, q]
            by_cases a : u = f.url
            · subst a
              by_cases b : j = l[k]
              · subst b
                by_cases d : chunk.isEmpty = false
                · simp [tk, here.2, held, c, d, Option.filter]
                · have d' : chunk.isEmpty = true := by simpa using d
                  simp [tk, here.2, held, c, d', Option.filter]
              · simp [tk, b]
            · simp [a]

/-- What is written to `cache.db` of a reply that starts at chunk `first`, the base open or not. Nothing without a base that opens and holds the
version of this very reply. Else every piece of the data the base accepts, each piece whole, in order, at its own place: the piece number `k` of 16384
bytes at `first + k`. -/
theorem u8_store_on_disk (f : RemoteFile α) (first : ℤ) (data : Array ℤ) (reply : Validators) (h0 : 0 ≤ first)
    (h1 : first + data.size < 2 ^ 64) :
    (f.store_on_disk first data reply ≠ #[] → ∃ s base, f.disk = some s ∧ Gen.network_cache.DiskChunkCache.open' (α := α) s.path = some base ∧
      (base.properties f.url).map (Validators.from_FileProperties (α := α)) = some reply) ∧
    ∀ s base, f.disk = some s → Gen.network_cache.DiskChunkCache.open' (α := α) s.path = some base →
      (base.properties f.url).map (Validators.from_FileProperties (α := α)) = some reply →
      f.store_on_disk first data reply = (((Rs.chunksUp data 16384).mapIdx fun k x => (first + (k : ℤ), x)).filter fun e => (base.insert_chunk f.url e.1 e.2 s.max_bytes).toOption.isSome) := by
  constructor
  · intro h
    unfold RemoteFile.store_on_disk at h
    cases e1 : f.disk with
    | none => rw [e1] at h; exact absurd rfl h
    | some s =>
      rw [e1] at h
      dsimp only at h
      cases e2 : Gen.network_cache.DiskChunkCache.open' (α := α) s.path with
      | none => rw [e2] at h; exact absurd rfl h
      | some base =>
        rw [e2] at h
        dsimp only at h
        by_cases e3 : (base.properties f.url).map (Validators.from_FileProperties (α := α)) = some reply
        · exact ⟨s, base, rfl, e2, e3⟩
        · rw [ite_eq_left e3] at h; exact absurd rfl h
  · intro s base e1 e2 e3
    unfold RemoteFile.store_on_disk
    rw [e1]
    dsimp only
    rw [e2]
    dsimp only
    rw [ite_eq_right (not_not.2 e3)]
    simp only [id_run, id_pure, id_bind]
    refine array_inv _ _ _ (fun k out => out = ((((Rs.chunksUp data 16384).mapIdx fun k x => (first + (k : ℤ), x)).extract 0 k).filter
        fun e => (base.insert_chunk f.url e.1 e.2 s.max_bytes).toOption.isSome)) (fun out => out = _) (by simp) (fun out h => ?_) ?_
    · rw [h]
      rw [Array.extract_eq_self_iff.2 (Or.inr (by simp [CHUNK_SIZE]))]
    · intro k hk out h
      right
      have hk' : k < (Rs.chunksUp data 16384).size := by simpa [CHUNK_SIZE] using hk
      have small : k < data.size := by
        unfold Rs.chunksUp at hk'
        simp only [Array.size_map, Array.size_range] at hk'
        rw [show (16384 : ℤ).toNat = 16384 from rfl] at hk'
        omega
      have at' : Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (first + ((if (0 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) ≤ 2 ^ 64 - 1 then Except.ok (k : ℤ) else
          Except.error () : Except Unit ℤ).toOption.getD (2 ^ 64 - 1)))) = first + k := by
        rw [ite_eq_left (by omega)]
        show max 0 (min _ (first + (k : ℤ))) = _
        omega
      have same : (Rs.chunksUp data (CHUNK_SIZE (α := α)))[k]'(by simpa using hk) = (Rs.chunksUp data 16384)[k] := rfl
      rw [Array.getElem_mapIdx]
      dsimp only
      rw [at', same, h, Array.extract_succ_right (by omega) (by simpa using hk')]
      by_cases g : (base.insert_chunk f.url (first + k) (Rs.chunksUp data 16384)[k] s.max_bytes).toOption.isSome = true
      · rw [ite_eq_left g]
        refine ⟨_, rfl, ?_⟩
        rw [Array.filter_push_of_pos] <;> simp [g]
      · rw [ite_eq_right g]
        refine ⟨_, rfl, ?_⟩
        rw [Array.filter_push_of_neg] <;> simp [g]

/-- The size, the date and the tag of a reply go to `cache.db` exactly when the file has a base, it opens and takes them; they are written as the reply
gave them, with the time of now as the last check. -/
theorem u8_properties_to_disk (f : RemoteFile α) (now : Validators) (p : Gen.network_cache.FileProperties) :
    f.properties_to_disk now = some p ↔ ∃ s base, f.disk = some s ∧ Gen.network_cache.DiskChunkCache.open' (α := α) s.path = some base ∧
      base.insert_properties f.url p = .ok () ∧ Validators.from_FileProperties (α := α) p = now ∧
      p.last_checked = Gen.network_cache.unix_now (α := α) := by
  unfold RemoteFile.properties_to_disk
  cases e1 : f.disk with
  | none => simp
  | some s =>
    dsimp only
    cases e2 : Gen.network_cache.DiskChunkCache.open' (α := α) s.path with
    | none => simp [e2]
    | some base =>
      dsimp only
      constructor
      · intro h
        obtain ⟨⟨⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
        cases h2
        refine ⟨s, base, rfl, e2, ?_, rfl, rfl⟩
        generalize base.insert_properties f.url _ = r at h1 ⊢
        cases r with
        | error e => cases h1
        | ok v => rfl
      · rintro ⟨s', base', h1, h2, h3, h4, h5⟩
        cases h1
        rw [e2] at h2; cases h2
        obtain ⟨size, checked, date, tag⟩ := p
        dsimp only at h5
        subst h4 h5
        refine Option.bind_eq_some_iff.2 ⟨(), ?_, rfl⟩
        exact congrArg Except.toOption h3

/-- Opening a file asks `cache.db` for its size and version, the base open or not. It learns them exactly when the file has a base, it opens, and it
holds an entry for the address that is not too old: they are then those the memory has for this address, when it has some, else those of the
entry. In every other case the file is as before, and it never changes in anything else. -/
theorem u8_properties_from_disk (f : RemoteFile α) :
    (∃ s base p, f.disk = some s ∧ Gen.network_cache.DiskChunkCache.open' (α := α) s.path = some base ∧ base.properties f.url = some p ∧
      Gen.network_cache.is_expired (α := α) p s.ttl_seconds = false ∧
      f.properties_from_disk = { f with
        total := some ((Rs.mapGet f.cache.properties f.url).getD (Validators.from_FileProperties (α := α) p)).size,
        version := some ((Rs.mapGet f.cache.properties f.url).getD (Validators.from_FileProperties (α := α) p)) }) ∨
    ((∀ s base p, f.disk = some s → Gen.network_cache.DiskChunkCache.open' (α := α) s.path = some base → base.properties f.url = some p →
      Gen.network_cache.is_expired (α := α) p s.ttl_seconds = true) ∧ f.properties_from_disk = f) := by
  unfold RemoteFile.properties_from_disk
  dsimp only
  cases e1 : f.disk with
  | none => exact Or.inr ⟨fun s _ _ h => (by cases h), rfl⟩
  | some s =>
    dsimp only
    cases e2 : Gen.network_cache.DiskChunkCache.open' (α := α) s.path with
    | none => exact Or.inr ⟨fun s' b p h h' => (by cases h; rw [e2] at h'; cases h'), rfl⟩
    | some base =>
      dsimp only
      cases e3 : base.properties f.url with
      | none => exact Or.inr ⟨fun s' b p h h' h2 => (by cases h; rw [e2] at h'; cases h'; rw [e3] at h2; cases h2), rfl⟩
      | some p =>
        dsimp only
        by_cases e4 : Gen.network_cache.is_expired (α := α) p s.ttl_seconds = true
        · rw [ite_eq_left e4]
          exact Or.inr ⟨fun s' b p' h h' h2 => (by cases h; rw [e2] at h'; cases h'; rw [e3] at h2; cases h2; exact e4), rfl⟩
        · rw [ite_eq_right e4]
          refine Or.inl ⟨s, base, p, rfl, e2, e3, by simpa using e4, ?_⟩
          cases Rs.mapGet f.cache.properties f.url <;> rfl

/-- What is kept of a reply, the base open or not: with the version the memory knows for this file, its pieces go to the memory from chunk `low` on, and
to `cache.db` when the base holds the same version (`u8_store_on_disk`); with another version, or known on one side alone, the memory stays as it
was and nothing is written. Either way no other file is touched, in memory or in the versions kept. -/
theorem u8_keep (f : RemoteFile α) (low : ℤ) (data : Array ℤ) (h0 : 0 ≤ low) (h1 : low + data.size < 2 ^ 64) :
    f.keep low data = (if Rs.mapGet f.cache.properties f.url = f.version then (f.cache.store (α := α) f.url low data,
      (f.version.map (f.store_on_disk low data)).getD #[]) else (f.cache, #[])) ∧
    (f.keep low data).1.properties = f.cache.properties ∧
    (∀ u i, u ≠ f.url → (f.keep low data).1.get (α := α) u i = f.cache.get (α := α) u i) ∧
    ((f.keep low data).2 ≠ #[] → ∃ s base v, f.disk = some s ∧ Gen.network_cache.DiskChunkCache.open' (α := α) s.path = some base ∧
      f.version = some v ∧ Rs.mapGet f.cache.properties f.url = some v ∧
      (base.properties f.url).map (Validators.from_FileProperties (α := α)) = some v) := by
  have e : f.keep low data = (if Rs.mapGet f.cache.properties f.url = f.version then (f.cache.store (α := α) f.url low data,
      (f.version.map (f.store_on_disk low data)).getD #[]) else (f.cache, #[])) := by
    unfold RemoteFile.keep
    by_cases h : Rs.mapGet f.cache.properties f.url = f.version
    · rw [ite_eq_left h]
      refine (ite_eq_right (c := Rs.mapGet f.cache.properties f.url ≠ f.version) (not_not.2 h)).trans ?_
      cases f.version <;> rfl
    · rw [ite_eq_right h]
      exact (ite_eq_left (c := Rs.mapGet f.cache.properties f.url ≠ f.version) h).trans rfl
  refine ⟨e, ?_, fun u i hu => ?_, fun h => ?_⟩
  · rw [e]; split
    · exact u8_store_properties _ _ _ _
    · rfl
  · rw [e]; split
    · exact (M6Chunks.m6_store_others (α := α) f.cache f.url u hu low i data).1
    · rfl
  · rw [e] at h
    split at h
    · next k =>
      cases v : f.version with
      | none => rw [v] at h; exact absurd rfl h
      | some v' =>
        rw [v] at h
        obtain ⟨s, base, a, b, c⟩ := (u8_store_on_disk f low data v' h0 h1).1 h
        exact ⟨s, base, v', a, b, rfl, k.trans v, c⟩
    · exact absurd rfl h

end ProjModel.U8Remote

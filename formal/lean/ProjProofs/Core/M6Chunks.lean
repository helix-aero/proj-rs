import ProjProofs.LemmasC
import ProjModel.Gen.network_chunks.s02
import ProjModel.Gen.network_chunks.s04

/-! # `network_chunks`: what the memory keeps of a remote file -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6Chunks

open Gen.network_chunks LotC

variable {α : Type} [Num α]

/-! ## Maps -/

section maps
variable {κ β : Type} [DecidableEq κ]

theorem get_list (m : Array (κ × β)) (k : κ) : Rs.mapGet m k = (m.toList.find? (·.1 == k)).map (·.2) := by
  unfold Rs.mapGet; rw [← Array.find?_toList]

theorem get_del (m : Array (κ × β)) (k u : κ) : Rs.mapGet (Rs.mapDel m k) u = if u = k then none else Rs.mapGet m u := by
  rw [get_list, get_list]
  unfold Rs.mapDel
  rw [Array.toList_filter, List.find?_filter]
  split
  · next h =>
    subst h
    rw [List.find?_eq_none.2 (by simp)]; rfl
  · next h =>
    congr 2
    funext e
    by_cases h2 : e.1 = u <;> simp [h2, h]

theorem get_put (m : Array (κ × β)) (k u : κ) (v : β) :
    Rs.mapGet (Rs.mapPut none m k v) u = if u = k then some v else Rs.mapGet m u := by
  unfold Rs.mapPut
  by_cases h : Rs.mapHas m k = true
  · rw [ite_eq_left h, get_list, get_list, Array.toList_map, List.find?_map]
    have e : ((fun x : κ × β => x.1 == u) ∘ fun e => if (e.1 == k) = true then (e.1, v) else e) = fun x => x.1 == u := by
      funext x; simp only [Function.comp]; split <;> rfl
    rw [e]
    cases f : m.toList.find? (·.1 == u) with
    | none =>
      have hu : u ≠ k := by
        rintro rfl
        unfold Rs.mapHas at h
        rw [← Array.any_toList, List.any_eq_true] at h
        obtain ⟨x, hx, hk⟩ := h
        exact List.find?_eq_none.1 f x hx hk
      simp [hu]
    | some x =>
      have : x.1 = u := by simpa using List.find?_some f
      by_cases hu : u = k <;> simp [this, hu]
  · rw [ite_eq_right h, get_list, get_list]
    unfold Rs.mapHas at h
    rw [← Array.any_toList] at h
    simp only [Array.toList_push, List.find?_append]
    by_cases h2 : u = k
    · subst h2
      have : m.toList.find? (·.1 == u) = none := by
        rw [List.find?_eq_none]; intro x hx hk; exact h (List.any_eq_true.2 ⟨x, hx, hk⟩)
      simp [this]
    · have : (k == u) = false := by simpa using Ne.symm h2
      rw [ite_eq_right h2, List.find?_cons]
      simp only [this, List.find?_nil, Option.or_none]

theorem has_iff (m : Array (κ × β)) (k : κ) : Rs.mapHas m k = (Rs.mapGet m k).isSome := by
  rw [get_list, Option.isSome_map]
  unfold Rs.mapHas
  rw [Bool.eq_iff_iff, ← Array.any_toList, List.any_eq_true, List.find?_isSome]

end maps

/-! ## The chunks in memory -/

theorem get_eq (c : ChunkCache) (u : String) (i : Int) :
    c.get (α := α) u i = (Rs.mapGet c.chunks u).bind fun f => Rs.mapGet f i := by
  unfold ChunkCache.get
  cases Rs.mapGet c.chunks u with
  | none => rfl
  | some f => exact Option.map_id'

theorem forget_fields (c : ChunkCache) (url : String) :
    (c.forget_chunks (α := α) url).chunks = Rs.mapDel c.chunks url ∧ (c.forget_chunks (α := α) url).properties = c.properties := by
  unfold ChunkCache.forget_chunks
  simp only [id_run, id_pure, id_bind]
  cases Rs.mapGet c.chunks url <;> exact ⟨rfl, rfl⟩

/-- Forgetting a file drops all its chunks and no chunk of another one. -/
theorem forget_get (c : ChunkCache) (url u : String) (i : Int) :
    (c.forget_chunks (α := α) url).get (α := α) u i = if u = url then none else c.get (α := α) u i := by
  rw [get_eq, get_eq, (forget_fields (α := α) c url).1, get_del]
  split <;> rfl

/-- New validators for a file drop its chunks, the same ones keep them; the other files keep theirs either way. -/
theorem m6_set_properties (c : ChunkCache) (url u : String) (now : Validators) (i : Int) :
    (c.set_properties (α := α) url now).get (α := α) u i =
        (if u = url ∧ Rs.mapGet c.properties url ≠ some now then none else c.get (α := α) u i) ∧
      Rs.mapGet (c.set_properties (α := α) url now).properties u = if u = url then some now else Rs.mapGet c.properties u := by
  unfold ChunkCache.set_properties
  simp only [id_run, id_pure]
  by_cases h : Rs.mapGet c.properties url = some now
  · rw [ite_eq_left h]
    refine ⟨by simp [h], ?_⟩
    split
    · next e => rw [e, h]
    · rfl
  · rw [ite_eq_right h]
    refine ⟨?_, ?_⟩
    · have := forget_get (α := α) c url u i
      rw [get_eq] at this ⊢
      simp only [ne_eq, h, not_false_eq_true, and_true]
      exact this
    · show Rs.mapGet (Rs.mapPut none (c.forget_chunks (α := α) url).properties url now) u = _
      rw [get_put, (forget_fields (α := α) c url).2]

/-- Storing data for a file touches no chunk of another one and no validators. -/
theorem m6_store_others (c : ChunkCache) (url u : String) (hu : u ≠ url) (first i : Int) (data : Array Int) :
    (c.store (α := α) url first data).get (α := α) u i = c.get (α := α) u i ∧
      (c.store (α := α) url first data).properties = c.properties := by
  have start : ∀ s : ChunkCache, s = (if ¬ Rs.mapHas c.chunks url = true then { c with chunks := Rs.mapPut none c.chunks url default } else c) →
      Rs.mapGet s.chunks u = Rs.mapGet c.chunks u ∧ s.properties = c.properties := by
    rintro s rfl
    by_cases h : Rs.mapHas c.chunks url = true
    · rw [ite_eq_right (not_not.2 h)]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_left h]; exact ⟨by simp only [get_put, hu, ite_false], rfl⟩
  rw [get_eq, get_eq]
  suffices h : Rs.mapGet (c.store (α := α) url first data).chunks u = Rs.mapGet c.chunks u ∧
      (c.store (α := α) url first data).properties = c.properties from ⟨by rw [h.1], h.2⟩
  unfold ChunkCache.store
  simp only [id_run, id_pure, id_bind]
  split <;>
  · refine array_inv _ _ _ (fun _ (s : ChunkCache) => Rs.mapGet s.chunks u = Rs.mapGet c.chunks u ∧ s.properties = c.properties)
      (fun s : ChunkCache => Rs.mapGet s.chunks u = Rs.mapGet c.chunks u ∧ s.properties = c.properties) ?_ (fun s h => h) ?_
    · first
      | exact ⟨by simp only [get_put, hu, ite_false], rfl⟩
      | exact ⟨rfl, rfl⟩
    · intro k hk s hs
      generalize (Array.mapIdx _ _)[k] = e
      obtain ⟨p, piece⟩ := e
      dsimp only
      split
      · right
        split <;> exact ⟨_, rfl, by simp only [get_put, hu, ite_false]; exact hs.1, hs.2⟩
      · exact Or.inl ⟨s, rfl, hs⟩

/-- One chunk stored is the one read back at that index; the other chunks of the file stay. -/
theorem m6_store_get (c : ChunkCache) (url : String) (first i : Int) (data : Array Int) (h0 : 0 < data.size)
    (h1 : data.size ≤ 16384) (hf : 0 ≤ first ∧ first ≤ 2 ^ 64 - 1) :
    (c.store (α := α) url first data).get (α := α) url i = if i = first then some data else c.get (α := α) url i := by
  have one : (Rs.chunksUp data (CHUNK_SIZE (α := α))).mapIdx (fun k x => ((k : Int), x)) = #[((0 : Int), data)] := by
    unfold Rs.chunksUp CHUNK_SIZE
    have : (data.size + (16384 : Int).toNat - 1) / (16384 : Int).toNat = 1 := by
      show (data.size + 16384 - 1) / 16384 = 1
      omega
    rw [this]
    have e : data.extract 0 16384 = data := by rw [Array.extract_eq_self_iff]; omega
    rw [show Array.range 1 = #[0] from rfl]
    simp [e]
  have cl : Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (first + 0)) = first := by unfold Rs.imax Rs.imin; omega
  rw [get_eq, get_eq]
  unfold ChunkCache.store
  simp only [id_run, id_pure, id_bind, one]
  have pos : (if (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 2 ^ 64 - 1 then (Except.ok 0 : Except Unit Int) else Except.error ()) = .ok 0 := by
    rw [ite_eq_left (by norm_num)]
  have fin : ∀ m : Array (String × Array (Int × Array Int)),
      ((Rs.mapGet (Rs.mapPut none m url (Rs.mapPut none ((Rs.mapGet m url).getD default) first data)) url).bind fun f => Rs.mapGet f i) =
        if i = first then some data else Rs.mapGet ((Rs.mapGet m url).getD default) i := by
    intro m
    rw [get_put, ite_eq_left rfl]
    exact get_put _ _ _ _
  have nil : Rs.mapGet (default : Array (Int × Array Int)) i = none := rfl
  by_cases hh : Rs.mapHas c.chunks url = true
  · rw [ite_eq_right (not_not.2 hh), ← Array.forIn_toList]
    simp only [List.forIn_cons, List.forIn_nil, pos, cl]
    rw [has_iff] at hh
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 hh
    have := fin c.chunks
    rw [hf] at this ⊢
    refine Eq.trans ?_ this
    simp only [Option.getD_some]
    cases Rs.mapGet f first <;> rfl
  · rw [ite_eq_left hh, ← Array.forIn_toList]
    simp only [List.forIn_cons, List.forIn_nil, pos, cl]
    have hn : Rs.mapGet c.chunks url = none := by rw [has_iff] at hh; simpa using hh
    have := fin (Rs.mapPut none c.chunks url default)
    have g : Rs.mapGet (Rs.mapPut none c.chunks url default) url = some default := by rw [get_put, ite_eq_left rfl]
    rw [g] at this ⊢
    rw [hn]
    refine Eq.trans ?_ (this.trans ?_)
    · cases Rs.mapGet ((some default : Option (Array (Int × Array Int))).getD default) first <;> rfl
    · rfl

/-! ## The file -/

/-- Letting the connection go keeps what is known of the file, and doing it twice is doing it once. -/
theorem m6_release (f : RemoteFile α) :
    (f.release).release = f.release ∧ f.release.handle = none ∧ f.release.last_downloaded = none ∧ f.release.blocks = 1 ∧
      f.release.total = f.total ∧ f.release.version = f.version ∧ f.release.changed = f.changed ∧ f.drop = f.release := by
  unfold RemoteFile.drop RemoteFile.release
  simp only [id_run, id_pure]
  cases f.handle <;> (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | rfl)

/-- The first short reply is only counted. From the second on, a file whose version is known is said to have changed. -/
theorem m6_short_reply (f : RemoteFile α) :
    f.short_reply.short_replies = f.short_replies + 1 ∧ f.short_reply.total = f.total ∧ f.short_reply.version = f.version ∧
      f.short_reply.changed = (f.changed || (decide (1 ≤ f.short_replies) && f.version.isSome)) := by
  unfold RemoteFile.short_reply
  simp only [id_run, id_pure]
  split
  · next h =>
    refine ⟨rfl, rfl, rfl, ?_⟩
    rcases h with h | h
    · have : ¬ 1 ≤ f.short_replies := by have : f.short_replies + 1 < 2 := h; omega
      simp [this]
    · have : f.version = none := by simpa using h
      simp [this]
  · next h =>
    rw [not_or] at h
    have h1 : 1 ≤ f.short_replies := by have : ¬ f.short_replies + 1 < 2 := h.1; omega
    have h2 : f.version.isSome = true := by have := h.2; revert this; cases f.version <;> simp
    have key : (f.changed || (decide (1 ≤ f.short_replies) && f.version.isSome)) = true := by simp [h1, h2]
    rw [key]
    simp only [ite_true, id_bind, id_run, id_pure]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (split <;> first | rfl | (split <;> first | rfl | (split <;> rfl)))

/-- Nothing is asked of the network for no byte, nor from the end of a file whose size is known. -/
theorem m6_read_at_nothing (f : RemoteFile α) (offset len : Int) (h : len = 0 ∨ ∃ n, f.total = some n ∧ n ≤ offset) :
    f.read_at offset len = .ok (#[], f) := by
  unfold RemoteFile.read_at
  by_cases h0 : len = 0
  · rw [ite_eq_left h0]; rfl
  · rw [ite_eq_right h0]
    rcases h with h | ⟨n, h, hn⟩
    · exact absurd h h0
    · simp only [h]
      rw [ite_eq_left hn]; rfl

/-- What a chunk in memory says: the bytes kept, when the validators in memory are those of the file; a refusal and
the new validators when they are others and the file had some. -/
theorem m6_cached (f : RemoteFile α) (i : Int) :
    (Rs.mapGet f.callbacks.chunks.properties f.url = f.version →
      f.cached i = .ok (f.callbacks.chunks.get (α := α) f.url i, f)) ∧
    ∀ known, Rs.mapGet f.callbacks.chunks.properties f.url = some known → f.version.isSome = true → f.version ≠ some known →
      f.cached i = .error (.ReadRange (f.url ++ ": changed")) := by
  have e : (Except.ok (f.callbacks.chunks) : Except Unit ChunkCache).toOption.getD default = f.callbacks.chunks := rfl
  unfold RemoteFile.cached
  simp only [e]
  constructor
  · intro h
    rw [h]
    cases f.version <;> simp <;> rfl
  · intro known h1 h2 h3
    rw [h1]
    simp only [ne_eq, h3, not_false_eq_true, ite_true, h2]
    rfl

/-! ## The reader -/

/-- A new reader starts at the first byte without a window. A window set is served from the position, never more bytes
than asked, and reading it does not move the reader. -/
theorem m6_window_read (r : RemoteReader α) (len : Int) (hl : 0 ≤ len) :
    (r.window = none → r.window_read len = (none, r)) ∧
    ∀ start bytes, r.window = some (start, bytes) → (r.window_read len).2 = r ∧
      ∃ served, (r.window_read len).1 = some served ∧ (served.size : Int) ≤ len ∧ served.size ≤ bytes.size ∧
        (start ≤ r.position → r.position - start ≤ bytes.size → bytes.size ≤ (2 ^ 64 - 1 : Int) →
          served = bytes.extract (r.position - start).toNat ((r.position - start).toNat + len.toNat)) := by
  constructor
  · intro h; unfold RemoteReader.window_read; simp only [h]; rfl
  · intro start bytes h
    unfold RemoteReader.window_read
    simp only [h, id_run, id_pure]
    refine ⟨trivial, _, rfl, ?_⟩
    generalize hf : ((Rs.checkedI 0 (2 ^ 64 - 1) (r.position - start)).bind fun offset =>
      (if 0 ≤ offset ∧ offset ≤ (2 ^ 64 - 1 : Int) then Except.ok offset else Except.error ()).toOption).getD (2 ^ 64 - 1) = k
    have hk : start ≤ r.position → r.position - start ≤ 2 ^ 64 - 1 → k = r.position - start := by
      intro h1 h2
      have c : 0 ≤ r.position - start ∧ r.position - start ≤ 2 ^ 64 - 1 := ⟨by omega, h2⟩
      rw [← hf]
      unfold Rs.checkedI
      rw [ite_eq_left c]
      show ((if 0 ≤ r.position - start ∧ r.position - start ≤ (2 ^ 64 - 1 : Int) then Except.ok (r.position - start) else Except.error ()).toOption).getD _ = _
      rw [ite_eq_left c]; rfl
    by_cases hc : k ≤ Int.ofNat bytes.size ∧ Int.ofNat bytes.size ≤ Int.ofNat bytes.size
    · rw [ite_eq_left hc]
      show ((Rs.slice (Rs.slice bytes k (Int.ofNat bytes.size)) 0 _).size : Int) ≤ len ∧ (Rs.slice (Rs.slice bytes k (Int.ofNat bytes.size)) 0 _).size ≤ bytes.size ∧
        (_ → _ → _ → Rs.slice (Rs.slice bytes k (Int.ofNat bytes.size)) 0 _ = _)
      unfold Rs.slice Rs.imin
      refine ⟨?_, ?_, ?_⟩
      · simp only [Array.size_extract]; simp; omega
      · simp only [Array.size_extract]; omega
      · intro h1 h2 h3
        rw [hk h1 (by omega)]
        apply Array.ext
        · simp only [Array.size_extract]; simp; omega
        · intro i _ _; simp
    · rw [ite_eq_right hc]
      refine ⟨by simpa using hl, Nat.zero_le _, fun h1 h2 h3 => absurd ⟨?_, le_refl _⟩ hc⟩
      rw [hk h1 (by omega)]; simpa using h2

theorem m6_reader (g : Gen.grid_file.GridFile α) (start : Int) (bytes : Array Int) :
    (RemoteReader.new g).position = 0 ∧ (RemoteReader.new g).window = none ∧
      ((RemoteReader.new g).set_window start bytes).window = some (start, bytes) ∧
      ((RemoteReader.new g).set_window start bytes).position = 0 := ⟨rfl, rfl, rfl, rfl⟩

end ProjModel.M6Chunks

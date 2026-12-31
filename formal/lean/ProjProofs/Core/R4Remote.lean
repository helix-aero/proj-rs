import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjProofs.Core.M6Chunks
import ProjModel.Gen.network_chunks.s05
import ProjModel.Gen.grid_file.s03
import ProjModel.Gen.network_chunks.s04

/-! # `network_chunks`: which bytes a remote file gives -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.R4Remote

open Gen.network_chunks LotC

variable {α : Type} [Num α]

/-- Every byte of `d` is the byte of `C` at its place, the first one at `o`. -/
def At (C : Array Int) (o : Int) (d : Array Int) : Prop := ∀ i : Nat, i < d.size → d[i]? = C[o.toNat + i]?

/-- What the memory `c` holds for the address `u` are pieces of `C`, long or short, and the size it knows is the one of `C`. -/
def Good (C : Array Int) (u : String) (c : ChunkCache) : Prop :=
  (∀ i d, 0 ≤ i → c.get (α := α) u i = some d → At C (i * 16384) d) ∧ ∀ v, Rs.mapGet c.properties u = some v → v.size = C.size

/-- What the server, the memory and the base on the disk hold for this address are pieces of `C`, long or short. -/
structure Serves (f : RemoteFile α) (C : Array Int) : Prop where
  opened : ∀ o n r, f.callbacks.imp.open' f.url o n = .ok r → At C o r.data
  ranges : ∀ h o n d, f.callbacks.imp.read_range h o n = .ok d → At C o d
  told : ∀ h v t, f.callbacks.imp.header h "Content-Range" = some v → Gen.network.content_range_total (α := α) v = some t → t = C.size
  memory : Good (α := α) C f.url f.callbacks.chunks
  disk : ∀ s d i x, f.disk = some s → Gen.network_cache.DiskChunkCache.open' (α := α) s.path = some d → d.chunk f.url i = some x → At C (i * 16384) x
  size : (C.size : Int) ≤ 2 ^ 63

/-- The same address, the same server and the same base, the size of `C` when one is known, and in memory pieces of `C` only. -/
structure Same (f : RemoteFile α) (C : Array Int) (g : RemoteFile α) : Prop where
  imp : g.callbacks.imp = f.callbacks.imp
  url : g.url = f.url
  disk : g.disk = f.disk
  memory : Good (α := α) C f.url g.callbacks.chunks
  total : ∀ t, g.total = some t → t = C.size

theorem Same.serves {f g : RemoteFile α} {C : Array Int} (h : Same f C g) (s : Serves f C) : Serves g C := by
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  obtain ⟨a, b, c, d, e, k⟩ := s
  exact ⟨by rw [h1, h2]; exact a, by rw [h1]; exact b, by rw [h1]; exact c, by rw [h2]; exact h4, by rw [h2, h3]; exact e, k⟩

theorem Same.trans {f g k : RemoteFile α} {C : Array Int} (h : Same f C g) (h' : Same g C k) : Same f C k :=
  ⟨h'.imp.trans h.imp, h'.url.trans h.url, h'.disk.trans h.disk, h.url ▸ h'.memory, h'.total⟩

theorem Same.self {f : RemoteFile α} {C : Array Int} (h : Serves f C) (ht : ∀ t, f.total = some t → t = C.size) : Same f C f :=
  ⟨rfl, rfl, rfl, h.memory, ht⟩

theorem at_empty (C : Array Int) (o : Int) : At C o #[] := by intro i hi; simp at hi

theorem at_slice {C d : Array Int} {o : Int} (h : At C o d) (n : Int) : At C o (Rs.slice d 0 n) := by
  intro i hi
  simp only [Rs.slice, Array.size_extract] at hi
  have := h i (by omega)
  rw [← this]
  simp only [Rs.slice, Array.getElem?_extract]
  simp; omega

theorem store_properties (c : ChunkCache) (url : String) (first : ℤ) (data : Array ℤ) :
    (c.store (α := α) url first data).properties = c.properties := by
  refine (M6Chunks.m6_store_others (α := α) c url (url ++ "x") ?_ first 0 data).2
  intro h
  have := congrArg String.length h
  simp at this

theorem at_extract {C d : Array Int} {o : Int} (h : At C o d) (h0 : 0 ≤ o) (a b : Nat) : At C (o + a) (d.extract a b) := by
  intro i hi
  rw [Array.size_extract] at hi
  rw [Array.getElem?_extract, ite_eq_left hi, h (a + i) (by omega)]
  congr 1; omega

/-- Pieces of `C` put in memory at their place leave pieces of `C` there. -/
theorem good_store {C : Array Int} {u : String} {c : ChunkCache} (h : Good (α := α) C u c) (hC : (C.size : Int) ≤ 2 ^ 63)
    (first : Int) (h0 : 0 ≤ first) (data : Array Int) (hd : At C (first * 16384) data) : Good (α := α) C u (c.store (α := α) u first data) := by
  refine ⟨?_, by rw [store_properties]; exact h.2⟩
  have put : ∀ (m : Array (String × Array (Int × Array Int))) (k i : Int) (x : Array Int),
      ((Rs.mapGet (Rs.mapPut none m u (Rs.mapPut none ((Rs.mapGet m u).getD default) k x)) u).bind fun f => Rs.mapGet f i) =
        if i = k then some x else (Rs.mapGet m u).bind fun f => Rs.mapGet f i := by
    intro m k i x
    rw [M6Chunks.get_put, ite_eq_left rfl]
    refine (M6Chunks.get_put _ _ _ _).trans ?_
    split
    · rfl
    · cases Rs.mapGet m u <;> rfl
  suffices k : ∀ i d, 0 ≤ i → ((Rs.mapGet (c.store (α := α) u first data).chunks u).bind fun f => Rs.mapGet f i) = some d → At C (i * 16384) d by
    intro i d hi hg; rw [M6Chunks.get_eq] at hg; exact k i d hi hg
  have hc : ∀ i d, 0 ≤ i → ((Rs.mapGet c.chunks u).bind fun f => Rs.mapGet f i) = some d → At C (i * 16384) d := by
    intro i d hi hg; rw [← M6Chunks.get_eq (α := α)] at hg; exact h.1 i d hi hg
  unfold ChunkCache.store
  simp only [id_run, id_pure, id_bind]
  split <;>
  · refine array_inv _ _ _ (fun _ (s : ChunkCache) => ∀ i d, 0 ≤ i → ((Rs.mapGet s.chunks u).bind fun f => Rs.mapGet f i) = some d → At C (i * 16384) d)
      (fun s : ChunkCache => ∀ i d, 0 ≤ i → ((Rs.mapGet s.chunks u).bind fun f => Rs.mapGet f i) = some d → At C (i * 16384) d) ?_ (fun s h => h) ?_
    · first
      | exact hc
      | (intro i d hi hg
         rw [M6Chunks.get_put, ite_eq_left rfl] at hg
         cases hg)
    · intro k hk s hs
      rw [Array.size_mapIdx] at hk
      rw [Array.getElem_mapIdx]
      dsimp only
      have hk' : k * 16384 < data.size := by
        unfold Rs.chunksUp at hk
        simp only [CHUNK_SIZE, Array.size_map, Array.size_range] at hk
        have : (16384 : Int).toNat = 16384 := rfl
        rw [this] at hk
        omega
      have hl := hd (k * 16384) hk'
      rw [Array.getElem?_eq_getElem hk'] at hl
      have hl2 := (Array.getElem?_eq_some_iff.1 hl.symm).1
      have piece : At C ((first + k) * 16384) ((Rs.chunksUp data (CHUNK_SIZE (α := α)))[k]) := by
        have q := at_extract hd (by omega) (k * 16384) ((k + 1) * 16384)
        rw [show first * 16384 + ((k * 16384 : ℕ) : Int) = (first + k) * 16384 by push_cast; ring] at q
        have e : (Rs.chunksUp data (CHUNK_SIZE (α := α)))[k] = data.extract (k * 16384) ((k + 1) * 16384) := by
          simp only [Rs.chunksUp, CHUNK_SIZE, Array.getElem_map, Array.getElem_range]; rfl
        rw [e]; exact q
      generalize (Rs.chunksUp data (CHUNK_SIZE (α := α)))[k] = x at piece
      rw [ite_eq_left (show (0 : Int) ≤ (k : Int) ∧ (k : Int) ≤ 2 ^ 64 - 1 by omega)]
      dsimp only
      rw [show Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (first + (k : Int))) = first + k by simp only [Rs.imax, Rs.imin]; omega]
      right
      have fin : ∀ i d, 0 ≤ i → ((Rs.mapGet (Rs.mapPut none s.chunks u (Rs.mapPut none ((Rs.mapGet s.chunks u).getD default) (first + k) x)) u).bind
          fun f => Rs.mapGet f i) = some d → At C (i * 16384) d := by
        intro i d hi hg
        rw [put] at hg
        split at hg
        · next e => cases hg; rw [e]; exact piece
        · exact hs i d hi hg
      split <;> exact ⟨_, rfl, fin⟩

theorem good_trim {C : Array Int} {u : String} {c : ChunkCache} (h : Good (α := α) C u c) : Good (α := α) C u (c.trim (α := α)) := by
  unfold ChunkCache.trim
  simp only [id_run, id_pure]
  split
  · refine ⟨fun i d _ hg => ?_, h.2⟩
    rw [M6Chunks.get_eq] at hg; cases hg
  · exact h

theorem good_set {C : Array Int} {u : String} {c : ChunkCache} (h : Good (α := α) C u c) (v : Validators) (hv : v.size = C.size) :
    Good (α := α) C u (c.set_properties (α := α) u v) := by
  refine ⟨fun i d hi hg => ?_, fun w hw => ?_⟩
  · rw [(M6Chunks.m6_set_properties c u u v i).1] at hg
    split at hg
    · cases hg
    · exact h.1 i d hi hg
  · rw [(M6Chunks.m6_set_properties (α := α) c u u v 0).2, ite_eq_left rfl] at hw
    cases hw; exact hv

/-- What the disk brings in memory are pieces of `C`. -/
theorem good_load {f : RemoteFile α} {C : Array Int} (s : Serves f C) (a b : Int) (h0 : 0 ≤ a) : Good (α := α) C f.url (f.load_from_disk a b) := by
  have g : Good (α := α) C f.url f.cache := s.memory
  unfold RemoteFile.load_from_disk
  simp only [id_run, id_pure, id_bind, ite_true]
  split
  swap
  · exact g
  next settings hs =>
  split
  swap
  · exact g
  next known hk =>
  split
  · exact g
  split
  swap
  · exact g
  next disk hd =>
  split
  · exact g
  refine array_inv _ _ _ (fun _ (c : ChunkCache) => Good (α := α) C f.url c) (fun c : ChunkCache => Good (α := α) C f.url c) g (fun c h => h) ?_
  intro i hi c hc
  right
  have hm := Array.getElem_mem hi
  generalize ((Rs.rangeI a (b + 1)).filter _)[i] = j at hm
  have hj : 0 ≤ j := by
    have := (Array.mem_filter.1 hm).1
    unfold Rs.rangeI at this
    simp only [Array.mem_map] at this
    obtain ⟨n, _, e⟩ := this
    omega
  split
  · next x hx =>
    split
    · exact ⟨_, rfl, good_store hc s.size j hj x (s.disk _ _ _ _ hs hd hx)⟩
    · exact ⟨_, rfl, hc⟩
  · exact ⟨_, rfl, hc⟩

theorem good_keep {f : RemoteFile α} {C : Array Int} (s : Serves f C) (low : Int) (h0 : 0 ≤ low) (d : Array Int) (hd : At C (low * 16384) d) :
    Good (α := α) C f.url (f.keep low d).1 := by
  unfold RemoteFile.keep
  simp only [id_run, id_pure]
  split
  · exact s.memory
  · exact good_store s.memory s.size low h0 d hd

theorem observe_same (f g : RemoteFile α) (C : Array Int) (h : Gen.network.NetworkHandle) (sv : Serves f C) (s : Same f C g) :
    Same f C (g.observe h) ∧ (g.total.isSome = true → (g.observe h).total.isSome = true) := by
  have sg := s.serves sv
  unfold RemoteFile.observe
  simp only [id_run, id_pure, ite_true, ite_self]
  split
  · next size hs =>
    have e : size = C.size := by
      obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 hs
      exact sg.told _ _ _ h1 h2
    have q : ∀ t, some size = some t → t = (C.size : Int) := by rintro t ⟨⟩; exact e
    have gs := fun v : Validators => fun hv : v.size = C.size => good_set (α := α) s.memory v hv
    rw [← s.url] at gs
    split
    · exact ⟨⟨s.imp, s.url, s.disk, s.memory, q⟩, fun _ => rfl⟩
    · split <;> exact ⟨⟨s.imp, s.url, s.disk, s.url ▸ gs _ e, q⟩, fun _ => rfl⟩
  · exact ⟨s, id⟩

/-- What one request gives: the bytes of `C` from the first chunk asked on. -/
theorem r4_fetch (f g : RemoteFile α) (C : Array Int) (low high : Int) (d : Array Int) (sv : Serves f C)
    (hl0 : 0 ≤ low) (hl1 : low ≤ 2 ^ 49) (s0 : Same f C f) (h : f.fetch low high = .ok (d, g)) :
    At C (low * 16384) d ∧ Same f C g := by
  unfold RemoteFile.fetch at h
  extract_lets s1 chunk start needed c0 t4 j4 j3 j2 fa fb at h
  have hc : chunk = 16384 := by show chunk_bytes (α := α) = 16384; rfl
  have hst : low * 16384 = start := by simp only [start, hc, Rs.imax, Rs.imin]; omega
  rw [hst]
  have q4 : ∀ s : RemoteFile α, Same f C s → j4 () s = .ok (d, g) →
      At C start d ∧ Same f C g := by
    intro s hb1 h
    unfold j4 at h
    beta_reduce at h
    extract_lets high' stop size k at h
    split at h
    · cases h; exact ⟨at_empty _ _, hb1⟩
    · have qk : ∀ (s' : RemoteFile α) (t : Gen.network.NetworkHandle × Array Int), Same f C s' →
          At C start t.2 → k () s' t = .ok (d, g) → At C start d ∧ Same f C g := by
        intro s' t e1 e3 h
        unfold k at h
        beta_reduce at h
        obtain ⟨hd, data⟩ := t
        dsimp (config := { zeta := false }) only at h
        extract_lets dat first m cut sr1 sr2 at h
        have qm : ∀ (u : RemoteFile α) (x : Array Int), Same f C u → u.total = s'.total → At C start x →
            m () u x = .ok (d, g) → At C start d ∧ Same f C g := by
          intro u x f1 f2 f3 h
          unfold m at h
          beta_reduce at h
          extract_lets v w tot fin1 fin2 rel at h
          obtain ⟨o1, o2⟩ := observe_same f v C hd sv ⟨f1.imp, f1.url, f1.disk, f1.memory, f1.total⟩
          have qf : ∀ w' : RemoteFile α, Same f C w' → fin1 () w' = .ok (d, g) →
              At C start d ∧ Same f C g := by
            intro w' g1 h
            cases h
            refine ⟨f3, ⟨g1.imp, g1.url, g1.disk, ?_, g1.total⟩⟩
            have := good_keep (g1.serves sv) low hl0 _ (by rw [hst]; exact f3)
            rw [g1.url] at this
            exact this
          have qg : w.total.isSome = true → fin2 () w = .ok (d, g) → At C start d ∧ Same f C g := by
            intro hw h
            unfold fin2 at h
            beta_reduce at h
            split at h
            · next c => rw [Option.isNone_iff_eq_none.1 c.1] at hw; cases hw
            · exact qf _ o1 h
          clear_value fin2
          split at h
          · cases h
          · next c =>
            refine qg ?_ h
            rw [not_and_or] at c
            rcases c with c | c
            · apply o2
              show u.total.isSome = true
              rw [f2]
              revert c; show ¬ s'.total.isNone = true → _
              cases s'.total <;> simp
            · revert c; cases w.total <;> simp
        clear_value m
        split at h
        · extract_lets wanted at h
          split at h
          · split at h
            · cases h
            · exact qm _ _ e1 rfl (at_slice e3 _) h
          · exact qm _ _ e1 rfl e3 h
        · exact qm _ _ e1 rfl e3 h
      clear_value k
      split at h
      · obtain ⟨a, ha, h⟩ := bind_eq_ok h
        exact qk _ (_, a) hb1 ((hb1.serves sv).ranges _ _ _ _ ha) h
      · obtain ⟨a, ha, h⟩ := bind_eq_ok h
        refine qk _ (a.handle, a.data) ?_ ((hb1.serves sv).opened start size a ha) h; exact ⟨hb1.imp, hb1.url, hb1.disk, hb1.memory, hb1.total⟩
  clear_value j4
  have q3 : ∀ s : RemoteFile α, Same f C s → j3 () s = .ok (d, g) →
      At C start d ∧ Same f C g := by
    intro s hb1 h
    unfold j3 at h
    beta_reduce at h
    split at h
    · refine q4 _ ?_ h; exact ⟨hb1.imp, hb1.url, hb1.disk, hb1.memory, hb1.total⟩
    · refine q4 _ ?_ h; exact ⟨hb1.imp, hb1.url, hb1.disk, hb1.memory, hb1.total⟩
  have q2 : ∀ s : RemoteFile α, Same f C s → j2 () s = .ok (d, g) →
      At C start d ∧ Same f C g := by
    clear_value j3
    intro s hb1 h
    unfold j2 at h
    beta_reduce at h
    extract_lets v at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    have inv : Same f C r.1 := by
      refine array_inv_e _ (v, c0) r _ (fun _ s => Same f C s.1) (fun s => Same f C s.1) ⟨hb1.imp, hb1.url, hb1.disk, hb1.memory, hb1.total⟩ (fun _ h => h) ?_ hr
      intro i hi s' t' hp h
      dsimp only at h
      have m := good_load (hp.serves sv) (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (low + (Rs.rangeI 1 (Rs.imin v.blocks (MAX_CHUNKS (α := α))))[i])))
        (Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (low + (Rs.rangeI 1 (Rs.imin v.blocks (MAX_CHUNKS (α := α))))[i]))) (by simp only [Rs.imax]; omega)
      rw [hp.url] at m
      split at h <;> (cases h; exact ⟨hp.imp, hp.url, hp.disk, m, hp.total⟩)
    dsimp only at h
    split at h
    · refine q3 _ ?_ h; exact ⟨inv.imp, inv.url, inv.disk, inv.memory, inv.total⟩
    · refine q3 _ ?_ h; exact ⟨inv.imp, inv.url, inv.disk, inv.memory, inv.total⟩
  clear_value j2
  split at h
  · split at h
    · refine q2 _ ?_ h; exact ⟨rfl, rfl, rfl, s0.memory, s0.total⟩
    · refine q2 _ ?_ h; exact ⟨rfl, rfl, rfl, s0.memory, s0.total⟩
  · refine q2 _ ?_ h; exact ⟨rfl, rfl, rfl, s0.memory, s0.total⟩

theorem cached_ok (f g : RemoteFile α) (C : Array Int) (i : Int) (p : Option (Array Int)) (sv : Serves f C) (s0 : Same f C f)
    (h : f.cached i = .ok (p, g)) : p = ChunkCache.get (α := α) f.callbacks.chunks f.url i ∧ Same f C g := by
  unfold RemoteFile.cached at h
  extract_lets s1 shared cache j at h
  have qj : ∀ s : RemoteFile α, Same f C s → j () s = .ok (p, g) →
      p = ChunkCache.get (α := α) f.callbacks.chunks f.url i ∧ Same f C g := by
    intro s h1 h
    cases h
    refine ⟨?_, h1⟩
    show Option.map (fun x => x) (ChunkCache.get (α := α) f.callbacks.chunks g.url i) = _
    rw [h1.url]; simp
  clear_value j
  split at h
  · next v hv =>
    have e : ∀ t, some v.size = some t → t = (C.size : Int) := by rintro t ⟨⟩; exact sv.memory.2 v hv
    split at h
    · dsimp only at h
      split at h
      · cases h
      · refine qj _ ?_ h; exact ⟨rfl, rfl, rfl, s0.memory, e⟩
    · exact qj _ s0 h
  · exact qj _ s0 h

theorem len_le (d : Array Int) : len_u64 (α := α) d ≤ d.size := by
  unfold len_u64
  split
  · exact le_refl _
  · next h => have : 0 ≤ Int.ofNat d.size := Int.natCast_nonneg _; rw [not_and] at h; have := h this; simp only [Int.ofNat_eq_natCast] at this; show (2 ^ 64 - 1 : Int) ≤ _; omega

theorem at_append {C d e : Array Int} {o : Int} (h0 : 0 ≤ o) (h : At C o d) (h' : At C (o + d.size) e) : At C o (d ++ e) := by
  intro i hi
  rw [Array.size_append] at hi
  rw [Array.getElem?_append]
  split
  · next c => exact h i c
  · next c =>
    rw [h' (i - d.size) (by omega)]
    congr 1; omega

theorem at_piece {C d : Array Int} {o k n : Int} (h0 : 0 ≤ o) (hk : 0 ≤ k) (h : At C o d) : At C (o + k) (Rs.slice d k (k + n)) := by
  intro i hi
  simp only [Rs.slice, Array.size_extract] at hi
  have := h (k.toNat + i) (by omega)
  simp only [Rs.slice, Array.getElem?_extract]
  rw [ite_eq_left (by omega), this]
  congr 1; omega

theorem loop_keep {σ ε : Type} (l : Std.Legacy.Range) (f : ℕ → σ → Except ε (ForInStep σ)) (P : σ → Prop)
    (step : ∀ a s r, P s → f a s = .ok r → ∃ s', (r = .yield s' ∨ r = .done s') ∧ P s') (s r : σ) (hs : P s)
    (h : forIn l s f = .ok r) : P r := by
  refine (LotA.range_inv l f P P ?_ ?_ s r hs h).elim id id
  · intro a s s' hs h
    obtain ⟨x, h1, h2⟩ := step a s _ hs h
    rcases h1 with h1 | h1 <;> cases h1; exact h2
  · intro a s s' hs h
    obtain ⟨x, h1, h2⟩ := step a s _ hs h
    rcases h1 with h1 | h1 <;> cases h1; exact h2

/-- Where a reading stands: `L` bytes are to be given in all. -/
structure Going (f : RemoteFile α) (C : Array Int) (o L : Int) (s : RemoteFile α × Int × Array Int × Int) : Prop where
  same : Same f C s.1
  left : 0 ≤ s.2.1
  size : s.2.2.1.size + s.2.1 = L
  place : s.2.2.2 = o + s.2.2.1.size
  bytes : At C o s.2.2.1

/-- Reading a file of the network by pieces: when what the server answers and what is in memory are pieces of the content
`C`, long or short, and the size told is its size, each byte given is the one of `C` at its place; never more than asked, nor
past the end of the file when its size is known. -/
theorem r4_read_at (f g : RemoteFile α) (C : Array Int) (o n : Int) (b : Array Int) (sv : Serves f C) (h0 : 0 ≤ o) (hn : 0 ≤ n)
    (hb : o + n ≤ 2 ^ 63) (ss : Same f C f) (h : f.read_at o n = .ok (b, g)) :
    At C o b ∧ b.size ≤ n ∧ (∀ t, f.total = some t → (b.size : Int) ≤ max 0 (t - o)) ∧ Same f C g := by
  unfold RemoteFile.read_at at h
  extract_lets s0 left0 k0 k1 k2 t5 u chunk out0 at0 t6 jp at h
  have hu : Same f C u := ⟨rfl, rfl, rfl, good_trim sv.memory, ss.total⟩
  have hc : chunk = 16384 := rfl
  have qj : ∀ L : Int, 0 ≤ L → L ≤ n → jp () L = .ok (b, g) → At C o b ∧ (b.size : Int) ≤ L ∧ Same f C g := by
    intro L hL1 hL2 h
    unfold jp at h
    obtain ⟨st, hst, h⟩ := bind_eq_ok h
    cases h
    have fin : Going f C o L st := by
      refine loop_keep _ _ (Going f C o L) ?_ _ _ ?_ hst
      swap
      · exact ⟨hu, hL1, by simp [out0], by simp [out0, at0], at_empty _ _⟩
      · intro a s r hs h
        obtain ⟨u, left, out, at'⟩ := s
        obtain ⟨k1, k3, k4, k5, k6⟩ := hs
        dsimp only at k1 k3 k4 k5 k6
        beta_reduce at h
        extract_lets u0 r1 left1 r2 out1 at1 index cb u1 last skip jq jr at h
        split at h
        · cases h; exact ⟨_, .inr rfl, k1, k3, k4, k5, k6⟩
        next hl =>
        have hl : 0 < left := by simpa [left1, r1] using hl
        have a1 : at1 = o + out.size := k5
        have hs : (0 : Int) ≤ out.size := Int.natCast_nonneg _
        have hi : index = at1 / 16384 := by
          show Int.tdiv at1 chunk = _
          rw [hc, Int.tdiv_eq_ediv_of_nonneg (by omega)]
        have ku : Same f C u1 := by
          refine ⟨k1.imp, k1.url, k1.disk, ?_, k1.total⟩
          have := good_load (k1.serves sv) index index (by omega)
          rw [k1.url] at this
          exact this
        obtain ⟨⟨p, _⟩, hp, h⟩ := bind_eq_ok h
        obtain ⟨p1, p2⟩ := cached_ok _ _ C _ _ (ku.serves sv) (Same.self (ku.serves sv) ku.total) hp
        have kv := ku.trans p2
        dsimp (config := { zeta := false }) only at h
        extract_lets u3 at h
        have fetched : ∀ (v v' : RemoteFile α) (d : Array Int), Same f C v → v.fetch index last = .ok (d, v') →
            At C (index * 16384) d ∧ Same f C v' := by
          intro v v' d hv hd
          have ft := r4_fetch _ v' C _ _ d (hv.serves sv) (by omega) (by omega) (Same.self (hv.serves sv) hv.total) hd
          exact ⟨ft.1, hv.trans ft.2⟩
        have qt : ∀ (u' : RemoteFile α) (region : Array Int), Same f C u' →
            At C (index * 16384) region → jq () u' region = .ok r → ∃ s', (r = .yield s' ∨ r = .done s') ∧ Going f C o L s' := by
          intro u' region e1 e4 h
          unfold jq at h
          extract_lets available count at2 left2 at h
          have hsk : skip = at1 - index * 16384 := by show at1 - index * chunk = _; rw [hc]
          have hln : len_u64 (α := α) region ≤ region.size := len_le region
          split at h
          · cases h; exact ⟨_, .inr rfl, e1, k3, k4, k5, k6⟩
          next hav =>
          have c1 : 0 < count ∧ count ≤ left ∧ skip + count ≤ region.size := by
            have : count = min left available := rfl
            have hv : available = max 0 (min (2 ^ 64 - 1) (len_u64 (α := α) region - skip)) := rfl
            omega
          rw [ite_eq_left (by omega), ite_eq_left (by omega)] at h
          dsimp (config := { zeta := false }) only at h
          extract_lets out2 at h
          have good : Going f C o L (u', left2, out2, at2) := by
            have hz : ((Rs.slice region skip (skip + count)).size : Int) = count := by
              simp only [Rs.slice, Array.size_extract]; omega
            have pc := at_piece (n := count) (by omega) (by omega) e4 (k := skip)
            rw [show index * 16384 + skip = o + out.size by omega] at pc
            refine ⟨e1, ?_, ?_, ?_, at_append h0 k6 pc⟩
            · show 0 ≤ left - count; omega
            · show ((out ++ Rs.slice region skip (skip + count)).size : Int) + (left - count) = L
              rw [Array.size_append]; push_cast; omega
            · show at1 + count = o + ((out ++ Rs.slice region skip (skip + count)).size : Int)
              rw [Array.size_append]; push_cast; omega
          split at h
          · cases h; exact ⟨_, .inr rfl, good⟩
          · cases h; exact ⟨_, .inl rfl, good⟩
        clear_value jq
        have qq : ∀ (u' : RemoteFile α) (region : Array Int), Same f C u' →
            At C (index * 16384) region → jr () u' region = .ok r → ∃ s', (r = .yield s' ∨ r = .done s') ∧ Going f C o L s' := by
          intro u' region e1 e4 h
          unfold jr at h
          extract_lets region0 at h
          split at h
          · obtain ⟨⟨d, v⟩, hd, h⟩ := bind_eq_ok h
            have := fetched _ v d e1 hd
            exact qt _ _ this.2 this.1 h
          · exact qt _ _ e1 e4 h
        clear_value jr
        split at h
        · next piece =>
          have := (ku.serves sv).memory.1 index piece (by omega) p1.symm
          exact qq _ _ kv this h
        · obtain ⟨⟨d, v⟩, hd, h⟩ := bind_eq_ok h
          have := fetched _ v d kv hd
          exact qq _ _ this.2 this.1 h
    exact ⟨fin.bytes, by have := fin.size; have := fin.left; omega, fin.same⟩
  clear_value jp
  have hl0 : left0 = n := by
    simp only [left0]; rw [ite_eq_left (by omega)]
    show min n (2 ^ 64 - 1 - o) = n
    omega
  split at h
  · have h : (#[], f) = (b, g) := Except.ok.inj h
    cases h
    exact ⟨at_empty _ _, by simpa using hn, fun t _ => by simp, ss⟩
  split at h
  · next total ht =>
    have ht : f.total = some total := ht
    split at h
    · have h : (#[], f) = (b, g) := Except.ok.inj h
      cases h
      exact ⟨at_empty _ _, by simpa using hn, fun t _ => by simp, ss⟩
    · have := qj (min n (total - o)) (by omega) (by omega) (by rw [← hl0]; exact h)
      refine ⟨this.1, by omega, fun t h => ?_, this.2.2⟩
      rw [ht] at h; cases h; omega
  · next ht =>
    have := qj n hn le_rfl (by rw [← hl0]; exact h)
    exact ⟨this.1, this.2.1, fun t h => absurd h (ht t), this.2.2⟩

theorem at_whole {C b : Array Int} (h : At C 0 b) (hs : (b.size : Int) = C.size) : b = C := by
  refine Array.ext_getElem? fun i => ?_
  by_cases c : i < b.size
  · have := h i c; simpa using this
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

theorem release_same (f : RemoteFile α) : f.release.callbacks = f.callbacks ∧ f.release.url = f.url ∧ f.release.disk = f.disk ∧ f.release.total = f.total := by
  unfold RemoteFile.release
  simp only [id_run, id_pure]
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- The first chunk of a file, asked for or found: pieces of `C` from its first byte on, 16384 bytes at most. -/
theorem r4_first_chunk (f g : RemoteFile α) (C b : Array Int) (sv : Serves f C) (ss : Same f C f) (h : f.first_chunk = .ok (b, g)) :
    At C 0 b ∧ b.size ≤ 16384 ∧ Same f C g := by
  unfold RemoteFile.first_chunk at h
  extract_lets s0 k0 k1 k2 cb u cb' u1 t3 jp at h
  have hu : Same f C u := ⟨rfl, rfl, rfl, good_trim sv.memory, ss.total⟩
  have ku : Same f C u1 := ⟨rfl, rfl, rfl, good_load (hu.serves sv) 0 0 le_rfl, ss.total⟩
  obtain ⟨⟨p, _⟩, hp, h⟩ := bind_eq_ok h
  obtain ⟨p1, p2⟩ := cached_ok _ _ C _ _ (ku.serves sv) (Same.self (ku.serves sv) ku.total) hp
  have kv := ku.trans p2
  have fin : ∀ (v : RemoteFile α) (d : Array Int), Same f C v → At C 0 d → jp () v d = .ok (b, g) → At C 0 b ∧ b.size ≤ 16384 ∧ Same f C g := by
    intro v d hv hd h
    cases h
    refine ⟨at_slice hd _, ?_, hv⟩
    simp only [Rs.slice, CHUNK_SIZE, Array.size_extract]
    omega
  clear_value jp
  dsimp only at h
  split at h
  · next piece =>
    refine fin _ _ kv ?_ h
    simpa using (ku.serves sv).memory.1 0 piece le_rfl p1.symm
  · obtain ⟨⟨d, v⟩, hd, h⟩ := bind_eq_ok h
    have ft := r4_fetch _ v C _ _ d (kv.serves sv) le_rfl (by norm_num) (Same.self (kv.serves sv) kv.total) hd
    exact fin _ _ (kv.trans ft.2) (by simpa using ft.1) h

theorem whole_once (f : RemoteFile α) (C : Array Int) (m : Int) (sv : Serves f C) (ss : Same f C f) :
    Same f C (f.read_whole_once m).2 ∧ ∀ b, (f.read_whole_once m).1 = some b → b = C := by
  have hsz : (0 : Int) ≤ C.size := Int.natCast_nonneg _
  have hC := sv.size
  unfold RemoteFile.read_whole_once
  simp only [id_run, id_pure]
  cases h1 : f.first_chunk with
  | error e => exact ⟨ss, fun b h => by cases h⟩
  | ok r =>
    obtain ⟨b1, g1⟩ := r
    have k1 := (r4_first_chunk f g1 C b1 sv ss h1).2.2
    dsimp only [Except.map, Except.toOption]
    cases ht : g1.total with
    | none => exact ⟨k1, fun b h => by cases h⟩
    | some n =>
      have hn : n = C.size := k1.total n ht
      dsimp only
      split
      · exact ⟨k1, fun b h => by cases h⟩
      · rw [ite_eq_left (by omega)]
        dsimp only
        cases h2 : g1.read_at 0 n with
        | error e => exact ⟨k1, fun b h => by cases h⟩
        | ok r =>
          obtain ⟨b2, g2⟩ := r
          have k2 := r4_read_at g1 g2 C 0 n b2 (k1.serves sv) le_rfl (by omega) (by omega) (Same.self (k1.serves sv) k1.total) h2
          refine ⟨k1.trans k2.2.2.2, fun b h => ?_⟩
          dsimp only at h
          split at h
          · next c =>
            have e : b2 = b := Option.some.inj h
            rw [← e]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at c
            have := len_le (α := α) b2
            exact at_whole k2.1 (by omega)
          · cases h

/-- A file of the network read as a whole is the file, byte for byte: when what the server answers and what is in memory are
pieces of the content `C`, long or short, and the size told is its size, `read_whole` gives `C` or nothing. -/
theorem r4_read_whole (f : RemoteFile α) (C b : Array Int) (m : Int) (sv : Serves f C) (ss : Same f C f)
    (h : (f.read_whole m).1 = some b) : b = C := by
  unfold RemoteFile.read_whole at h
  simp only [id_run, id_pure, id_bind] at h
  generalize hr : (forIn (Rs.rangeI 0 (MAX_WHOLE_READS (α := α))) ((none, f) : Option (Option (Array Int) × RemoteFile α) × RemoteFile α) _ : Id _) = r at h
  have q : ∀ x, r.1 = some x → ∀ b, x.1 = some b → b = C := by
    rw [← hr]
    refine LotC.array_inv (Rs.rangeI 0 (MAX_WHOLE_READS (α := α))) _ _
      (fun _ (s : Option (Option (Array Int) × RemoteFile α) × RemoteFile α) => s.1 = none ∧ Same f C s.2)
      (fun (s : Option (Option (Array Int) × RemoteFile α) × RemoteFile α) => ∀ x, s.1 = some x → ∀ b, x.1 = some b → b = C) ⟨rfl, ss⟩
      (fun s hs x hx => by rw [hs.1] at hx; cases hx) ?_
    intro i hi s hs
    obtain ⟨w1, w2⟩ := whole_once s.2 C m (hs.2.serves sv) (Same.self (hs.2.serves sv) hs.2.total)
    by_cases c : (s.2.read_whole_once m).2.changed = true
    · right; simp only [c, not_true_eq_false, ite_false]
      refine ⟨_, rfl, rfl, ?_⟩
      have := hs.2.trans w1
      have k := release_same (s.2.read_whole_once m).2
      exact ⟨(congrArg (fun c => c.imp) k.1).trans this.imp, k.2.1.trans this.url, k.2.2.1.trans this.disk, k.1 ▸ this.memory,
        fun t ht => this.total t (by rw [← k.2.2.2]; exact ht)⟩
    · left; simp only [c, not_false_eq_true, ite_true]
      refine ⟨_, rfl, ?_⟩
      intro x hx b hb
      cases hx
      exact w2 b hb
  cases hx : r.1 with
  | none => rw [hx] at h; cases h
  | some x => rw [hx] at h; simp only at h; exact q _ hx _ h

/-! ## A grid file, on the disk or on the network, and the reader of a TIFF -/

open Gen.grid_file in
/-- The content of a file is `C`: what is on the disk, or what the server and the memory hold. -/
def Content (F : GridFile α) (C : Array Int) : Prop :=
  match F with
  | .Remote f => Serves f C ∧ Same f C f
  | .Local f => Gen.outside.read (α := α) f.path = .ok C

open Gen.grid_file in
/-- A piece of a grid is the same read from the disk or from the network: each byte is the one of the file at its place, and
there are never more than asked. The file stays the same file. -/
theorem r4_grid_read_at (F G : GridFile α) (C b : Array Int) (o n : Int) (hF : Content F C) (h0 : 0 ≤ o) (hn : 0 ≤ n)
    (hb : o + n ≤ 2 ^ 63) (h : F.read_at o n = .ok (b, G)) : At C o b ∧ b.size ≤ n ∧ Content G C := by
  unfold GridFile.read_at at h
  cases F with
  | Remote f =>
    obtain ⟨sv, ss⟩ := hF
    dsimp only at h
    cases hr : f.read_at o n with
    | error e => rw [hr] at h; cases h
    | ok r =>
      obtain ⟨b1, g⟩ := r
      rw [hr] at h
      cases h
      obtain ⟨h1, h2, _, h4⟩ := r4_read_at f g C o n b1 sv h0 hn hb ss hr
      exact ⟨h1, h2, h4.serves sv, Same.self (h4.serves sv) h4.total⟩
  | Local f =>
    have hF : Gen.outside.read (α := α) f.path = .ok C := hF
    dsimp only [LocalFile.read_at] at h
    rw [hF] at h
    have e := Except.ok.inj h
    have e1 := congrArg Prod.fst e
    have e2 : GridFile.Local f = G := congrArg Prod.snd e
    dsimp only at e1
    rw [← e1, ← e2]
    refine ⟨?_, ?_, hF⟩
    · intro i hi
      simp only [Rs.slice, Rs.imin, Int.ofNat_eq_natCast, Array.size_extract] at hi
      simp only [Rs.slice, Rs.imin, Int.ofNat_eq_natCast, Array.getElem?_extract]
      rw [ite_eq_left (by omega)]
      congr 1; omega
    · simp only [Rs.slice, Rs.imin, Int.ofNat_eq_natCast, Array.size_extract]; omega

/-- What the reader of a TIFF puts in the buffer: the bytes of the file from its position on, whether the file is on the disk
or on the network, and whether they come from the window or not. The window is a piece of the file. -/
theorem r4_reader_read (r r' : RemoteReader α) (C buf buf' : Array Int) (n : Int) (hF : Content r.file C)
    (hw : ∀ s d, r.window = some (s, d) → 0 ≤ s ∧ d.size ≤ 2 ^ 63 ∧ At C s d) (h0 : 0 ≤ r.position) (hb : r.position + buf.size ≤ 2 ^ 63)
    (h : r.read buf = .ok (n, r', buf')) : ∀ i : Nat, (i : Int) < n → buf'[i]? = C[r.position.toNat + i]? := by
  have bl : ∀ x : Array Int, At C r.position x → ∀ i : Nat, i < x.size → (Rs.blit buf 0 x)[i]? = C[r.position.toNat + i]? := by
    intro x hx i hi
    rw [← hx i hi]
    unfold Rs.blit
    simp [Array.getElem?_append, hi]
  unfold RemoteReader.read at h
  extract_lets s0 b0 at h
  split at h
  · have e : (0 : Int) = n := congrArg Prod.fst (Except.ok.inj h)
    intro i hi; omega
  unfold RemoteReader.window_read at h
  cases hwin : r.window with
  | none =>
    simp only [s0, hwin, id_run, id_pure] at h
    obtain ⟨⟨bytes, u⟩, hr, h⟩ := bind_eq_ok h
    cases h
    have q := r4_grid_read_at _ u C bytes _ _ hF h0 (Int.natCast_nonneg _) hb hr
    intro i hi
    refine bl _ ?_ i ?_
    · exact at_slice q.1 _
    · simp only [Rs.slice, Rs.imin, Array.size_extract, b0] at hi ⊢; simp at hi ⊢; omega
  | some w =>
    obtain ⟨start, d⟩ := w
    obtain ⟨w0, w2, w1⟩ := hw _ _ hwin
    simp only [s0, hwin, id_run, id_pure] at h
    have hv : ∀ v : Array Int, v = (Option.map (fun rest => Rs.slice rest 0 (Rs.imin (Int.ofNat rest.size) (Int.ofNat b0.size)))
        (if ((Rs.checkedI 0 (2 ^ 64 - 1) (r.position - start)).bind fun offset =>
            (if 0 ≤ offset ∧ offset ≤ 2 ^ 64 - 1 then Except.ok offset else Except.error ()).toOption).getD (2 ^ 64 - 1) ≤ Int.ofNat d.size ∧
              Int.ofNat d.size ≤ Int.ofNat d.size then
          some (Rs.slice d (((Rs.checkedI 0 (2 ^ 64 - 1) (r.position - start)).bind fun offset =>
            (if 0 ≤ offset ∧ offset ≤ 2 ^ 64 - 1 then Except.ok offset else Except.error ()).toOption).getD (2 ^ 64 - 1)) (Int.ofNat d.size))
        else none)).getD default → At C r.position v := by
      intro v hv
      split at hv
      · next c =>
        simp only [Option.map_some, Option.getD_some] at hv
        rw [hv]
        refine at_slice ?_ _
        by_cases k : 0 ≤ r.position - start
        · have e : (((Rs.checkedI 0 (2 ^ 64 - 1) (r.position - start)).bind fun offset =>
            (if 0 ≤ offset ∧ offset ≤ 2 ^ 64 - 1 then Except.ok offset else Except.error ()).toOption).getD (2 ^ 64 - 1)) = r.position - start := by
            unfold Rs.checkedI
            rw [ite_eq_left (by omega), Option.bind_some, ite_eq_left (by omega)]; rfl
          rw [e]
          have := at_piece (n := (d.size : Int) - (r.position - start)) w0 k w1
          rwa [show start + (r.position - start) = r.position by omega,
            show r.position - start + ((d.size : Int) - (r.position - start)) = d.size by omega] at this
        · have e : (((Rs.checkedI 0 (2 ^ 64 - 1) (r.position - start)).bind fun offset =>
            (if 0 ≤ offset ∧ offset ≤ 2 ^ 64 - 1 then Except.ok offset else Except.error ()).toOption).getD (2 ^ 64 - 1)) = 2 ^ 64 - 1 := by
            unfold Rs.checkedI
            rw [ite_eq_right (by omega)]; rfl
          rw [e]
          intro i hi
          simp only [Rs.slice, Array.size_extract, Int.ofNat_eq_natCast] at hi
          rw [e] at c
          simp only [Int.ofNat_eq_natCast] at c
          omega
      · rw [hv]; exact at_empty _ _
    have h := Except.ok.inj h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg (fun x => x.2.2) h
    dsimp only at e1 e2
    rw [← e1, ← e2]
    intro i hi
    refine bl _ (hv _ rfl) i ?_
    simpa using hi

end ProjModel.R4Remote

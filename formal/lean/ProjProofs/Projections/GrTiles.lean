import ProjProofs.Reals
import ProjModel.Gen.projections.gridshift.tiles.s05

/-! # A chunk read from the file: exactly the samples it must hold, each at its place -/

namespace ProjModel.Gen.projections.gridshift.tiles.GrTiles

open ProjModel ProjModel.Gen.projections.gridshift ProjModel.Gen.projections.gridshift.tiles

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

variable {α : Type} [Num α]

theorem except_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {c : γ} (h : (x >>= k) = .ok c) :
    ∃ b, x = .ok b ∧ k b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

theorem rangeI_get (lo hi : Int) (i : Nat) (h : i < (Rs.rangeI lo hi).toList.length) :
    (Rs.rangeI lo hi).toList[i] = lo + i := by simp [Rs.rangeI]

/-- `for i in 0..hi` in code that may fail: the invariant holds at the end when nothing failed. -/
theorem except_range {ε σ : Type} (hi : Int) (h0 : 0 ≤ hi) (f : Int → σ → Except ε (ForInStep σ)) (P : Int → σ → Prop)
    (step : ∀ i s r, 0 ≤ i → i < hi → P i s → f i s = .ok r → ∃ s', r = .yield s' ∧ P (i + 1) s')
    (init s : σ) (hp : P 0 init) (h : forIn (Rs.rangeI 0 hi) init f = .ok s) : P hi s := by
  rw [← Array.forIn_toList] at h
  have gen : ∀ (l : List Int) (k : Int), 0 ≤ k → k + l.length = hi → (∀ i (h : i < l.length), l[i] = k + i) →
      ∀ init s, P k init → forIn l init f = .ok s → P hi s := by
    intro l
    induction l with
    | nil =>
      intro k _ hk _ init s h e
      cases e
      simpa [← hk] using h
    | cons a l ih =>
      intro k k0 hk hl init s h e
      rw [List.length_cons] at hk
      have ha : a = k := by
        have := hl 0 (by simp)
        change a = _ at this
        simpa using this
      subst ha
      rw [List.forIn_cons] at e
      cases hf : f a init with
      | error b => rw [hf] at e; cases e
      | ok r =>
        rw [hf] at e
        obtain ⟨s', rfl, h'⟩ := step a init r k0 (by push_cast at hk; omega) h hf
        refine ih (a + 1) (by omega) (by push_cast at hk; omega) (fun i hi => ?_) s' s h' e
        have := hl (i + 1) (by simpa using hi)
        simp only [List.getElem_cons_succ] at this
        rw [this]; push_cast; ring
  refine gen _ 0 (le_refl _) (by simp [Rs.rangeI]; omega) (fun i h => ?_) init s hp h
  rw [rangeI_get]

theorem idx_set (a : Array α) (b : α) (i j : Int) (h0 : 0 ≤ i) (h1 : 0 ≤ j)
    (h : i < a.size) : Rs.idx (Rs.setIdx a i b) j = if j = i then b else Rs.idx a j := by
  unfold Rs.idx Rs.setIdx
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases c : j = i
  · subst c; simp [show j.toNat < a.size by omega]
  · rw [if_neg (by omega), if_neg c]

/-- **A coded chunk has exactly the samples it must hold**, and they are those of decoded bytes: as many bytes as
`chunk.len` samples take, read in the type and the byte order of the file. -/
theorem decode_coded_spec (bytes : Array Int) (coded : Coded) (chunk : Chunk) (values : Array α)
    (h : decode_coded (α := α) bytes coded chunk = .ok values) :
    (values.size : Int) = chunk.len ∧
      ∃ raw, geotiff.samples.raw_samples (α := α) raw chunk.format chunk.bits chunk.order = .ok values := by
  unfold decode_coded at h
  dsimp only at h
  obtain ⟨sz, _, h⟩ := except_bind h
  obtain ⟨ex, _, h⟩ := except_bind h
  cases coded with
  | Lzw p =>
    obtain ⟨raw, _, h⟩ := except_bind h
    obtain ⟨rb, _, h⟩ := except_bind h
    obtain ⟨raw', _, h⟩ := except_bind h
    obtain ⟨v, hv, h⟩ := except_bind h
    split at h
    · cases h
    · rename_i c; cases h; exact ⟨by simpa using c, _, hv⟩
  | PackBits =>
    obtain ⟨raw, _, h⟩ := except_bind h
    obtain ⟨v, hv, h⟩ := except_bind h
    split at h
    · cases h
    · rename_i c; cases h; exact ⟨by simpa using c, _, hv⟩

/-- The bytes of a chunk are as many as the file says, or the chunk is refused. -/
theorem lazy_chunk_bytes_spec (t : LazyIfd α) (chunk : Int) (bytes : Array Int)
    (h : t.chunk_bytes chunk = .ok bytes) : ∃ offset count, Rs.getO t.places chunk = some (offset, count) ∧
      (bytes.size : Int) = count ∧ ∃ f, grid_file.GridFile.read_at t.file offset count = .ok (bytes, f) := by
  unfold LazyIfd.chunk_bytes at h
  obtain ⟨⟨o, c⟩, h1, h⟩ := except_bind h
  obtain ⟨s, h2, h⟩ := except_bind h
  have hs : s = c := by
    split at h2 <;> cases h2; rfl
  rw [hs] at h
  refine ⟨o, c, ?_, ?_⟩
  · cases e : Rs.getO t.places chunk with
    | none => rw [e] at h1; cases h1
    | some a => rw [e] at h1; cases h1; rfl
  unfold LazyIfd.read_file at h
  have l : LazyIfd.lock t = t.file := rfl
  rw [l] at h
  cases e : grid_file.GridFile.read_at t.file o c with
  | error x => simp only [e] at h; cases h
  | ok r =>
    obtain ⟨b, f⟩ := r
    simp only [e] at h
    obtain ⟨b', h3, h⟩ := except_bind h
    cases h3
    split at h
    · cases h
    · rename_i q; cases h; exact ⟨by simpa using q, f, rfl⟩

/-- **A chunk read as it is in the file** has exactly the samples of its tile, read from the bytes the file gives for
that very chunk; a chunk too short or too long is refused. -/
theorem read_raw_spec (t : LazyIfd α) (chunk : Int) (values : Array α) (h : t.read_raw chunk = .ok values) :
    (values.size : Int) = Geometry.expected_len (α := α) t.geo (Geometry.plane_tile (α := α) t.geo chunk) ∧
      ∃ offset count f bytes, Rs.getO t.places chunk = some (offset, count) ∧ (bytes.size : Int) = count ∧
        grid_file.GridFile.read_at t.file offset count = .ok (bytes, f) ∧
        geotiff.samples.raw_samples (α := α) bytes t.format t.bits t.order = .ok values := by
  unfold LazyIfd.read_raw at h
  obtain ⟨bytes, h1, h⟩ := except_bind h
  obtain ⟨v, h2, h⟩ := except_bind h
  obtain ⟨o, c, a, b, f, d⟩ := lazy_chunk_bytes_spec t chunk bytes h1
  dsimp only at h
  split at h
  · cases h
  · rename_i q; cases h; exact ⟨by simpa using q, o, c, f, bytes, a, b, d, h2⟩

/-- A coded chunk has exactly the samples of its tile. -/
theorem read_coded_size (t : LazyIfd α) (chunk : Int) (coded : Coded) (values : Array α)
    (h : t.read_coded chunk coded = .ok values) :
    (values.size : Int) = Geometry.expected_len (α := α) t.geo (Geometry.plane_tile (α := α) t.geo chunk) := by
  unfold LazyIfd.read_coded at h
  obtain ⟨bytes, _, h⟩ := except_bind h
  exact (decode_coded_spec _ _ _ _ h).1

/-- What `decode_chunk` writes once the rows before `r0`, and `k0` samples of row `r0`, are copied. -/
structure Laid (values o : Array α) (stride len rows r0 k0 : Int) : Prop where
  size : (o.size : Int) = stride * rows
  done : ∀ r k : Int, 0 ≤ r → 0 ≤ k → k < len → (r < r0 ∨ (r = r0 ∧ k < k0)) →
    Rs.idx o (r * stride + k) = Rs.idx values (r * len + k)

/-- **A chunk decoded by the TIFF reader is laid out as the others**: sample `k` of row `r` of the part inside the image
is at `r * stride + k`, `stride` being the width of a whole tile, and the reader had given enough samples. -/
theorem decode_chunk_spec (t : LazyIfd α) (chunk w hh : Int) (values : Array α) (h : t.decode_chunk chunk = .ok values)
    (dims : Geometry.data_dims (α := α) t.geo (Geometry.plane_tile (α := α) t.geo chunk) = (w, hh))
    (w0 : 0 ≤ w) (w1 : w ≤ t.geo.tile_w) (h0 : 0 ≤ hh) (s0 : 0 ≤ t.geo.chunk_spp) :
    ∃ given : Array α, w * t.geo.chunk_spp * hh ≤ given.size ∧
      (values.size : Int) = t.geo.tile_w * t.geo.chunk_spp * hh ∧
      ∀ r k : Int, 0 ≤ r → r < hh → 0 ≤ k → k < w * t.geo.chunk_spp →
        Rs.idx values (r * (t.geo.tile_w * t.geo.chunk_spp) + k) = Rs.idx given (r * (w * t.geo.chunk_spp) + k) := by
  unfold LazyIfd.decode_chunk at h
  dsimp only at h
  obtain ⟨b, _, h⟩ := except_bind h
  obtain ⟨d, _, h⟩ := except_bind h
  obtain ⟨d', _, h⟩ := except_bind h
  obtain ⟨dec, _, h⟩ := except_bind h
  obtain ⟨given, _, h⟩ := except_bind h
  rw [dims] at h
  dsimp only at h
  split at h
  · cases h
  rename_i ne
  have l0 : 0 ≤ w * t.geo.chunk_spp := mul_nonneg w0 s0
  have l1 : w * t.geo.chunk_spp ≤ t.geo.tile_w * t.geo.chunk_spp := mul_le_mul_of_nonneg_right w1 s0
  generalize w * t.geo.chunk_spp = len at *
  generalize t.geo.tile_w * t.geo.chunk_spp = stride at *
  obtain ⟨o, h1, h⟩ := except_bind h
  cases h
  refine ⟨given, by simp only [Int.ofNat_eq_natCast] at ne; omega, ?_⟩
  have pos : 0 ≤ stride * hh := mul_nonneg (by omega) h0
  have L : Laid given values stride len hh hh 0 := by
    refine except_range hh h0 _ (fun r o => Laid given o stride len hh r 0) ?_ _ values
      ⟨by simp; omega, fun r k a b c d => by omega⟩ h1
    intro r o1 res r0 r1 P e
    obtain ⟨o2, e1, e2⟩ := except_bind e
    cases e2
    refine ⟨_, rfl, ?_⟩
    have Q := except_range len l0 _ (fun k o => Laid given o stride len hh r k) ?_ o1 o2 P e1
    · exact ⟨Q.size, fun r' k a b c d => Q.done r' k a b c (by omega)⟩
    intro k o3 res k0 k1 P e
    cases e
    have rs : 0 ≤ r * stride := mul_nonneg r0 (by omega)
    have top : r * stride + k < o3.size := by
      rw [P.size]
      have : (r + 1) * stride ≤ hh * stride := mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
    refine ⟨_, rfl, by simpa [Rs.setIdx] using P.size, fun r' k' a b c d => ?_⟩
    have rs' : 0 ≤ r' * stride := mul_nonneg a (by omega)
    rw [idx_set _ _ _ _ (by omega) (by omega) top]
    by_cases q : r' = r ∧ k' = k
    · rw [q.1, q.2, if_pos rfl]
    · rw [if_neg, P.done r' k' a b c (by omega)]
      intro eq
      apply q
      have z : (r' - r) * stride = k - k' := by linarith [sub_mul r' r stride]
      have : r' - r = 0 := by
        by_contra ne
        rcases lt_or_gt_of_ne ne with l | l <;> nlinarith
      exact ⟨by omega, by rw [this] at z; omega⟩
  exact ⟨L.size, fun r k a b c d => L.done r k a c d (by omega)⟩

/-- **An index stays in the file**: bytes read from a local file are those at the offset asked for; as many bytes as
asked for means that the file holds them all. -/
theorem local_read_at_spec (f : grid_file.LocalFile α) (offset len : Int) (b : Array Int) (g : grid_file.GridFile α)
    (o0 : 0 ≤ offset) (l0 : 0 < len) (h : grid_file.GridFile.read_at (.Local f) offset len = .ok (b, g))
    (full : (b.size : Int) = len) : ∃ content, outside.read (α := α) f.path = .ok content ∧
      offset + len ≤ content.size ∧ ∀ i : Int, 0 ≤ i → i < len → Rs.idx b i = Rs.idx content (offset + i) := by
  unfold grid_file.GridFile.read_at grid_file.LocalFile.read_at at h
  cases e : outside.read (α := α) f.path with
  | error x => simp only [e] at h; cases h
  | ok content =>
    simp only [e] at h
    refine ⟨content, rfl, ?_⟩
    have hb : b = Rs.slice content (Rs.imin offset content.size)
        (Rs.imin (Rs.imin offset content.size + len) content.size) := by
      cases h; rfl
    subst hb
    simp only [Rs.slice, Array.size_extract, Rs.imin] at full
    have fit : offset + len ≤ content.size := by
      omega
    refine ⟨fit, fun i i0 i1 => ?_⟩
    unfold Rs.idx Rs.slice Rs.imin
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_extract, if_pos (by omega)]
    congr 2
    omega

end ProjModel.Gen.projections.gridshift.tiles.GrTiles

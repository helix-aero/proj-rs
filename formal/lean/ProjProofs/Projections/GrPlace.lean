import ProjProofs.Reals
import ProjModel.Gen.projections.gridshift.geotiff.samples.s01
import ProjModel.Gen.projections.gridshift.geotiff.coded.s00

/-! # The samples of a TIFF: read in the byte order of the file, put at their own node -/

namespace ProjModel.Gen.projections.gridshift.geotiff.GrPlace

open ProjModel ProjModel.Gen.projections.gridshift ProjModel.Gen.projections.gridshift.geotiff.samples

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

/-! ## Where a chunk goes -/

/-- The cell of the image that sample `s` of pixel `(c, r)` of a chunk is written in. -/
def cell (width spp plane x0 y0 : Int) (sep : Bool) (r c s : Int) : Int :=
  ((((y0 + r) * width) + x0) + c) * spp + (if sep then plane else s)

theorem cell_inj {width spp plane x0 y0 w n : Int} {sep : Bool} (hx : 0 ≤ x0) (hw : x0 + w ≤ width)
    (hp : sep = true → n = 1 ∧ 0 ≤ plane ∧ plane < spp) (hn : sep = false → n = spp)
    {r c s r' c' s' : Int} (c0 : 0 ≤ c) (c1 : c < w) (c0' : 0 ≤ c') (c1' : c' < w) (s0 : 0 ≤ s) (s1 : s < n)
    (s0' : 0 ≤ s') (s1' : s' < n)
    (e : cell width spp plane x0 y0 sep r c s = cell width spp plane x0 y0 sep r' c' s') : r = r' ∧ c = c' ∧ s = s' := by
  have key : ∀ (m a b i j : Int), 0 ≤ i → i < m → 0 ≤ j → j < m → a * m + i = b * m + j → a = b ∧ i = j := by
    intro m a b i j i0 i1 j0 j1 h
    have q : (a - b) * m = j - i := by linarith [sub_mul a b m]
    have : a - b = 0 := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with l | l <;> nlinarith
    constructor
    · omega
    · rw [this] at q; omega
  unfold cell at e
  have pix : (y0 + r) * width + x0 + c = (y0 + r') * width + x0 + c' ∧ s = s' := by
    cases sep with
    | true =>
      obtain ⟨a, b, d⟩ := hp rfl
      exact ⟨(key _ _ _ _ _ b d b d e).1, by omega⟩
    | false =>
      have a := hn rfl
      exact key _ _ _ _ _ s0 (by omega) s0' (by omega) e
  have := key width (y0 + r) (y0 + r') (x0 + c) (x0 + c') (by omega) (by omega) (by omega) (by omega) (by linarith [pix.1])
  omega

/-- What is written once the samples before `(r0, c0, s0)` are, rows first. -/
structure Written (dest chunk d : Array α) (width spp plane x0 y0 data_w w n : Int) (sep : Bool) (r0 c0 s0 : Int) : Prop where
  size : d.size = dest.size
  done : ∀ r c s : Int, 0 ≤ r → 0 ≤ c → c < w → 0 ≤ s → s < n → (r < r0 ∨ (r = r0 ∧ (c < c0 ∨ (c = c0 ∧ s < s0)))) →
    cell width spp plane x0 y0 sep r c s < dest.size ∧ (r * data_w + c) * n + s < chunk.size ∧
      Rs.idx d (cell width spp plane x0 y0 sep r c s) = Rs.idx chunk ((r * data_w + c) * n + s)
  rest : ∀ i : Int, 0 ≤ i → (∀ r c s : Int, 0 ≤ r → 0 ≤ c → c < w → 0 ≤ s → s < n →
      (r < r0 ∨ (r = r0 ∧ (c < c0 ∨ (c = c0 ∧ s < s0)))) → i ≠ cell width spp plane x0 y0 sep r c s) →
    Rs.idx d i = Rs.idx dest i

theorem idx_set (a : Array α) (b : α) (i j : Int) (h0 : 0 ≤ i) (h1 : 0 ≤ j)
    (h : i < a.size) : Rs.idx (Rs.setIdx a i b) j = if j = i then b else Rs.idx a j := by
  unfold Rs.idx Rs.setIdx
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases c : j = i
  · subst c; simp [show j.toNat < a.size by omega]
  · rw [if_neg (by omega), if_neg c]

/-- `place`, with the question « are the bands apart? » already answered. -/
def placeB (dest : Array α) (width spp plane x0 y0 data_w w h : Int) (chunk : Array α) (sep : Bool) (n : Int) :
    Except Unit (Array α) := do
  let mut dest := dest
  if (sep = true) ∧ (plane ≥ spp) then
    throw ()
  for row in Rs.rangeI (0 : Int) h do
    for col in Rs.rangeI (0 : Int) w do
      for s in Rs.rangeI (0 : Int) n do
        if (((((row * data_w) + col) * n) + s) ≥ (Int.ofNat chunk.size)) ∨
            ((cell width spp plane x0 y0 sep row col s) ≥ (Int.ofNat dest.size)) then
          throw ()
        dest := Rs.setIdx dest (cell width spp plane x0 y0 sep row col s) (Rs.idx chunk ((((row * data_w) + col) * n) + s))
  return dest

theorem place_eq (dest : Array α) (width spp : Int) (storage : tiles.Storage) (plane x0 y0 data_w w h : Int)
    (chunk : Array α) : place dest width spp storage plane x0 y0 data_w w h chunk =
      placeB dest width spp plane x0 y0 data_w w h chunk (decide (storage = tiles.Storage.Separate))
        (if decide (storage = tiles.Storage.Separate) then 1 else spp) := by
  cases storage <;> rfl

/-- **A chunk is put where it belongs**: when `place` accepts, every sample `s` of every pixel `(c, r)` of the part
copied was read inside the chunk and is now at pixel `(x0 + c, y0 + r)` of the image, in its own band (band `plane`
when the bands are stored apart), and every other cell of the image is as it was. -/
theorem place_spec (dest : Array α) (width spp : Int) (storage : tiles.Storage) (plane x0 y0 data_w w h : Int)
    (chunk d : Array α) (hx : 0 ≤ x0) (hy : 0 ≤ y0) (hw0 : 0 ≤ w) (hh : 0 ≤ h) (hw : x0 + w ≤ width) (hs : 0 ≤ spp)
    (hp : 0 ≤ plane) (e : place dest width spp storage plane x0 y0 data_w w h chunk = .ok d) :
    let sep := decide (storage = tiles.Storage.Separate)
    let n := if sep then 1 else spp
    d.size = dest.size ∧
    (∀ r c s : Int, 0 ≤ r → r < h → 0 ≤ c → c < w → 0 ≤ s → s < n →
      cell width spp plane x0 y0 sep r c s < dest.size ∧ (r * data_w + c) * n + s < chunk.size ∧
      Rs.idx d (cell width spp plane x0 y0 sep r c s) = Rs.idx chunk ((r * data_w + c) * n + s)) ∧
    (∀ i : Int, 0 ≤ i → (∀ r c s : Int, 0 ≤ r → r < h → 0 ≤ c → c < w → 0 ≤ s → s < n →
      i ≠ cell width spp plane x0 y0 sep r c s) → Rs.idx d i = Rs.idx dest i) := by
  intro sep n
  rw [place_eq] at e
  change placeB dest width spp plane x0 y0 data_w w h chunk sep n = .ok d at e
  have n0 : 0 ≤ n := by show 0 ≤ (if sep = true then (1 : Int) else spp); split <;> omega
  have hn1 : sep = true → n = 1 := fun h => by simp [n, h]
  have hn' : sep = false → n = spp := fun h => by simp [n, h]
  clear_value n sep
  unfold placeB at e
  split at e
  · cases e
  rename_i np
  obtain ⟨d', e1, e'⟩ := except_bind e
  cases e'
  have hp' : sep = true → n = 1 ∧ 0 ≤ plane ∧ plane < spp := fun h => ⟨hn1 h, hp, by
    by_contra c; exact np ⟨h, not_lt.mp c⟩⟩
  have W : Written dest chunk d width spp plane x0 y0 data_w w n sep h 0 0 := by
    refine except_range h hh _ (fun r d => Written dest chunk d width spp plane x0 y0 data_w w n sep r 0 0) ?_ dest d
      ⟨rfl, fun r c s a b c d _ f => by omega, fun i _ _ => rfl⟩ e1
    intro r d1 res r0 r1 P e
    dsimp only at e
    obtain ⟨d2, e1, e'⟩ := except_bind e
    cases e'
    refine ⟨_, rfl, ?_⟩
    have Q := except_range w hw0 _ (fun c d => Written dest chunk d width spp plane x0 y0 data_w w n sep r c 0) ?_ d1 d2 P e1
    · exact ⟨Q.size, fun r' c s a b c' d f g => Q.done r' c s a b c' d f (by omega),
        fun i i0 g => Q.rest i i0 fun r' c s a b c' d f h => g r' c s a b c' d f (by omega)⟩
    intro c d3 res c0 c1 P e
    obtain ⟨d4, e1, e'⟩ := except_bind e
    cases e'
    refine ⟨_, rfl, ?_⟩
    have Q := except_range n n0 _ (fun s d => Written dest chunk d width spp plane x0 y0 data_w w n sep r c s) ?_ d3 d4 P e1
    · exact ⟨Q.size, fun r' c s a b c' d f g => Q.done r' c s a b c' d f (by omega),
        fun i i0 g => Q.rest i i0 fun r' c s a b c' d f h => g r' c s a b c' d f (by omega)⟩
    intro s d5 res s0 s1 P e
    split at e
    · cases e
    rename_i ok
    cases e
    refine ⟨_, rfl, ?_⟩
    simp only [ge_iff_le, not_or, not_le, Int.ofNat_eq_natCast, P.size] at ok ⊢
    have pos : ∀ r c s : Int, 0 ≤ r → 0 ≤ c → c < w → 0 ≤ s → 0 ≤ cell width spp plane x0 y0 sep r c s := by
      intro r c s a b c' d
      unfold cell
      have h1 : 0 ≤ (y0 + r) * width := mul_nonneg (by omega) (by omega)
      have h2 : 0 ≤ ((y0 + r) * width + x0 + c) * spp := mul_nonneg (by omega) hs
      split <;> omega
    refine ⟨by simp [Rs.setIdx, P.size], fun r' c' s' a b c'' d f g => ?_, fun i i0 g => ?_⟩
    · rw [idx_set _ _ _ _ (pos r c s r0 c0 c1 s0) (pos r' c' s' a b c'' d) (by rw [P.size]; exact ok.2)]
      by_cases eq : cell width spp plane x0 y0 sep r' c' s' = cell width spp plane x0 y0 sep r c s
      · obtain ⟨q1, q2, q3⟩ := cell_inj hx hw hp' hn' b c'' c0 c1 d f s0 s1 eq
        subst q1 q2 q3
        rw [if_pos rfl]
        exact ⟨ok.2, ok.1, rfl⟩
      · rw [if_neg eq]
        refine P.done r' c' s' a b c'' d f ?_
        by_contra no
        exact eq (by rw [show r' = r by omega, show c' = c by omega, show s' = s by omega])
    · rw [idx_set _ _ _ _ (pos r c s r0 c0 c1 s0) i0 (by rw [P.size]; exact ok.2),
        if_neg (g r c s r0 c0 c1 s0 s1 (by omega))]
      exact P.rest i i0 fun r' c' s' a b c'' d f h => g r' c' s' a b c'' d f (by omega)
  exact ⟨W.size, fun r c s r0 r1 c0 c1 s0 s1 => W.done r c s r0 c0 c1 s0 s1 (by omega),
    fun i i0 g => W.rest i i0 fun r c s a b c' d f h => g r c s a (by omega) b c' d f⟩

/-! ## The bytes of a sample -/

theorem id_range {σ : Type} (hi : Int) (h0 : 0 ≤ hi) (f : Int → σ → Id (ForInStep σ)) (P : Int → σ → Prop)
    (step : ∀ i s, 0 ≤ i → i < hi → P i s → ∃ s', f i s = .yield s' ∧ P (i + 1) s')
    (init : σ) (hp : P 0 init) : P hi (Id.run (forIn (Rs.rangeI 0 hi) init f)) := by
  rw [← Array.forIn_toList]
  have gen : ∀ (l : List Int) (k : Int), 0 ≤ k → k + l.length = hi → (∀ i (h : i < l.length), l[i] = k + i) →
      ∀ init, P k init → P hi (Id.run (forIn l init f)) := by
    intro l
    induction l with
    | nil =>
      intro k _ hk _ init h
      simpa [← hk] using h
    | cons a l ih =>
      intro k k0 hk hl init h
      rw [List.length_cons] at hk
      have ha : a = k := by
        have := hl 0 (by simp)
        change a = _ at this
        simpa using this
      subst ha
      obtain ⟨s', e, h'⟩ := step a init k0 (by push_cast at hk; omega) h
      rw [List.forIn_cons, e]
      refine ih (a + 1) (by omega) (by push_cast at hk; omega) (fun i hi => ?_) s' h'
      have := hl (i + 1) (by simpa using hi)
      simp only [List.getElem_cons_succ] at this
      rw [this]; push_cast; ring
  exact gen _ 0 (le_refl _) (by simp [Rs.rangeI]; omega) (fun i h => by rw [rangeI_get]) init hp

/-- The bytes `at'..at' + len` are those of the number `w`, in the order `big` says. -/
def BytesOf (bytes : Array Int) (big : Bool) (at' len w : Int) : Prop :=
  ∀ j : Int, 0 ≤ j → j < len →
    outside.byte_at (α := α) bytes (at' + if big = true then len - 1 - j else j) = w / 256 ^ j.toNat % 256

/-- **The byte order is undone**: the bytes of a number, written in either order, are read as that number. -/
theorem number_at_eq (bytes : Array Int) (big : Bool) (at' len w : Int) (l0 : 0 ≤ len) (w0 : 0 ≤ w)
    (w1 : w < 256 ^ len.toNat) (h : BytesOf (α := α) bytes big at' len w) :
    outside.number_at (α := α) bytes big at' len = w := by
  have := id_range len l0 (fun k (out : Int) => pure (ForInStep.yield
      (out * 256 + outside.byte_at (α := α) bytes (at' + if big = true then k else len - 1 - k))))
    (fun k out => out = w / 256 ^ (len - k).toNat) ?_ 0 ?_
  · exact this.trans (by simp)
  · intro k out k0 k1 e
    refine ⟨_, rfl, ?_⟩
    have b := h (len - 1 - k) (by omega) (by omega)
    rw [show (if big = true then len - 1 - (len - 1 - k) else len - 1 - k) = if big = true then k else len - 1 - k by
      split <;> omega] at b
    rw [b, e, show (len - k).toNat = (len - 1 - k).toNat + 1 by omega,
      show (len - (k + 1)).toNat = (len - 1 - k).toNat by omega, pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity)]
    generalize w / 256 ^ (len - 1 - k).toNat = q
    omega
  · show (0 : Int) = _
    rw [Int.ediv_eq_zero_of_lt w0 (by simpa using w1)]

/-- The value of a sample whose bits are the number `w`, or nothing for a type of sample that is not read. -/
def sampleOf (format bits w : Int) : Option α :=
  if format = 1 ∧ (bits = 16 ∨ bits = 32) then some (Num.toF32 (Num.ofInt w))
  else if format = 2 ∧ (bits = 16 ∨ bits = 32) then some (Num.toF32 (Num.ofInt (Rs.wrapI bits.toNat w)))
  else if format = 3 ∧ bits = 32 then some (Num.ofBits32 (Rs.wrapU 32 w))
  else if format = 3 ∧ bits = 64 then some (Num.toF32 (Num.ofBits (Rs.wrapU 64 w)))
  else none

theorem raw_samples_get (bytes : Array Int) (format bits : Int) (order : tiff_codec.ByteOrder) (out : Array α)
    (b0 : 0 ≤ bits) (e : raw_samples bytes format bits order = .ok out) :
    8 ≤ bits ∧ (out.size : Int) * (bits / 8) = bytes.size ∧
    ∀ k : Int, 0 ≤ k → k < out.size →
      sampleOf format bits (outside.number_at (α := α) bytes (decide (order = tiff_codec.ByteOrder.Big))
        (Rs.wrapI 64 (k * (bits / 8))) (Rs.wrapI 64 (bits / 8))) = some (Rs.idx out k) := by
  unfold raw_samples at e
  dsimp only at e
  rw [Int.tdiv_eq_ediv_of_nonneg b0] at e
  split at e
  · cases e
  rename_i c
  have t0 : Int.tmod (bytes.size : Int) (bits / 8) = (bytes.size : Int) % (bits / 8) :=
    Int.tmod_eq_emod_of_nonneg (by omega)
  have q0 : Int.tdiv (bytes.size : Int) (bits / 8) = (bytes.size : Int) / (bits / 8) :=
    Int.tdiv_eq_ediv_of_nonneg (by omega)
  simp only [Int.ofNat_eq_natCast, t0, q0, not_or, not_not] at c e
  obtain ⟨o, e1, e'⟩ := except_bind e
  cases e'
  have dv := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero c.2)
  have W := except_range ((bytes.size : Int) / (bits / 8)) (by positivity) _
    (fun k (o : Array α) => (o.size : Int) = k ∧ ∀ i : Int, 0 ≤ i → i < k →
      sampleOf format bits (outside.number_at (α := α) bytes (decide (order = tiff_codec.ByteOrder.Big))
        (Rs.wrapI 64 (i * (bits / 8))) (Rs.wrapI 64 (bits / 8))) = some (Rs.idx o i)) ?_ #[] out
      ⟨rfl, fun i a b => by omega⟩ e1
  · refine ⟨by omega, by rw [W.1]; exact dv, fun k a b => W.2 k a (by rw [← W.1]; exact b)⟩
  · intro k o r k0 k1 P e
    clear e1
    have fin : ∀ v : α, sampleOf format bits (outside.number_at (α := α) bytes
          (decide (order = tiff_codec.ByteOrder.Big)) (Rs.wrapI 64 (k * (bits / 8))) (Rs.wrapI 64 (bits / 8))) = some v →
        r = .yield (o.push v) →
        ∃ s', r = .yield s' ∧ (s'.size : Int) = k + 1 ∧ ∀ i : Int, 0 ≤ i → i < k + 1 →
          sampleOf format bits (outside.number_at (α := α) bytes (decide (order = tiff_codec.ByteOrder.Big))
            (Rs.wrapI 64 (i * (bits / 8))) (Rs.wrapI 64 (bits / 8))) = some (Rs.idx s' i) := by
      intro v hv hr
      refine ⟨_, hr, by simp [P.1], fun i i0 i1 => ?_⟩
      have p1 := P.1
      by_cases q : i = k
      · subst q
        rw [hv]
        congr 1
        unfold Rs.idx
        rw [Array.getD_eq_getD_getElem?, show i.toNat = o.size by omega]
        simp
      · rw [P.2 i i0 (by omega)]
        congr 1
        unfold Rs.idx
        rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push, if_neg (by omega)]
    split at e
    all_goals first
      | (rename_i h; simp only [Prod.mk.injEq] at h; obtain ⟨h1, h2⟩ := h; cases e
         exact fin _ (by simp [sampleOf, h1, h2]) rfl)
      | cases e

/-- **The samples of a file are those written in it, in either byte order**: when the bytes of each sample are those of
a word `w k` in the byte order given, `raw_samples` gives, node by node, the value whose bits are that word. -/
theorem raw_samples_words (bytes : Array Int) (format bits : Int) (order : tiff_codec.ByteOrder) (out : Array α)
    (w : Int → Int) (small : (bytes.size : Int) < 2 ^ 63)
    (b0 : 0 ≤ bits) (e : raw_samples bytes format bits order = .ok out)
    (hw : ∀ k : Int, 0 ≤ k → k < out.size → 0 ≤ w k ∧ w k < 256 ^ (bits / 8).toNat ∧
      BytesOf (α := α) bytes (decide (order = tiff_codec.ByteOrder.Big)) (k * (bits / 8)) (bits / 8) (w k)) :
    ∀ k : Int, 0 ≤ k → k < out.size → sampleOf format bits (w k) = some (Rs.idx out k) := by
  obtain ⟨b8, sz, get⟩ := raw_samples_get bytes format bits order out b0 e
  intro k k0 k1
  have g := get k k0 k1
  have s1 : 1 ≤ bits / 8 := by omega
  have l1 : (k + 1) * (bits / 8) ≤ bytes.size := by
    rw [← sz]; exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  have l2 : 0 ≤ k * (bits / 8) := mul_nonneg k0 (by omega)
  have l3 : (k + 1) * (bits / 8) = k * (bits / 8) + bits / 8 := by ring
  have wrap : ∀ n : Int, 0 ≤ n → n < 2 ^ 63 → Rs.wrapI 64 n = n := by
    intro n a b
    unfold Rs.wrapI
    norm_num at b ⊢
    omega
  rw [wrap _ l2 (by omega), wrap (bits / 8) (by omega) (by omega)] at g
  obtain ⟨w0, w1, h⟩ := hw k k0 k1
  rwa [number_at_eq bytes _ _ _ _ (by omega) w0 w1 h] at g

/-- **A chunk of the file is read whole or refused**: the bytes given are `size` bytes of the file from `offset` on. -/
theorem chunk_bytes_spec (reader out : Array Int) (offset size : Int) (o0 : 0 ≤ offset) (s0 : 0 ≤ size) :
    (coded.chunk_bytes (α := α) reader offset size = .ok out ↔
      offset + size ≤ reader.size ∧ out = Rs.slice reader offset (offset + size)) ∧
    (coded.chunk_bytes (α := α) reader offset size = .ok out → (out.size : Int) = size ∧
      ∀ i : Int, 0 ≤ i → i < size → Rs.idx out i = Rs.idx reader (offset + i)) := by
  have A : coded.chunk_bytes (α := α) reader offset size = .ok out ↔
      offset + size ≤ reader.size ∧ out = Rs.slice reader offset (offset + size) := by
    unfold coded.chunk_bytes
    dsimp only
    split
    · rename_i c
      constructor
      · intro h; cases h
      · intro h; simp only [Int.ofNat_eq_natCast] at c; omega
    · rename_i c
      constructor
      · intro h; cases h; simp only [Int.ofNat_eq_natCast] at c; exact ⟨by omega, rfl⟩
      · rintro ⟨_, rfl⟩; rfl
  refine ⟨A, fun h => ?_⟩
  obtain ⟨le, rfl⟩ := A.1 h
  refine ⟨by simp [Rs.slice]; omega, fun i i0 i1 => ?_⟩
  unfold Rs.idx Rs.slice
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract, if_pos (by omega)]
  congr 2
  omega

/-- The predictor of a coded image is undone only for the types of sample it is defined for: differences for whole
numbers of 16 or 32 bits, bytes set apart for floating-point numbers of 32 or 64 bits. -/
theorem lzw_predictor_spec (p bits format : Int) :
    coded.lzw_predictor (α := α) p bits format =
      if p = 1 then some tiff_codec.predictor.Predictor.Plain
      else if p = 2 ∧ (format = 1 ∨ format = 2) ∧ (bits = 16 ∨ bits = 32) then some tiff_codec.predictor.Predictor.Horizontal
      else if p = 3 ∧ format = 3 ∧ (bits = 32 ∨ bits = 64) then some tiff_codec.predictor.Predictor.Float
      else none := by
  unfold coded.lzw_predictor
  by_cases p1 : p = 1
  · subst p1; rfl
  by_cases p2 : p = 2
  · subst p2; simp
  by_cases p3 : p = 3
  · subst p3; simp
  simp [p1, p2, p3]

end ProjModel.Gen.projections.gridshift.geotiff.GrPlace

import ProjProofs.Projections.GrMeta
import ProjProofs.Projections.GrTiles
import ProjModel.Gen.projections.gridshift.s10

/-! # The images of a GeoTIFF grid, the chunks read again, and the steps built on grids -/

namespace ProjModel.Gen.projections.gridshift.Q5Images

open ProjModel ProjModel.Gen.projections.gridshift ProjModel.Gen.projections.gridshift.geotiff

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

variable {α : Type} [Num α]

theorem q5_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {c : γ} (h : (x >>= k) = .ok c) :
    ∃ b, x = .ok b ∧ k b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

/-- A loop `loop { .. }` that may fail: `P` holds after each round that goes on, `Q` where the loop stops. The first round starts
from `init`, for which nothing is asked but `P`. -/
theorem q5_loop {ε σ : Type} (n : ℕ) (init s : σ) (f : ℕ → σ → Except ε (ForInStep σ)) (I P Q : σ → Prop) (h0 : I init)
    (last : ∀ s, P s → Q s)
    (step : ∀ i s r, I s ∨ P s → f i s = .ok r → match r with | .done s' => Q s' | .yield s' => P s')
    (h : forIn [0:n + 1] init f = .ok s) : Q s := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  have size : [0:n + 1].size = n + 1 := by simp [Std.Legacy.Range.size]
  rw [size] at h
  change forIn (List.range' 0 (n + 1)) init f = _ at h
  have gen : ∀ (l : List ℕ) (init : σ), P init → forIn l init f = .ok s → Q s := by
    intro l
    induction l with
    | nil => intro i hi e; cases e; exact last _ hi
    | cons a l ih =>
      intro i hi e
      rw [List.forIn_cons] at e
      obtain ⟨r, hr, e⟩ := q5_bind e
      have := step a i r (.inr hi) hr
      cases r with
      | done s' => cases e; exact this
      | yield s' => exact ih s' this e
  rw [List.range'_succ, List.forIn_cons] at h
  obtain ⟨r, hr, e⟩ := q5_bind h
  have := step 0 init r (.inl h0) hr
  cases r with
  | done s' => cases e; exact this
  | yield s' => exact gen _ s' this e

theorem q5_fst {ε β γ : Type} {x : Except ε (β × γ)} {b : β} (h : Except.map (fun x => x.1) x = .ok b) : ∃ c, x = .ok (b, c) := by
  cases x with
  | error e => cases h
  | ok a => obtain ⟨a, c⟩ := a; cases h; exact ⟨c, rfl⟩

/-- What is known of each image of a file: it has two sides, at least one band, and one scale and offset per band, or none. -/
def q5_sound {α : Type} (raw : RawIfd α) : Prop :=
  raw.width ≠ 0 ∧ raw.height ≠ 0 ∧ raw.width ≤ 2 ^ 31 - 1 ∧ raw.height ≤ 2 ^ 31 - 1 ∧ 1 ≤ raw.spp ∧
    ((raw.scale.size = 0 ∧ raw.offset.size = 0) ∨ ((raw.scale.size : Int) = raw.spp ∧ (raw.offset.size : Int) = raw.spp))

omit [Num α] in
theorem q5_push {out : Array (RawIfd α)} {raw : RawIfd α} (h : ∀ r ∈ out, q5_sound r) (hr : q5_sound raw) :
    0 < (out.push raw).size ∧ ∀ r ∈ out.push raw, q5_sound r := by
  refine ⟨by simp, fun r m => ?_⟩
  rcases Array.mem_push.mp m with m | rfl
  · exact h r m
  · exact hr

/-- **A TIFF read whole gives at least one image, and only sound ones**: sides that are not zero and hold on 31 bits, at least one band,
one scale and one offset per band, or none. A file whose first image is refused is refused. -/
theorem q5_load_images (bytes : Array Int) (out : Array (RawIfd α)) (h : geotiff.load bytes = .ok out) :
    0 < out.size ∧ ∀ raw ∈ out, raw.width ≠ 0 ∧ raw.height ≠ 0 ∧ raw.width ≤ 2 ^ 31 - 1 ∧ raw.height ≤ 2 ^ 31 - 1 ∧ 1 ≤ raw.spp ∧
      ((raw.scale.size = 0 ∧ raw.offset.size = 0) ∨
        ((raw.scale.size : Int) = raw.spp ∧ (raw.offset.size : Int) = raw.spp)) := by
  change load_images bytes = _ at h
  unfold load_images at h
  dsimp only at h
  obtain ⟨d, _, h⟩ := q5_bind h
  obtain ⟨s, hs, h⟩ := q5_bind h
  split at h
  · cases h
  rename_i ne
  cases h
  have key : ∀ r ∈ s.2, q5_sound r := by
    refine q5_loop 999999 _ s _ (fun s => ∀ r ∈ s.2, q5_sound r) (fun s => ∀ r ∈ s.2, q5_sound r) _
      (fun r m => absurd m (by simp)) (fun _ h => h) ?_ hs
    rintro i ⟨d, o⟩ r hP e
    have hP : ∀ r ∈ o, q5_sound r := hP.elim id id
    dsimp only at e
    cases hx : ifd.read_ifd d (ifd.Mode.Eager (α := α) (if ([(77 : Int), 77].isPrefixOf bytes.toList) = true then tiff_codec.ByteOrder.Big else tiff_codec.ByteOrder.Little)) with
    | error x => simp only [hx] at e; cases e; exact hP
    | ok p =>
      obtain ⟨raw, d'⟩ := p
      have good := (q5_push hP (GrMeta.read_ifd_sizes _ _ _ _ hx)).2
      simp only [hx] at e
      change (if _ then _ else _) = _ at e
      split at e
      · cases e; exact good
      · cases hn : outside.Decoder.next_image (α := α) d' with
        | error x => simp only [hn] at e; cases e; exact good
        | ok d'' => simp only [hn] at e; cases e; exact good
  exact ⟨by simpa [Array.size_pos_iff] using ne, key⟩

/-- **A TIFF read by pieces gives at least one image, and only sound ones**, as when it is read whole; when one of its images cannot be
read by pieces, the answer is `none` and the caller reads the whole file. -/
theorem q5_load_lazy (file : grid_file.GridFile α) (out : Array (RawIfd α)) (h : geotiff.load_lazy file = .ok (some out)) :
    0 < out.size ∧ ∀ raw ∈ out, raw.width ≠ 0 ∧ raw.height ≠ 0 ∧ raw.width ≤ 2 ^ 31 - 1 ∧ raw.height ≤ 2 ^ 31 - 1 ∧ 1 ≤ raw.spp ∧
      ((raw.scale.size = 0 ∧ raw.offset.size = 0) ∨
        ((raw.scale.size : Int) = raw.spp ∧ (raw.offset.size : Int) = raw.spp)) := by
  change load_lazy_images file = _ at h
  unfold load_lazy_images at h
  dsimp only at h
  obtain ⟨bytes, _, h⟩ := q5_bind h
  obtain ⟨d, _, h⟩ := q5_bind h
  obtain ⟨s, hs, h⟩ := q5_bind h
  have key : (s.1 = none ∧ 0 < s.2.2.size ∧ ∀ r ∈ s.2.2, q5_sound r) ∨ s.1 = some none := by
    refine q5_loop 999999 _ s _ (fun s => s.1 = none ∧ ∀ r ∈ s.2.2, q5_sound r)
      (fun s => s.1 = none ∧ 0 < s.2.2.size ∧ ∀ r ∈ s.2.2, q5_sound r)
      (fun s => (s.1 = none ∧ 0 < s.2.2.size ∧ ∀ r ∈ s.2.2, q5_sound r) ∨ s.1 = some none)
      ⟨rfl, fun r m => absurd m (by simp)⟩ (fun _ h => .inl h) ?_ hs
    rintro i ⟨a, d, o⟩ r hs e
    have ha : a = none := hs.elim (·.1) (·.1)
    have hP : ∀ r ∈ o, q5_sound r := hs.elim (·.2) (·.2.2)
    clear hs
    subst ha
    dsimp only at e
    generalize hm : ifd.Mode.Lazy file _ _ = mode at e
    cases hx : ifd.read_ifd d mode with
    | error x =>
      simp only [hx] at e
      cases x with
      | NotLazy => cases e; exact .inr rfl
      | Invalid =>
        change (if _ then _ else _) = _ at e
        split at e
        · cases e
        · rename_i ne
          cases e
          exact .inl ⟨rfl, by simpa [Array.size_pos_iff] using ne, hP⟩
    | ok p =>
      obtain ⟨raw, d'⟩ := p
      have good := q5_push hP (GrMeta.read_ifd_sizes _ _ _ _ hx)
      simp only [hx] at e
      change (if _ then _ else _) = _ at e
      split at e
      · cases e; exact .inl ⟨rfl, good⟩
      · cases hn : outside.Decoder.next_image (α := α) d' with
        | error x => simp only [hn] at e; cases e; exact .inl ⟨rfl, good⟩
        | ok d'' => simp only [hn] at e; cases e; exact ⟨rfl, good⟩
  rcases key with ⟨k, good⟩ | k
  · rw [k] at h; cases h; exact good
  · rw [k] at h; cases h

/-- **What the TIFF reader opens is seen as a TIFF**, by its four first bytes, and so is never taken for a grid of another format:
`II` then 42 low byte first, or `MM` then 42 high byte first. The bytes are between 0 and 255. -/
theorem q5_is_tiff (bytes : Array Int) (range : ∀ b ∈ bytes, 0 ≤ b ∧ b < 256) (d : outside.Decoder)
    (h : outside.Decoder.of (α := α) bytes = .ok d) : geotiff.is_tiff (α := α) bytes = true := by
  have at' : ∀ k : Int, 0 ≤ k → k < 4 → outside.byte_at (α := α) bytes k = Rs.idx bytes k := by
    intro k k0 k1
    unfold outside.byte_at Rs.getO Rs.idx
    rw [show Rs.wrapU 64 k = k by unfold Rs.wrapU; omega, Array.getD_eq_getD_getElem?]
    cases bytes[k.toNat]? <;> rfl
  have in' : ∀ k : Int, 0 ≤ Rs.idx bytes k ∧ Rs.idx bytes k < 256 := by
    intro k
    unfold Rs.idx Array.getD
    split
    · exact range _ (Array.getElem_mem _)
    · decide
  have two : Rs.rangeI 0 2 = #[0, 1] := by decide +kernel
  have four : Rs.rangeI 0 4 = #[0, 1, 2, 3] := by decide +kernel
  have num2 : ∀ big : Bool, outside.number_at (α := α) bytes big 2 2 =
      if big = true then Rs.idx bytes 2 * 256 + Rs.idx bytes 3 else Rs.idx bytes 3 * 256 + Rs.idx bytes 2 := by
    intro big
    unfold outside.number_at
    rw [two]
    cases big <;> simp [at' 2 (by norm_num) (by norm_num), at' 3 (by norm_num) (by norm_num)]
  unfold outside.Decoder.of at h
  simp only [at' 0 (by norm_num) (by norm_num), at' 1 (by norm_num) (by norm_num)] at h
  generalize hb : (decide (Rs.idx bytes 0 = 77) && decide (Rs.idx bytes 1 = 77)) = big at h
  split at h
  · cases h
  rename_i c1
  split at h
  · cases h
  rename_i c2
  rw [num2] at c2
  unfold outside.Decoder.at_next at h
  dsimp only at h
  split at h
  · cases h
  rename_i c3
  have size : 4 < bytes.size := by
    by_contra c
    refine c3 (.inl ?_)
    have z : ∀ k : Int, 4 ≤ k → k < 8 → outside.byte_at (α := α) bytes k = 0 := by
      intro k k0 k1
      unfold outside.byte_at Rs.getO
      rw [show Rs.wrapU 64 k = k by unfold Rs.wrapU; omega, Array.getElem?_eq_none (by omega)]
    unfold outside.number_at
    rw [four]
    cases big <;> simp [z]
  have h2 := in' 2
  have h3 := in' 3
  unfold geotiff.is_tiff
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ge_iff_le, Int.ofNat_eq_natCast] at c1 hb ⊢
  cases big with
  | true =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [if_true, ne_eq, not_not] at c2
    exact ⟨⟨by omega, .inr hb⟩, .inl (.inl (.inr (by omega)))⟩
  | false =>
    simp only [Bool.false_eq_true, not_false_eq_true, true_and, not_not] at c1
    simp only [Bool.false_eq_true, if_false, ne_eq, not_not] at c2
    exact ⟨⟨by omega, .inl c1⟩, .inl (.inl (.inl (by omega)))⟩

/-! ## A chunk loaded again -/

/-- **A chunk brought back has the size its place in the image asks for**, read as it is or decoded here (LZW, PackBits). -/
theorem q5_load_size (t : tiles.LazyIfd α) (chunk : Int) (values : Array α) (h : t.load chunk = .ok values)
    (direct : t.reading ≠ .Decoded) :
    (values.size : Int) = tiles.Geometry.expected_len (α := α) t.geo (tiles.Geometry.plane_tile (α := α) t.geo chunk) := by
  unfold tiles.LazyIfd.load at h
  dsimp only at h
  split at h
  · rename_i r
    obtain ⟨v, hv, h⟩ := q5_bind h
    cases h
    exact (tiles.GrTiles.read_raw_spec t chunk _ hv).1
  · rename_i r; exact absurd r direct
  · obtain ⟨v, hv, h⟩ := q5_bind h
    cases h
    exact tiles.GrTiles.read_coded_size t chunk _ _ hv

/-- **A chunk decoded by the TIFF reader has whole rows of a tile**: as many as the part of the tile inside the image, each as wide as
a tile, for an image of positive sides and bands. -/
theorem q5_load_decoded (t : tiles.LazyIfd α) (chunk w hh : Int) (values : Array α) (h : t.load chunk = .ok values)
    (decoded : t.reading = .Decoded)
    (dims : tiles.Geometry.data_dims (α := α) t.geo (tiles.Geometry.plane_tile (α := α) t.geo chunk) = (w, hh))
    (w0 : 0 ≤ w) (w1 : w ≤ t.geo.tile_w) (h0 : 0 ≤ hh) (s0 : 0 ≤ t.geo.chunk_spp) :
    (values.size : Int) = t.geo.tile_w * t.geo.chunk_spp * hh := by
  unfold tiles.LazyIfd.load at h
  dsimp only at h
  rw [decoded] at h
  obtain ⟨v, hv, h⟩ := q5_bind h
  cases h
  exact (tiles.GrTiles.decode_chunk_spec t chunk w hh _ hv dims w0 w1 h0 s0).choose_spec.2.1

/-- **A calculation whose chunks are all there is done once and its answer given as it is**, failure included, and the file is not said to
have changed. The model keeps every chunk, so this is the only case it has. -/
theorem q5_passes {β : Type} [Inhabited β] (body : Unit → Except engine.TransformError β) :
    tiles.passes (α := α) body = body () ∧ tiles.passes_watch (α := α) body = (body (), false) := by
  have r : Rs.rangeI 0 16 = #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by decide +kernel
  constructor
  · unfold tiles.passes
    simp only [tiles.MAX_PASSES, r]
    cases h : body () <;> simp [tiles.take_missing, h, bind, Except.bind, pure, Except.pure]
  · unfold tiles.passes_watch
    simp only [tiles.MAX_PASSES, r]
    simp [tiles.take_missing]

end ProjModel.Gen.projections.gridshift.Q5Images

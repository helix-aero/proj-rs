import ProjProofs.Projections.U6Place
import ProjModel.Gen.projections.gridshift.tiles.s05

/-! # A chunk decoded, then spread on the whole width of a tile, as the source writes it -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProjModel.U6Decode

open Gen.projections.gridshift Gen.projections.gridshift.tiles U6Place

variable {α : Type} [Num α]

/-- The rows of `width` samples, each put at the start of a row of `stride` samples; what is not covered is zero. -/
def u6_spread (values : Array α) (width stride rows : ℕ) : Array α :=
  u6_grid (Array.replicate (stride * rows) (0.0 : α)) (fun r i => r * stride + i) (fun r i => Rs.idx values ((r * width + i : ℕ) : ℤ)) width rows

/-- What stops the copy: no sample in a row, fewer rows than the tile has, samples that are not whole rows, or a tile too large for 64 bits. -/
def U6Bad (values : Array α) (width stride rows : ℕ) : Prop :=
  width = 0 ∨ values.size < width * rows ∨ ¬ width ∣ values.size ∨ 2 ^ 64 ≤ stride ∨ 2 ^ 64 ≤ stride * rows

theorem u6_row_end (r rows width stride : ℕ) (h : width ≤ stride) (hr : r < rows) : r * stride + width ≤ stride * rows := by
  have := Nat.mul_le_mul_right stride (show r + 1 ≤ rows from hr)
  rw [Nat.succ_mul, Nat.mul_comm rows] at this
  omega

theorem u6_spread_get (values : Array α) (width stride rows : ℕ) (h : width ≤ stride) (hv : width * rows ≤ values.size) :
    (u6_spread values width stride rows).size = stride * rows ∧ ∀ r < rows,
      (∀ i < width, (u6_spread values width stride rows)[r * stride + i]? = values[r * width + i]?) ∧
        ∀ i, width ≤ i → i < stride → (u6_spread values width stride rows)[r * stride + i]? = some 0.0 := by
  have sz : (Array.replicate (stride * rows) (0.0 : α)).size = stride * rows := Array.size_replicate
  obtain ⟨g1, g2⟩ := u6_grid_get (Array.replicate (stride * rows) (0.0 : α)) (fun r i => r * stride + i) (fun r i => Rs.idx values ((r * width + i : ℕ) : ℤ)) width rows
    (fun r hr r' hr' i hi i' hi' e => u6_pair stride r i r' i' (by omega) (by omega) e)
    (fun r hr i hi => by have := u6_row_end r rows width stride h hr; rw [sz]; omega)
  refine ⟨(u6_grid_size _ _ _ _ _).trans sz, fun r hr => ⟨fun i hi => ?_, fun i h1 h2 => ?_⟩⟩
  · refine (g1 r hr i hi).trans (u6_some values _ ?_)
    have := u6_row_end r rows width width le_rfl hr
    omega
  · refine (g2 _ fun r' hr' i' hi' e => ?_).trans ?_
    · have := u6_pair stride r' i' r i (by omega) h2 e; omega
    · have := u6_row_end r rows (i + 1) stride (by omega) hr
      rw [Array.getElem?_replicate, ite_eq_left (by omega)]

open Classical in
theorem u6_copy (values : Array α) (wide tile spp rows : ℕ) (h : wide ≤ tile) :
    (Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) ((wide : ℤ) * (spp : ℤ))) () >>= fun row => Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (row * (rows : ℤ))) () >>= fun all =>
      if (row = 0 ∨ Int.ofNat values.size < all) ∨ Int.tmod (Int.ofNat values.size) row ≠ 0 then .error ()
      else Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) ((tile : ℤ) * (spp : ℤ))) () >>= fun stride => Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (stride * (rows : ℤ))) () >>= fun size =>
        (forIn (Rs.rangeI 0 (rows : ℤ)) (Array.replicate size.toNat (0.0 : α)) fun r s =>
          Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (r * stride)) () >>= fun start => Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) (start + row)) () >>= fun stop =>
            if stop > Int.ofNat s.size then .error ()
            else (forIn (Rs.rangeI 0 row) s fun column s => (pure (ForInStep.yield (Rs.setIdx s (start + column) (Rs.idx values (r * row + column)))) : Except Unit _)) >>= fun s => pure (ForInStep.yield s)) >>=
          fun s => pure s) =
      if U6Bad values (wide * spp) (tile * spp) rows then .error () else .ok (u6_spread values (wide * spp) (tile * spp) rows) := by
  have ws : wide * spp ≤ tile * spp := Nat.mul_le_mul_right spp h
  have rs : wide * spp * rows ≤ tile * spp * rows := Nat.mul_le_mul_right rows ws
  have e1 : (wide : ℤ) * (spp : ℤ) = ((wide * spp : ℕ) : ℤ) := by push_cast; rfl
  have e2 : (tile : ℤ) * (spp : ℤ) = ((tile * spp : ℕ) : ℤ) := by push_cast; rfl
  rw [e1, e2]
  generalize wide * spp = w at *
  generalize tile * spp = t at *
  have e3 : (w : ℤ) * (rows : ℤ) = ((w * rows : ℕ) : ℤ) := by push_cast; rfl
  have e4 : (t : ℤ) * (rows : ℤ) = ((t * rows : ℕ) : ℤ) := by push_cast; rfl
  have big : (Int.ofNat values.size) = (values.size : ℤ) := rfl
  have dv : (Int.tmod (values.size : ℤ) (w : ℤ) ≠ 0) ↔ ¬ w ∣ values.size := by rw [← Int.natCast_dvd_natCast, Int.dvd_iff_tmod_eq_zero]
  unfold U6Bad
  by_cases f1 : w < 2 ^ 64
  swap
  · rw [u6_stage (w : ℤ) (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [u6_stage (w : ℤ) (by omega), ite_eq_left (by omega), e3, u6_stage ((w * rows : ℕ) : ℤ) (by omega)]
  by_cases f2 : w * rows < 2 ^ 64
  swap
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [ite_eq_left (by omega), big]
  simp only [dv]
  by_cases f3 : (w = 0 ∨ values.size < w * rows) ∨ ¬ w ∣ values.size
  · rw [ite_eq_left ?_, ite_eq_left ?_]
    · rcases f3 with (h | h) | h <;> simp [h]
    · rcases f3 with (h | h) | h
      · exact .inl (.inl (by omega))
      · exact .inl (.inr (by omega))
      · exact .inr h
  have f3' : w ≠ 0 ∧ ¬ values.size < w * rows ∧ w ∣ values.size := by
    refine ⟨fun c => f3 (.inl (.inl c)), fun c => f3 (.inl (.inr c)), ?_⟩
    by_contra c; exact f3 (.inr c)
  rw [ite_eq_right (by rintro ((c | c) | c); exacts [f3'.1 (by omega), f3'.2.1 (by omega), c f3'.2.2]), u6_stage (t : ℤ) (by omega)]
  by_cases f4 : t < 2 ^ 64
  swap
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [ite_eq_left (by omega), e4, u6_stage ((t * rows : ℕ) : ℤ) (by omega)]
  by_cases f5 : t * rows < 2 ^ 64
  swap
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [ite_eq_left (by omega), ite_eq_right (by rintro (c | c | c | c | c); exacts [f3'.1 c, f3'.2.1 c, c f3'.2.2, by omega, by omega]), Int.toNat_natCast]
  refine (u6_rows_bind _ (fun r i => r * t + i) (fun r i => Rs.idx values ((r * w + i : ℕ) : ℤ)) w (fun _ => True) _ rows (fun r hr s hs => ?_)).trans ?_
  · have en := u6_row_end r rows w t ws hr
    rw [Array.size_replicate] at hs
    have e5 : (r : ℤ) * (t : ℤ) = ((r * t : ℕ) : ℤ) := by push_cast; rfl
    rw [e5, u6_stage ((r * t : ℕ) : ℤ) (by omega), ite_eq_left (by omega), u6_stage _ (by omega), ite_eq_left (by omega), ite_eq_right (by rw [hs]; show ¬ _ > ((t * rows : ℕ) : ℤ); omega), ite_eq_left trivial]
    rw [u6_fill_loop s (fun i => r * t + i) (fun i => Rs.idx values ((r * w + i : ℕ) : ℤ)) w _ (fun i hi s => ?_)]
    · rfl
    · show Except.ok (ForInStep.yield (Rs.setIdx s (((r * t : ℕ) : ℤ) + (i : ℤ)) (Rs.idx values ((r : ℤ) * (w : ℤ) + (i : ℤ))))) = _
      rw [show (r : ℤ) * (w : ℤ) + (i : ℤ) = ((r * w + i : ℕ) : ℤ) by push_cast; rfl]
      rfl
  · rw [ite_eq_left (fun _ _ => trivial)]; rfl

/-- The samples the decoder gives for a chunk: its place is known and its size is of 64 bits, the file is read whole and is a TIFF, its image is found, the bytes of the chunk are there, and the decoder
gives numbers. -/
def U6Reads (self : LazyIfd α) (chunk : ℤ) (values : Array α) : Prop :=
  ∃ place bytes first decoder window decoded, Rs.getO self.places chunk = some place ∧ (0 ≤ place.2 ∧ place.2 ≤ 2 ^ 64 - 1) ∧ Gen.outside.whole_file self.file = .ok bytes ∧
    Gen.outside.Decoder.of (α := α) bytes = .ok first ∧ first.seek_to_image (α := α) self.ifd = .ok decoder ∧ self.read_file place.1 place.2 = .ok window ∧
    (0 ≤ chunk ∧ chunk ≤ 2 ^ 32 - 1) ∧ decoder.read_chunk (α := α) chunk = .ok decoded ∧ geotiff.samples.to_f32 decoded = .ok values

theorem u6_ok_bind {ε β γ : Type} (x : β) (f : β → Except ε γ) : (Except.ok x >>= f) = f x := rfl
theorem u6_okOr_some {ε β : Type} (x : β) (e : ε) : Rs.okOr (some x) e = .ok x := rfl

open Classical in
theorem u6_copy_plain (values : Array α) (wide tile spp rows : ℕ) (h : wide ≤ tile) :
    (if (wide : ℤ) * (spp : ℤ) = 0 ∨ Int.ofNat values.size < (wide : ℤ) * (spp : ℤ) * (rows : ℤ) then .error () else
      (forIn (Rs.rangeI 0 (rows : ℤ)) (Array.replicate (Int.toNat ((tile : ℤ) * (spp : ℤ) * (rows : ℤ))) (0.0 : α)) fun r s =>
        (forIn (Rs.rangeI 0 ((wide : ℤ) * (spp : ℤ))) s fun column s => (pure (ForInStep.yield (Rs.setIdx s (r * ((tile : ℤ) * (spp : ℤ)) + column) (Rs.idx values (r * ((wide : ℤ) * (spp : ℤ)) + column)))) : Except Unit _)) >>=
          fun s => pure (ForInStep.yield s)) >>= fun s => pure s) =
      if wide * spp = 0 ∨ values.size < wide * spp * rows then .error () else .ok (u6_spread values (wide * spp) (tile * spp) rows) := by
  have ws : wide * spp ≤ tile * spp := Nat.mul_le_mul_right spp h
  have e1 : (wide : ℤ) * (spp : ℤ) = ((wide * spp : ℕ) : ℤ) := by push_cast; rfl
  have e2 : (tile : ℤ) * (spp : ℤ) = ((tile * spp : ℕ) : ℤ) := by push_cast; rfl
  rw [e1, e2]
  generalize wide * spp = w at *
  generalize tile * spp = t at *
  have e3 : (w : ℤ) * (rows : ℤ) = ((w * rows : ℕ) : ℤ) := by push_cast; rfl
  have e4 : (t : ℤ) * (rows : ℤ) = ((t * rows : ℕ) : ℤ) := by push_cast; rfl
  have big : (Int.ofNat values.size) = (values.size : ℤ) := rfl
  rw [e3, e4, big, Int.toNat_natCast]
  by_cases f : w = 0 ∨ values.size < w * rows
  · rw [ite_eq_left f, ite_eq_left (by omega)]
  rw [ite_eq_right f, ite_eq_right (by omega)]
  refine (u6_rows_bind _ (fun r i => r * t + i) (fun r i => Rs.idx values ((r * w + i : ℕ) : ℤ)) w (fun _ => True) _ rows (fun r hr s hs => ?_)).trans ?_
  · rw [u6_fill_loop s (fun i => r * t + i) (fun i => Rs.idx values ((r * w + i : ℕ) : ℤ)) w _ (fun i hi s => ?_), ite_eq_left trivial]
    · rfl
    · show Except.ok (ForInStep.yield (Rs.setIdx s ((r : ℤ) * (t : ℤ) + (i : ℤ)) (Rs.idx values ((r : ℤ) * (w : ℤ) + (i : ℤ))))) = _
      rw [show (r : ℤ) * (w : ℤ) + (i : ℤ) = ((r * w + i : ℕ) : ℤ) by push_cast; rfl, show (r : ℤ) * (t : ℤ) + (i : ℤ) = ((r * t + i : ℕ) : ℤ) by push_cast; rfl]
      rfl
  · rw [ite_eq_left (fun _ _ => trivial)]; rfl

open Classical in
/-- What the decoding of a chunk is, once its samples are read: refused, or spread on rows of the width of a tile. `wide` and `rows` are the sides of what the image has of this tile. -/
theorem u6_decode_read (self : LazyIfd α) (chunk : ℤ) (values : Array α) (hr : U6Reads self chunk values) (g1 : 0 ≤ self.geo.tile_w) (g2 : 0 ≤ self.geo.tile_h)
    (g3 : 0 ≤ self.geo.chunk_spp) :
    let dims := self.geo.data_dims (α := α) (self.geo.plane_tile (α := α) chunk)
    let width := dims.1.toNat * self.geo.chunk_spp.toNat
    let stride := self.geo.tile_w.toNat * self.geo.chunk_spp.toNat
    self.decode_chunk_written chunk = (if U6Bad values width stride dims.2.toNat then .error () else .ok (u6_spread values width stride dims.2.toNat)) ∧
      self.decode_chunk chunk = (if width = 0 ∨ values.size < width * dims.2.toNat then .error () else .ok (u6_spread values width stride dims.2.toNat)) := by
  dsimp only
  obtain ⟨place, bytes, first, decoder, window, decoded, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hr
  have dims : 0 ≤ (self.geo.data_dims (α := α) (self.geo.plane_tile (α := α) chunk)).1 ∧ (self.geo.data_dims (α := α) (self.geo.plane_tile (α := α) chunk)).1 ≤ self.geo.tile_w ∧
      0 ≤ (self.geo.data_dims (α := α) (self.geo.plane_tile (α := α) chunk)).2 := by
    unfold Geometry.data_dims Rs.imin Rs.imax
    dsimp only
    omega
  have w32 : Rs.wrapU 32 chunk = chunk := Int.emod_eq_of_lt h7.1 (by have := h7.2; norm_num only at this ⊢; omega)
  constructor
  · unfold LazyIfd.decode_chunk_written
    dsimp only
    rw [h1, h3]
    simp only [u6_okOr_some, u6_ok_bind, h4, h5, h6, h8, h9, h2, h7, and_self, ite_true, Except.mapError, Except.map]
    generalize self.geo.data_dims (α := α) (self.geo.plane_tile (α := α) chunk) = d at *
    obtain ⟨wide, rows⟩ := d
    dsimp only at dims ⊢
    obtain ⟨wide, rfl⟩ := Int.eq_ofNat_of_zero_le dims.1
    obtain ⟨rows, rfl⟩ := Int.eq_ofNat_of_zero_le dims.2.2
    obtain ⟨tile, ht⟩ := Int.eq_ofNat_of_zero_le g1
    obtain ⟨spp, hs⟩ := Int.eq_ofNat_of_zero_le g3
    rw [ht] at dims ⊢
    rw [hs]
    simp only [Int.toNat_natCast]
    exact u6_copy values wide tile spp rows (by omega)
  · unfold LazyIfd.decode_chunk
    dsimp only
    rw [h3]
    simp only [u6_okOr_some, u6_ok_bind, h4, h5, w32, h8, h9]
    generalize self.geo.data_dims (α := α) (self.geo.plane_tile (α := α) chunk) = d at *
    obtain ⟨wide, rows⟩ := d
    dsimp only at dims ⊢
    obtain ⟨wide, rfl⟩ := Int.eq_ofNat_of_zero_le dims.1
    obtain ⟨rows, rfl⟩ := Int.eq_ofNat_of_zero_le dims.2.2
    obtain ⟨tile, ht⟩ := Int.eq_ofNat_of_zero_le g1
    obtain ⟨spp, hs⟩ := Int.eq_ofNat_of_zero_le g3
    rw [ht] at dims ⊢
    rw [hs]
    simp only [Int.toNat_natCast]
    exact u6_copy_plain values wide tile spp rows (by omega)

theorem u6_bind_ok {β γ : Type} {x : Except Unit β} {f : β → Except Unit γ} {y : γ} (h : (x >>= f) = .ok y) : ∃ v, x = .ok v ∧ f v = .ok y := by
  cases x with
  | error e => cases h
  | ok v => exact ⟨v, rfl, h⟩

theorem u6_map_error {ε β : Type} {x : Except ε β} {y : β} (h : Except.mapError (fun _ => ()) x = .ok y) : x = .ok y := by
  cases x with
  | error e => cases h
  | ok v => cases h; rfl

/-- With no samples read there is no answer. -/
theorem u6_decode_reads (self : LazyIfd α) (chunk : ℤ) (out : Array α) (h : self.decode_chunk_written chunk = .ok out) : ∃ values, U6Reads self chunk values := by
  unfold LazyIfd.decode_chunk_written at h
  dsimp only at h
  obtain ⟨place, h1, h⟩ := u6_bind_ok h
  obtain ⟨size, h2, h⟩ := u6_bind_ok h
  obtain ⟨bytes, h3, h⟩ := u6_bind_ok h
  obtain ⟨first, h4, h⟩ := u6_bind_ok h
  have p1 : Rs.getO self.places chunk = some place := by
    cases hp : Rs.getO self.places chunk with
    | none => rw [hp] at h1; cases h1
    | some q => rw [hp] at h1; injection h1 with h1; rw [h1]
  have p2 : (0 ≤ place.2 ∧ place.2 ≤ 2 ^ 64 - 1) ∧ size = place.2 := by
    have := u6_map_error h2
    split at this
    · next c => injection this with this; exact ⟨c, this.symm⟩
    · cases this
  cases h5 : first.seek_to_image (α := α) self.ifd with
  | error e =>
    rw [h5] at h
    obtain ⟨u, h6, h⟩ := u6_bind_ok h
    cases h6
  | ok decoder =>
    rw [h5] at h
    dsimp only at h
    obtain ⟨u, h6, h⟩ := u6_bind_ok h
    obtain ⟨window, h7, h⟩ := u6_bind_ok h
    obtain ⟨index, h8, h⟩ := u6_bind_ok h
    obtain ⟨decoded, h9, h⟩ := u6_bind_ok h
    obtain ⟨values, h10, h⟩ := u6_bind_ok h
    have p3 : (0 ≤ chunk ∧ chunk ≤ 2 ^ 32 - 1) ∧ index = chunk := by
      have := u6_map_error h8
      split at this
      · next c => injection this with this; exact ⟨c, this.symm⟩
      · cases this
    refine ⟨values, place, bytes, first, decoder, window, decoded, p1, p2.1, h3, h4, h5, ?_, p3.1, ?_, h10⟩
    · rw [← p2.2]; exact h7
    · rw [← p3.2]; exact u6_map_error h9

/-- The answer of the reader the source writes: `out` is given exactly when samples are read, none of the refusals of `U6Bad` holds, and `out` is these samples spread on rows of the width of a tile.
It is then what the stand-in gives. -/
theorem u6_decode (self : LazyIfd α) (chunk : ℤ) (out : Array α) (g1 : 0 ≤ self.geo.tile_w) (g2 : 0 ≤ self.geo.tile_h) (g3 : 0 ≤ self.geo.chunk_spp) :
    let dims := self.geo.data_dims (α := α) (self.geo.plane_tile (α := α) chunk)
    let width := dims.1.toNat * self.geo.chunk_spp.toNat
    let stride := self.geo.tile_w.toNat * self.geo.chunk_spp.toNat
    (self.decode_chunk_written chunk = .ok out ↔ ∃ values, U6Reads self chunk values ∧ ¬ U6Bad values width stride dims.2.toNat ∧ out = u6_spread values width stride dims.2.toNat) ∧
      (self.decode_chunk_written chunk = .ok out → self.decode_chunk chunk = .ok out) := by
  dsimp only
  have main := fun values hr => u6_decode_read self chunk values hr g1 g2 g3
  dsimp only at main
  constructor
  · constructor
    · intro h
      obtain ⟨values, hr⟩ := u6_decode_reads self chunk out h
      rw [(main values hr).1] at h
      split at h
      · cases h
      · next b => injection h with h; exact ⟨values, hr, b, h.symm⟩
    · rintro ⟨values, hr, b, rfl⟩
      rw [(main values hr).1, ite_eq_right b]
  · intro h
    obtain ⟨values, hr⟩ := u6_decode_reads self chunk out h
    rw [(main values hr).1] at h
    rw [(main values hr).2]
    split at h
    · cases h
    · next b =>
      rw [ite_eq_right (fun c => b (by unfold U6Bad; rcases c with c | c <;> [exact .inl c; exact .inr (.inl c)]))]
      exact h

end ProjModel.U6Decode

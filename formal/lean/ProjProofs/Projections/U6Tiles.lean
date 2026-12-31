import ProjProofs.Projections.U6Place
import ProjModel.Gen.projections.gridshift.tiles.s05

/-! # The tiles of a grid read by chunk, as the source writes them -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProjModel.U6Tiles

open Gen.projections.gridshift Gen.projections.gridshift.tiles U6Place

variable {α : Type} [Num α]

/-! ## One strip cut into several -/

theorem u6_range_zero : Array.range 0 = #[] := rfl

/-- The bytes of the first `i` strips of `strip` bytes, out of `count`. -/
def u6_used (strip count : ℤ) (i : ℕ) : ℤ := min (i * strip) count

def u6_places (offset count strip : ℤ) (n : ℕ) : Array (ℤ × ℤ) :=
  (Array.range n).map fun i => (if u6_used strip count (i + 1) - u6_used strip count i = 0 then 0 else offset + u6_used strip count i, u6_used strip count (i + 1) - u6_used strip count i)

theorem u6_used_step (strip count : ℤ) (i : ℕ) (hs : 0 ≤ strip) : u6_used strip count (i + 1) = u6_used strip count i + min strip (count - u6_used strip count i) := by
  have : ((i + 1 : ℕ) : ℤ) * strip = i * strip + strip := by push_cast; ring
  unfold u6_used
  rw [this]
  omega

/-- The strips that the source lists are `u6_places`. -/
theorem u6_strip_places (offset count strip : ℤ) (hs : 0 ≤ strip) (hc : 0 ≤ count) (n : ℕ) :
    strip_places (α := α) offset count strip n = u6_places offset count strip n := by
  have l : ∀ (body : ℤ → ℤ × ℤ × Array (ℤ × ℤ) → Id (ForInStep (ℤ × ℤ × Array (ℤ × ℤ)))),
      (∀ i s, body i s = pure (.yield (s.1 - min strip s.1, s.2.1 + min strip s.1, s.2.2.push (if min strip s.1 = 0 then 0 else s.2.1, min strip s.1)))) →
      ∀ m k, k + m = n → forIn ((List.range' k m).map fun j : ℕ => (j : ℤ)) (count - u6_used strip count k, offset + u6_used strip count k, u6_places offset count strip k) body =
      pure (count - u6_used strip count n, offset + u6_used strip count n, u6_places offset count strip n) := by
    intro body hb m
    induction m with
    | zero => intro k hk; obtain rfl : k = n := by omega
              rfl
    | succ m ih =>
      intro k hk
      rw [List.range'_succ, List.map_cons, List.forIn_cons, hb, pure_bind]
      have st := u6_used_step strip count k hs
      have e : u6_places offset count strip (k + 1) = (u6_places offset count strip k).push (if min strip (count - u6_used strip count k) = 0 then 0 else offset + u6_used strip count k, min strip (count - u6_used strip count k)) := by
        unfold u6_places
        rw [Array.range_succ, Array.map_append]
        simp [st]
      have := ih (k + 1) (by omega)
      rw [e, st] at this
      dsimp only
      rw [← this]
      congr 1
      simp only [Prod.mk.injEq, and_true]
      omega
  have z : u6_used strip count 0 = 0 := by unfold u6_used; simp [hc]
  have e : (Rs.rangeI 0 (n : ℤ)).toList = (List.range' 0 n).map fun j : ℕ => (j : ℤ) := by simp [Rs.rangeI, List.range_eq_range']
  unfold strip_places
  dsimp only
  rw [← Array.forIn_toList, e]
  have w := l _ (fun i s => rfl) n 0 (by omega)
  rw [z, sub_zero, add_zero, show u6_places offset count strip 0 = #[] by simp [u6_places, u6_range_zero]] at w
  exact congrArg (fun r : Id (ℤ × ℤ × Array (ℤ × ℤ)) => (r >>= fun s => pure s.2.2 : Id (Array (ℤ × ℤ)))) w

/-- The strips follow each other from `offset` on: strip `i` has the bytes from `i strip` to `(i + 1) strip`, stopped at `count`; one with no byte is at 0. Together they have the first `n strip` bytes. -/
theorem u6_places_get (offset count strip : ℤ) (hs : 0 ≤ strip) (hc : 0 ≤ count) (n : ℕ) :
    (u6_places offset count strip n).size = n ∧ ((u6_places offset count strip n).map Prod.snd).sum = min (n * strip) count ∧
      ∀ i < n, ∃ start bytes, (u6_places offset count strip n)[i]? = some (start, bytes) ∧ 0 ≤ bytes ∧ bytes ≤ strip ∧ min (i * strip) count + bytes = min ((i + 1 : ℕ) * strip) count ∧
        (bytes = 0 → start = 0) ∧ (bytes ≠ 0 → start = offset + i * strip) := by
  refine ⟨by simp [u6_places], ?_, fun i hi => ?_⟩
  · induction n with
    | zero => simp [u6_places, hc, u6_range_zero]
    | succ n ih =>
      have e : (u6_places offset count strip (n + 1)).map Prod.snd = ((u6_places offset count strip n).map Prod.snd).push (u6_used strip count (n + 1) - u6_used strip count n) := by
        unfold u6_places
        rw [Array.range_succ, Array.map_append]
        simp
      rw [e, Array.sum_push, ih]
      unfold u6_used
      omega
  · have st := u6_used_step strip count i hs
    refine ⟨_, _, by unfold u6_places; rw [Array.getElem?_map, Array.getElem?_range, ite_eq_left hi]; rfl, ?_⟩
    have le : 0 ≤ (i : ℤ) * strip := mul_nonneg (by omega) hs
    have ex : ((i + 1 : ℕ) : ℤ) * strip = i * strip + strip := by push_cast; ring
    unfold u6_used
    rw [ex]
    refine ⟨by omega, by omega, by omega, fun h => ite_eq_left h, fun h => ?_⟩
    rw [ite_eq_right h]
    omega

/-- The image when its only strip is cut: strips of about 8 KiB, whole rows, one after the other. -/
def u6_cut (image : ImageTiles) : ImageTiles :=
  let row := (image.size.1 * image.spp * image.bits + 7) / 8
  let rows := max (8192 / row) 1
  let place := Rs.idx image.places 0
  { image with places := u6_places place.1 place.2 (rows * row) ((image.size.2 + rows - 1) / rows).toNat, tile := (image.tile.1, rows) }

/-- The image is one uncompressed strip whose samples are side by side, longer than what libtiff reads at once. -/
def U6Long (image : ImageTiles) : Prop :=
  let row := (image.size.1 * image.spp * image.bits + 7) / 8
  row ≠ 0 ∧ max (8192 / row) 1 < image.tile.2

/-- The strips of `u6_cut` are at most a million, or the file, of `file_size` bytes, is long enough to hold all of them but the last. -/
def U6Held (image : ImageTiles) (file_size : Option ℤ) : Prop :=
  let row := (image.size.1 * image.spp * image.bits + 7) / 8
  let rows := max (8192 / row) 1
  let strips := (image.size.2 + rows - 1) / rows
  strips ≤ 1000000 ∨ ∃ size, file_size = some size ∧ (Rs.idx image.places 0).1 < size ∧
    max 0 (min (2 ^ 64 - 1) ((strips - 1) * (rows * row))) ≤ size - (Rs.idx image.places 0).1

theorem u6_held (strips part offset : ℤ) (file_size : Option ℤ) :
    (strips > 1000000 ∧ ¬ ((Option.map (fun size : ℤ => decide (offset < size) && decide (part ≤ size - offset)) file_size).getD false = true)) ↔
      ¬ (strips ≤ 1000000 ∨ ∃ size, file_size = some size ∧ offset < size ∧ part ≤ size - offset) := by
  cases file_size <;> simp

theorem u6_held_bool (strips part offset : ℤ) (file_size : Option ℤ) (h : Bool) (e : h = true ↔ ∃ size, file_size = some size ∧ offset < size ∧ part ≤ size - offset) :
    (strips > 1000000 ∧ ¬ h = true) ↔ ¬ (strips ≤ 1000000 ∨ ∃ size, file_size = some size ∧ offset < size ∧ part ≤ size - offset) := by
  rw [e, not_or, gt_iff_lt, not_le]

open Classical in
/-- What becomes of an uncompressed strip longer than what libtiff reads at once: refused when its end does not fit 64 bits, left whole when the file cannot hold its many pieces, cut otherwise. -/
noncomputable def u6_long (image : ImageTiles) (file_size : Option ℤ) : Except Unit ImageTiles :=
  if (Rs.idx image.places 0).1 + (Rs.idx image.places 0).2 ≤ 2 ^ 64 - 1 then
    .ok (if U6Held image file_size then u6_cut image else image)
  else .error ()

open Classical in
/-- An image comes out as it went in, unless it is a single uncompressed strip of samples side by side longer than what libtiff reads at once: it is then cut by `u6_cut`, when its pieces are at most a million or
the file can hold them. Such a strip is refused exactly when the bits of a row, or the samples of a row, or its end in the file, do not fit 64 bits. -/
theorem u6_chop (image : ImageTiles) (file_size : Option ℤ) (h1 : 0 ≤ image.size.1) (h2 : 0 ≤ image.size.2) (h3 : 0 ≤ image.spp ∧ image.spp < 2 ^ 64) (h4 : 0 ≤ image.bits) (h5 : 0 ≤ (Rs.idx image.places 0).2) (h6 : 0 ≤ (Rs.idx image.places 0).1) :
    chop_single_strip_written (α := α) image file_size =
      if image.places.size = 1 ∧ image.layout = .Strips ∧ image.storage = .Chunky ∧ image.reading = .Raw then
        if image.size.1 * image.spp ≤ 2 ^ 64 - 1 ∧ image.size.1 * image.spp * image.bits ≤ 2 ^ 64 - 1 then
          (if U6Long image then u6_long image file_size else .ok image) else .error ()
      else .ok image := by
  obtain ⟨⟨wide, high⟩, ⟨tile_w, tile_h⟩, spp, bits, format, order, layout, storage, reading, ifd, places⟩ := image
  dsimp only at h1 h2 h3 h4 h5 h6 ⊢
  have one : (Int.ofNat places.size ≠ 1) ↔ ¬ places.size = 1 := not_congr (by simp)
  unfold chop_single_strip_written
  dsimp only
  simp only [one, Bool.and_eq_true, decide_eq_true_eq]
  by_cases g1 : places.size = 1
  swap
  · rw [ite_eq_left g1, ite_eq_right (fun c => g1 c.1)]; rfl
  rw [ite_eq_right (not_not.2 g1)]
  by_cases g3 : reading = .Raw
  swap
  · rw [ite_eq_right (show ¬ (places.size = 1 ∧ layout = .Strips ∧ storage = .Chunky ∧ reading = .Raw) from fun c => g3 c.2.2.2)]
    cases reading with
    | Raw => exact absurd rfl g3
    | Decoded => simp only [Bool.false_eq_true, and_false, not_false_eq_true, ite_true]; rfl
    | Coded c => simp only [Bool.false_eq_true, and_false, not_false_eq_true, ite_true]; rfl
  subst g3
  simp only [and_true]
  by_cases g2 : layout = .Strips ∧ storage = .Chunky
  swap
  · rw [ite_eq_left g2, ite_eq_right (fun c => g2 c.2)]; rfl
  rw [ite_eq_right (not_not.2 g2), ite_eq_left (⟨g1, g2⟩ : _ ∧ _), ite_eq_left (show 0 ≤ spp ∧ spp ≤ 2 ^ 64 - 1 by omega)]
  have s0 : 0 ≤ wide * spp := mul_nonneg h1 h3.1
  have b0 : 0 ≤ wide * spp * bits := mul_nonneg s0 h4
  by_cases f1 : wide * spp ≤ 2 ^ 64 - 1
  swap
  · rw [ite_eq_right (fun c => f1 c.1)]
    simp only [Except.mapError, bind, Except.bind]
    rw [show Rs.checkedI 0 (2 ^ 64 - 1) (wide * spp) = none from ite_eq_right (by omega)]
    rfl
  by_cases f2 : wide * spp * bits ≤ 2 ^ 64 - 1
  swap
  · rw [ite_eq_right (fun c => f2 c.2)]
    simp only [Except.mapError, bind, Except.bind]
    rw [show Rs.checkedI 0 (2 ^ 64 - 1) (wide * spp) = some _ from ite_eq_left ⟨s0, f1⟩]
    simp only [Option.bind]
    rw [show Rs.checkedI 0 (2 ^ 64 - 1) (wide * spp * bits) = none from ite_eq_right (by omega)]
    rfl
  rw [ite_eq_left ⟨f1, f2⟩]
  simp only [Except.mapError, bind, Except.bind]
  rw [show Rs.checkedI 0 (2 ^ 64 - 1) (wide * spp) = some _ from ite_eq_left ⟨s0, f1⟩]
  simp only [Option.bind]
  rw [show Rs.checkedI 0 (2 ^ 64 - 1) (wide * spp * bits) = some _ from ite_eq_left ⟨b0, f2⟩]
  simp only [Rs.okOr]
  unfold U6Long
  dsimp only
  have t1 : Int.tdiv (wide * spp * bits + 8 - 1) 8 = (wide * spp * bits + 7) / 8 := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; congr 1; omega
  rw [t1]
  generalize hrow : (wide * spp * bits + 7) / 8 = row at *
  have r0 : 0 ≤ row := by rw [← hrow]; omega
  by_cases z : row = 0
  · rw [ite_eq_left z, ite_eq_right (fun c => c.1 z)]; rfl
  have t2 : Rs.imax (Int.tdiv (STRIP_SIZE_DEFAULT (α := α)) row) 1 = max (8192 / row) 1 := by
    unfold STRIP_SIZE_DEFAULT Rs.imax; rw [Int.tdiv_eq_ediv_of_nonneg (by norm_num)]
  have le : 8192 / row ≤ 8192 := Int.ediv_le_self _ (by norm_num)
  rw [t2, ite_eq_right z, ite_eq_left (show 0 ≤ max (8192 / row) 1 ∧ max (8192 / row) 1 ≤ 2 ^ 32 - 1 by omega)]
  dsimp only
  by_cases long : max (8192 / row) 1 < tile_h
  swap
  · rw [ite_eq_left (by omega), ite_eq_right (fun c => long c.2)]; rfl
  rw [ite_eq_right (by omega), ite_eq_left (⟨z, long⟩ : row ≠ 0 ∧ max (8192 / row) 1 < tile_h)]
  have pos : 0 < max (8192 / row) 1 := by omega
  have t3 : Int.tdiv (high + max (8192 / row) 1 - 1) (max (8192 / row) 1) = (high + max (8192 / row) 1 - 1) / max (8192 / row) 1 :=
    Int.tdiv_eq_ediv_of_nonneg (by omega)
  have n0 : 0 ≤ (high + max (8192 / row) 1 - 1) / max (8192 / row) 1 := Int.ediv_nonneg (by omega) (by omega)
  have t4 := u6_strip_places (α := α) (Rs.idx places 0).1 (Rs.idx places 0).2 (max (8192 / row) 1 * row) (mul_nonneg (by omega) r0) h5
    ((high + max (8192 / row) 1 - 1) / max (8192 / row) 1).toNat
  rw [Int.toNat_of_nonneg n0] at t4
  unfold u6_long U6Held u6_cut
  dsimp only
  rw [hrow]
  by_cases f3 : (Rs.idx places 0).1 + (Rs.idx places 0).2 ≤ 2 ^ 64 - 1
  swap
  · rw [ite_eq_right f3, show Rs.checkedI 0 (2 ^ 64 - 1) ((Rs.idx places 0).1 + (Rs.idx places 0).2) = none from ite_eq_right (by omega)]
  rw [ite_eq_left f3, show Rs.checkedI 0 (2 ^ 64 - 1) ((Rs.idx places 0).1 + (Rs.idx places 0).2) = some _ from ite_eq_left ⟨by omega, f3⟩]
  dsimp only
  rw [t3, show UNCHECKED_STRIPS (α := α) = 1000000 from rfl]
  unfold Rs.imax Rs.imin
  simp only [u6_held]
  by_cases held : (high + max (8192 / row) 1 - 1) / max (8192 / row) 1 ≤ 1000000 ∨ ∃ size, file_size = some size ∧ (Rs.idx places 0).1 < size ∧
      max 0 (min (2 ^ 64 - 1) (((high + max (8192 / row) 1 - 1) / max (8192 / row) 1 - 1) * (max (8192 / row) 1 * row))) ≤ size - (Rs.idx places 0).1
  swap
  · rw [ite_eq_left held, ite_eq_right held]; rfl
  rw [ite_eq_right (not_not.2 held), ite_eq_left held, t4]
  rfl

open Classical in
/-- The stand-in gives what the source gives, without the refusals of a row that does not fit 64 bits. -/
theorem u6_chop_plain (image : ImageTiles) (file_size : Option ℤ) (h1 : 0 ≤ image.size.1) (h2 : 0 ≤ image.size.2 ∧ image.size.2 < 2 ^ 32) (h3 : 0 ≤ image.spp ∧ image.spp < 2 ^ 64) (h4 : 0 ≤ image.bits) (h5 : 0 ≤ (Rs.idx image.places 0).2) :
    chop_single_strip (α := α) image file_size =
      if image.places.size = 1 ∧ image.layout = .Strips ∧ image.storage = .Chunky ∧ image.reading = .Raw then
        if U6Long image then u6_long image file_size else .ok image
      else .ok image := by
  obtain ⟨⟨wide, high⟩, ⟨tile_w, tile_h⟩, spp, bits, format, order, layout, storage, reading, ifd, places⟩ := image
  dsimp only at h1 h2 h3 h4 h5 ⊢
  have one : (Int.ofNat places.size ≠ 1) ↔ ¬ places.size = 1 := not_congr (by simp)
  unfold chop_single_strip
  dsimp only
  simp only [one, Bool.and_eq_true, decide_eq_true_eq]
  by_cases g1 : places.size = 1
  swap
  · rw [ite_eq_left g1, ite_eq_right (fun c => g1 c.1)]; rfl
  rw [ite_eq_right (not_not.2 g1)]
  by_cases g3 : reading = .Raw
  swap
  · rw [ite_eq_right (show ¬ (places.size = 1 ∧ layout = .Strips ∧ storage = .Chunky ∧ reading = .Raw) from fun c => g3 c.2.2.2)]
    cases reading with
    | Raw => exact absurd rfl g3
    | Decoded => simp only [Bool.false_eq_true, and_false, not_false_eq_true, ite_true]; rfl
    | Coded c => simp only [Bool.false_eq_true, and_false, not_false_eq_true, ite_true]; rfl
  subst g3
  simp only [and_true]
  by_cases g2 : layout = .Strips ∧ storage = .Chunky
  swap
  · rw [ite_eq_left g2, ite_eq_right (fun c => g2 c.2)]; rfl
  rw [ite_eq_right (not_not.2 g2), ite_eq_left (⟨g1, g2⟩ : _ ∧ _)]
  have s0 : 0 ≤ wide * spp := mul_nonneg h1 h3.1
  have b0 : 0 ≤ wide * spp * bits := mul_nonneg s0 h4
  unfold U6Long
  dsimp only
  have t1 : Int.tdiv (wide * spp * bits + 8 - 1) 8 = (wide * spp * bits + 7) / 8 := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; congr 1; omega
  rw [t1]
  generalize hrow : (wide * spp * bits + 7) / 8 = row at *
  have r0 : 0 ≤ row := by rw [← hrow]; omega
  by_cases z : row = 0
  · rw [ite_eq_left z, ite_eq_right (fun c => c.1 z)]; rfl
  have t2 : Rs.imax (Int.tdiv 8192 row) 1 = max (8192 / row) 1 := by
    unfold Rs.imax; rw [Int.tdiv_eq_ediv_of_nonneg (by norm_num)]
  have le : 8192 / row ≤ 8192 := Int.ediv_le_self _ (by norm_num)
  rw [t2, ite_eq_right z]
  by_cases long : max (8192 / row) 1 < tile_h
  swap
  · rw [ite_eq_left (by omega), ite_eq_right (fun c => long c.2)]; rfl
  rw [ite_eq_right (by omega), ite_eq_left (⟨z, long⟩ : row ≠ 0 ∧ max (8192 / row) 1 < tile_h)]
  have pos : 0 < max (8192 / row) 1 := by omega
  have t3 : Int.tdiv (high + max (8192 / row) 1 - 1) (max (8192 / row) 1) = (high + max (8192 / row) 1 - 1) / max (8192 / row) 1 :=
    Int.tdiv_eq_ediv_of_nonneg (by omega)
  have n0 : 0 ≤ (high + max (8192 / row) 1 - 1) / max (8192 / row) 1 := Int.ediv_nonneg (by omega) (by omega)
  have n1 : (high + max (8192 / row) 1 - 1) / max (8192 / row) 1 < high + 1 := by
    apply Int.ediv_lt_of_lt_mul pos
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ max (8192 / row) 1 by omega) h2.1]
  have t4 := u6_strip_places (α := α) (Rs.idx places 0).1 (Rs.idx places 0).2 (max (8192 / row) 1 * row) (mul_nonneg (by omega) r0) h5
    ((high + max (8192 / row) 1 - 1) / max (8192 / row) 1).toNat
  rw [Int.toNat_of_nonneg n0] at t4
  have t5 : Rs.wrapU 32 (max (8192 / row) 1) = max (8192 / row) 1 := by unfold Rs.wrapU; norm_num only; omega
  have t6 : Rs.wrapU 32 ((high + max (8192 / row) 1 - 1) / max (8192 / row) 1) = (high + max (8192 / row) 1 - 1) / max (8192 / row) 1 := by
    unfold Rs.wrapU; exact Int.emod_eq_of_lt n0 (by omega)
  have big : Rs.shl 1 64 = 2 ^ 64 := rfl
  unfold u6_long U6Held u6_cut
  dsimp only
  rw [hrow, big]
  by_cases f3 : (Rs.idx places 0).1 + (Rs.idx places 0).2 ≤ 2 ^ 64 - 1
  swap
  · rw [ite_eq_right f3, ite_eq_left (by omega)]; rfl
  rw [ite_eq_left f3, ite_eq_right (by omega)]
  rw [t3, t5, t6]
  unfold Rs.imax Rs.imin
  by_cases held : (high + max (8192 / row) 1 - 1) / max (8192 / row) 1 ≤ 1000000 ∨ ∃ size, file_size = some size ∧ (Rs.idx places 0).1 < size ∧
      max 0 (min (2 ^ 64 - 1) (((high + max (8192 / row) 1 - 1) / max (8192 / row) 1 - 1) * (max (8192 / row) 1 * row))) ≤ size - (Rs.idx places 0).1
  swap
  · rw [ite_eq_left ((u6_held_bool _ _ _ file_size _ ?_).2 fun c => held c), ite_eq_right held]
    · rfl
    · cases file_size <;> simp
  rw [ite_eq_right fun c => (u6_held_bool _ _ _ file_size _ ?_).1 c held, ite_eq_left held, t4]
  swap
  · cases file_size <;> simp
  rfl

/-- When the bits and the samples of a row fit 64 bits, the stand-in cuts the same images in the same way. -/
theorem u6_chop_same (image : ImageTiles) (file_size : Option ℤ) (h1 : 0 ≤ image.size.1) (h2 : 0 ≤ image.size.2 ∧ image.size.2 < 2 ^ 32) (h3 : 0 ≤ image.spp ∧ image.spp < 2 ^ 64) (h4 : 0 ≤ image.bits) (h5 : 0 ≤ (Rs.idx image.places 0).2)
    (h6 : 0 ≤ (Rs.idx image.places 0).1) (f1 : image.size.1 * image.spp ≤ 2 ^ 64 - 1) (f2 : image.size.1 * image.spp * image.bits ≤ 2 ^ 64 - 1) :
    chop_single_strip_written (α := α) image file_size = chop_single_strip (α := α) image file_size := by
  rw [u6_chop image file_size h1 h2.1 h3 h4 h5 h6, u6_chop_plain image file_size h1 h2 h3 h4 h5, ite_eq_left (⟨f1, f2⟩ : _ ∧ _)]

end ProjModel.U6Tiles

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

theorem u6_strips {γ : Type} (offset count strip : ℤ) (hs : 0 ≤ strip) (hc : 0 ≤ count) (n : ℕ) (body : ℤ → ℤ × ℤ × Array (ℤ × ℤ) → Except Unit (ForInStep (ℤ × ℤ × Array (ℤ × ℤ))))
    (hb : ∀ i s, body i s = .ok (.yield (s.1 - min strip s.1, s.2.1 + min strip s.1, s.2.2.push (if min strip s.1 = 0 then 0 else s.2.1, min strip s.1))))
    (K : ℤ × ℤ × Array (ℤ × ℤ) → Except Unit γ) (r : Except Unit γ) (hK : ∀ a b, K (a, b, u6_places offset count strip n) = r) :
    (forIn (Rs.rangeI 0 n) (count, offset, #[]) body >>= K) = r := by
  have l : ∀ m k, k + m = n → forIn ((List.range' k m).map fun j : ℕ => (j : ℤ)) (count - u6_used strip count k, offset + u6_used strip count k, u6_places offset count strip k) body =
      .ok (count - u6_used strip count n, offset + u6_used strip count n, u6_places offset count strip n) := by
    intro m
    induction m with
    | zero => intro k hk; obtain rfl : k = n := by omega
              rfl
    | succ m ih =>
      intro k hk
      rw [List.range'_succ, List.map_cons, List.forIn_cons, hb]
      have st := u6_used_step strip count k hs
      have e : u6_places offset count strip (k + 1) = (u6_places offset count strip k).push (if min strip (count - u6_used strip count k) = 0 then 0 else offset + u6_used strip count k, min strip (count - u6_used strip count k)) := by
        unfold u6_places
        rw [Array.range_succ, Array.map_append]
        simp [st]
      have := ih (k + 1) (by omega)
      rw [e, st] at this
      simp only [bind, Except.bind]
      rw [← this]
      congr 1
      simp only [Prod.mk.injEq, and_true]
      omega
  rw [← Array.forIn_toList]
  have := l n 0 (by omega)
  have z : u6_used strip count 0 = 0 := by unfold u6_used; simp [hc]
  rw [z, sub_zero, add_zero, show u6_places offset count strip 0 = #[] by simp [u6_places, u6_range_zero]] at this
  have e : (Rs.rangeI 0 (n : ℤ)).toList = (List.range' 0 n).map fun j : ℕ => (j : ℤ) := by simp [Rs.rangeI, List.range_eq_range']
  rw [e, this]
  exact hK _ _

theorem u6_strips_first {γ : Type} (offset count strip : ℤ) (hs : 0 ≤ strip) (hc : 0 ≤ count) (n : ℕ) (body : ℤ → Array (ℤ × ℤ) × ℤ × ℤ → Except Unit (ForInStep (Array (ℤ × ℤ) × ℤ × ℤ)))
    (hb : ∀ i s, body i s = .ok (.yield (s.1.push (if min strip s.2.1 = 0 then 0 else s.2.2, min strip s.2.1), s.2.1 - min strip s.2.1, s.2.2 + min strip s.2.1)))
    (K : Array (ℤ × ℤ) × ℤ × ℤ → Except Unit γ) (r : Except Unit γ) (hK : ∀ a b, K (u6_places offset count strip n, a, b) = r) :
    (forIn (Rs.rangeI 0 n) (#[], count, offset) body >>= K) = r := by
  have l : ∀ m k, k + m = n → forIn ((List.range' k m).map fun j : ℕ => (j : ℤ)) (u6_places offset count strip k, count - u6_used strip count k, offset + u6_used strip count k) body =
      .ok (u6_places offset count strip n, count - u6_used strip count n, offset + u6_used strip count n) := by
    intro m
    induction m with
    | zero => intro k hk; obtain rfl : k = n := by omega
              rfl
    | succ m ih =>
      intro k hk
      rw [List.range'_succ, List.map_cons, List.forIn_cons, hb]
      have st := u6_used_step strip count k hs
      have e : u6_places offset count strip (k + 1) = (u6_places offset count strip k).push (if min strip (count - u6_used strip count k) = 0 then 0 else offset + u6_used strip count k, min strip (count - u6_used strip count k)) := by
        unfold u6_places
        rw [Array.range_succ, Array.map_append]
        simp [st]
      have := ih (k + 1) (by omega)
      rw [e, st] at this
      simp only [bind, Except.bind]
      rw [← this]
      congr 1
      simp only [Prod.mk.injEq, true_and]
      omega
  rw [← Array.forIn_toList]
  have := l n 0 (by omega)
  have z : u6_used strip count 0 = 0 := by unfold u6_used; simp [hc]
  rw [z, sub_zero, add_zero, show u6_places offset count strip 0 = #[] by simp [u6_places, u6_range_zero]] at this
  have e : (Rs.rangeI 0 (n : ℤ)).toList = (List.range' 0 n).map fun j : ℕ => (j : ℤ) := by simp [Rs.rangeI, List.range_eq_range']
  rw [e, this]
  exact hK _ _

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

open Classical in
/-- An image comes out as it went in, unless it is a single uncompressed strip of samples side by side longer than what libtiff reads at once: it is then cut by `u6_cut`. Such an image is refused exactly when
the bits of a row, or the samples of a row, do not fit 64 bits. -/
theorem u6_chop (image : ImageTiles) (h1 : 0 ≤ image.size.1) (h2 : 0 ≤ image.size.2) (h3 : 0 ≤ image.spp ∧ image.spp < 2 ^ 64) (h4 : 0 ≤ image.bits) (h5 : 0 ≤ (Rs.idx image.places 0).2) :
    chop_single_strip_written (α := α) image =
      if image.places.size = 1 ∧ image.layout = .Strips ∧ image.storage = .Chunky ∧ image.reading = .Raw then
        if image.size.1 * image.spp ≤ 2 ^ 64 - 1 ∧ image.size.1 * image.spp * image.bits ≤ 2 ^ 64 - 1 then .ok (if U6Long image then u6_cut image else image) else .error ()
      else .ok image := by
  obtain ⟨⟨wide, high⟩, ⟨tile_w, tile_h⟩, spp, bits, format, order, layout, storage, reading, ifd, places⟩ := image
  dsimp only at h1 h2 h3 h4 h5 ⊢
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
  unfold U6Long u6_cut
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
  rw [ite_eq_right (by omega), ite_eq_left ⟨z, long⟩]
  have pos : 0 < max (8192 / row) 1 := by omega
  have t3 : Int.tdiv (high + max (8192 / row) 1 - 1) (max (8192 / row) 1) = (((high + max (8192 / row) 1 - 1) / max (8192 / row) 1).toNat : ℤ) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))]
  rw [t3]
  exact u6_strips (Rs.idx places 0).1 (Rs.idx places 0).2 (max (8192 / row) 1 * row) (mul_nonneg (by omega) r0) h5 _ _ (fun i s => rfl) _ _ (fun a b => rfl)

open Classical in
theorem u6_chop_plain (image : ImageTiles) (h1 : 0 ≤ image.size.1) (h2 : 0 ≤ image.size.2) (h3 : 0 ≤ image.spp ∧ image.spp < 2 ^ 64) (h4 : 0 ≤ image.bits) (h5 : 0 ≤ (Rs.idx image.places 0).2) :
    chop_single_strip (α := α) image =
      if image.places.size = 1 ∧ image.layout = .Strips ∧ image.storage = .Chunky ∧ image.reading = .Raw then
        .ok (if U6Long image then u6_cut image else image)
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
  unfold U6Long u6_cut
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
  rw [ite_eq_right (by omega), ite_eq_left ⟨z, long⟩]
  have pos : 0 < max (8192 / row) 1 := by omega
  have t3 : Int.tdiv (high + max (8192 / row) 1 - 1) (max (8192 / row) 1) = (((high + max (8192 / row) 1 - 1) / max (8192 / row) 1).toNat : ℤ) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))]
  have t4 : Rs.wrapU 32 (max (8192 / row) 1) = max (8192 / row) 1 := by unfold Rs.wrapU; norm_num only; omega
  rw [t3, t4]
  exact u6_strips_first (Rs.idx places 0).1 (Rs.idx places 0).2 (max (8192 / row) 1 * row) (mul_nonneg (by omega) r0) h5 _ _ (fun i s => rfl) _ _ (fun a b => rfl)

/-- When the bits and the samples of a row fit 64 bits, the stand-in cuts the same images in the same way. -/
theorem u6_chop_same (image : ImageTiles) (h1 : 0 ≤ image.size.1) (h2 : 0 ≤ image.size.2) (h3 : 0 ≤ image.spp ∧ image.spp < 2 ^ 64) (h4 : 0 ≤ image.bits) (h5 : 0 ≤ (Rs.idx image.places 0).2)
    (f1 : image.size.1 * image.spp ≤ 2 ^ 64 - 1) (f2 : image.size.1 * image.spp * image.bits ≤ 2 ^ 64 - 1) : chop_single_strip_written (α := α) image = chop_single_strip (α := α) image := by
  rw [u6_chop image h1 h2 h3 h4 h5, u6_chop_plain image h1 h2 h3 h4 h5, ite_eq_left (⟨f1, f2⟩ : _ ∧ _)]

end ProjModel.U6Tiles

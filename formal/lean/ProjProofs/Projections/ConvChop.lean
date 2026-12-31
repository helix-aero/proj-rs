import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.tiles.s00

/-! # `gridshift/tiles`: how a single uncompressed strip is cut into strips of about 8 KiB -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.gridshift.tiles

open LotC

/-- The bytes of one row of an image. -/
def ConvK2.rowBytes (i : ImageTiles) : ℤ := (i.size.1 * i.spp * i.bits + 8 - 1).tdiv 8

/-- The rows of a cut strip. -/
def ConvK2.cutRows (i : ImageTiles) : ℤ := max ((8192 : ℤ).tdiv (ConvK2.rowBytes i)) 1

/-- The `k`-th strip: it starts `k` whole strips after the single one, and holds what is left of its bytes, at most
one strip. A strip with no byte left is given offset 0. -/
def ConvK2.cutPlace (offset count sb : ℤ) (k : ℕ) : ℤ × ℤ :=
  (if max 0 (min sb (count - k * sb)) = 0 then 0 else offset + k * sb, max 0 (min sb (count - k * sb)))

/-- The strips listed are `cutPlace`, in order. -/
theorem ConvK2.strip_places_eq (offset count sb : ℤ) (hs : 0 ≤ sb) (hc : 0 ≤ count) (n : ℕ) :
    strip_places (α := ℝ) offset count sb n = (Array.range n).map (ConvK2.cutPlace offset count sb) := by
  have l : ∀ (body : ℤ → ℤ × ℤ × Array (ℤ × ℤ) → Id (ForInStep (ℤ × ℤ × Array (ℤ × ℤ)))),
      (∀ i s, body i s = pure (.yield (s.1 - min sb s.1, s.2.1 + min sb s.1,
        s.2.2.push (if min sb s.1 = 0 then 0 else s.2.1, min sb s.1)))) →
      ∀ m k, k + m = n → forIn ((List.range' k m).map fun j : ℕ => (j : ℤ))
        (count - min (k * sb) count, offset + min (k * sb) count, (Array.range k).map (ConvK2.cutPlace offset count sb)) body =
      pure (count - min (n * sb) count, offset + min (n * sb) count, (Array.range n).map (ConvK2.cutPlace offset count sb)) := by
    intro body hb m
    induction m with
    | zero =>
      intro k hk
      obtain rfl : k = n := by omega
      rfl
    | succ m ih =>
      intro k hk
      rw [List.range'_succ, List.map_cons, List.forIn_cons, hb, pure_bind]
      have q : 0 ≤ (k : ℤ) * sb := mul_nonneg (by omega) hs
      have e : ((k + 1 : ℕ) : ℤ) * sb = k * sb + sb := by push_cast; ring
      have bytes : min sb (count - min (k * sb) count) = max 0 (min sb (count - k * sb)) := by omega
      have place : (Array.range (k + 1)).map (ConvK2.cutPlace offset count sb) =
          ((Array.range k).map (ConvK2.cutPlace offset count sb)).push
            (if min sb (count - min (k * sb) count) = 0 then 0 else offset + min (k * sb) count,
              min sb (count - min (k * sb) count)) := by
        rw [Array.range_succ, Array.map_append, Array.push_eq_append]
        congr 1
        simp only [List.map_toArray, List.map_cons, List.map_nil, ConvK2.cutPlace, bytes]
        by_cases h0 : max 0 (min sb (count - k * sb)) = 0
        · rw [ite_eq_left h0, ite_eq_left h0]
        · rw [ite_eq_right h0, ite_eq_right h0, show min ((k : ℤ) * sb) count = k * sb by omega]
      have w := ih (k + 1) (by omega)
      rw [place, e] at w
      dsimp only
      rw [← w]
      congr 1
      simp only [Prod.mk.injEq, and_true]
      omega
  have e : (Rs.rangeI 0 (n : ℤ)).toList = (List.range' 0 n).map fun j : ℕ => (j : ℤ) := by
    simp [Rs.rangeI, List.range_eq_range']
  unfold strip_places
  dsimp only
  rw [← Array.forIn_toList, e]
  have w := l _ (fun i s => rfl) n 0 (by omega)
  have z : min (((0 : ℕ) : ℤ) * sb) count = 0 := by simp [hc]
  rw [z, sub_zero, add_zero, show (Array.range 0).map (ConvK2.cutPlace offset count sb) = #[] by simp] at w
  exact congrArg (fun r : Id (ℤ × ℤ × Array (ℤ × ℤ)) => (r >>= fun s => pure s.2.2 : Id (Array (ℤ × ℤ)))) w

/-- A single uncompressed chunky strip with more rows than fit in 8 KiB is cut into `ceil(height / rows)` strips of
`rows` whole rows, contiguous from its offset; only the rows per strip and the places change. Its end fits 64 bits, and
the strips are at most a million or the file holds all of them but the last. -/
theorem ConvK2.chop_single_strip_spec (image : ImageTiles) (offset count : ℤ) (file_size : Option ℤ)
    (hp : image.places = #[(offset, count)]) (hl : image.layout = .Strips) (hst : image.storage = .Chunky)
    (hr : image.reading = .Raw) (hcount : 0 ≤ count) (hrow : 0 < ConvK2.rowBytes image)
    (hcut : ConvK2.cutRows image < image.tile.2) (hh : 0 ≤ image.size.2 ∧ image.size.2 < 2 ^ 32)
    (hend : offset + count < 2 ^ 64)
    (held : (image.size.2 + ConvK2.cutRows image - 1).tdiv (ConvK2.cutRows image) ≤ 1000000 ∨
      ∃ size, file_size = some size ∧ offset < size ∧
        ((image.size.2 + ConvK2.cutRows image - 1).tdiv (ConvK2.cutRows image) - 1) *
          (ConvK2.cutRows image * ConvK2.rowBytes image) ≤ size - offset) :
    ∃ out, chop_single_strip (α := ℝ) image file_size = .ok out ∧
      out.size = image.size ∧ out.tile = (image.tile.1, ConvK2.cutRows image) ∧
      (out.places.size : ℤ) = (image.size.2 + ConvK2.cutRows image - 1).tdiv (ConvK2.cutRows image) ∧
      ∀ k (hk : k < out.places.size),
        out.places[k] = ConvK2.cutPlace offset count (ConvK2.cutRows image * ConvK2.rowBytes image) k := by
  set rows := ConvK2.cutRows image with hrows
  set sb := rows * ConvK2.rowBytes image with hsb
  set strips := (image.size.2 + rows - 1).tdiv rows with hstrips
  have rows1 : 1 ≤ rows := le_max_right _ _
  have rows2 : rows ≤ 8192 := by
    rw [hrows]; unfold ConvK2.cutRows
    refine max_le ?_ (by norm_num)
    rw [Int.tdiv_eq_ediv_of_nonneg (by norm_num)]
    exact Int.ediv_le_self _ (by norm_num)
  have sb0 : 0 < sb := mul_pos (by omega) hrow
  have strips0 : 0 ≤ strips := by
    rw [hstrips, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    exact Int.ediv_nonneg (by omega) (by omega)
  have strips1 : strips < image.size.2 + 1 := by
    rw [hstrips, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    apply Int.ediv_lt_of_lt_mul (by omega)
    nlinarith [mul_le_mul_of_nonneg_left rows1 hh.1]
  have w : Rs.wrapU 32 rows = rows := by
    unfold Rs.wrapU; exact Int.emod_eq_of_lt (by omega) (by omega)
  have w' : Rs.wrapU 32 strips = strips := by
    unfold Rs.wrapU; exact Int.emod_eq_of_lt (by omega) (by omega)
  have e1 : (image.size.1 * image.spp * image.bits + 8 - 1).tdiv 8 = ConvK2.rowBytes image := rfl
  have e2 : max ((8192 : ℤ).tdiv (ConvK2.rowBytes image)) 1 = rows := rfl
  have i0 : Rs.idx image.places 0 = (offset, count) := by rw [hp]; rfl
  have big : Rs.shl 1 64 = 2 ^ 64 := rfl
  have kept : ∀ h : Bool, (h = true ↔ ∃ size, file_size = some size ∧ offset < size ∧ max 0 (min (2 ^ 64 - 1) ((strips - 1) * sb)) ≤ size - offset) →
      ¬ (strips > 1000000 ∧ ¬ h = true) := by
    rintro h e ⟨h1, h2⟩
    rcases held with c | ⟨size, c, a, b⟩
    · omega
    · exact h2 (e.2 ⟨size, c, a, by omega⟩)
  unfold chop_single_strip
  rw [if_neg (by rw [hp]; simp)]
  simp only [i0, hl, hst, hr, decide_true, Bool.and_self, not_true, if_false, Rs.imax, Rs.imin, e1, e2, pure_bind, big]
  rw [if_neg (ne_of_gt hrow), if_neg (not_le.mpr hcut), if_neg (by omega)]
  simp only [← hsb, ← hstrips]
  rw [if_neg (kept _ ?_)]
  swap
  · cases file_size <;> simp
  have places := ConvK2.strip_places_eq offset count sb sb0.le hcount strips.toNat
  rw [Int.toNat_of_nonneg strips0] at places
  refine ⟨_, rfl, rfl, by simp only [w], ?_, ?_⟩
  · simp only [w', places, Array.size_map, Array.size_range]
    exact Int.toNat_of_nonneg strips0
  · intro k hk
    simp only [w', places, Array.getElem_map, Array.getElem_range]

/-- When the single strip holds exactly the rows of the image, the `k`-th cut strip is `min rows (height - k·rows)`
whole rows, never empty, the partial last one included, starting `k·rows` rows after the offset. -/
theorem ConvK2.chop_single_strip_rows (image : ImageTiles) (offset count : ℤ) (file_size : Option ℤ)
    (hp : image.places = #[(offset, count)]) (hl : image.layout = .Strips) (hst : image.storage = .Chunky)
    (hr : image.reading = .Raw) (hrow : 0 < ConvK2.rowBytes image) (hcut : ConvK2.cutRows image < image.tile.2)
    (hh : 0 ≤ image.size.2 ∧ image.size.2 < 2 ^ 32) (hc : count = image.size.2 * ConvK2.rowBytes image)
    (hend : offset + count < 2 ^ 64)
    (held : (image.size.2 + ConvK2.cutRows image - 1).tdiv (ConvK2.cutRows image) ≤ 1000000 ∨
      ∃ size, file_size = some size ∧ offset < size ∧
        ((image.size.2 + ConvK2.cutRows image - 1).tdiv (ConvK2.cutRows image) - 1) *
          (ConvK2.cutRows image * ConvK2.rowBytes image) ≤ size - offset) :
    ∃ out, chop_single_strip (α := ℝ) image file_size = .ok out ∧
      ∀ k (hk : k < out.places.size), (k : ℤ) * ConvK2.cutRows image < image.size.2 ∧
        out.places[k] = (offset + k * ConvK2.cutRows image * ConvK2.rowBytes image,
          min (ConvK2.cutRows image) (image.size.2 - k * ConvK2.cutRows image) * ConvK2.rowBytes image) := by
  obtain ⟨out, h1, -, -, h4, h5⟩ := ConvK2.chop_single_strip_spec image offset count file_size hp hl hst hr
    (hc ▸ mul_nonneg hh.1 hrow.le) hrow hcut hh hend held
  refine ⟨out, h1, fun k hk => ?_⟩
  set rows := ConvK2.cutRows image with hrows
  have rows1 : 1 ≤ rows := le_max_right _ _
  have kr : (k : ℤ) * rows < image.size.2 := by
    have hk' : (k : ℤ) + 1 ≤ (image.size.2 + rows - 1).tdiv rows := by rw [← h4]; exact_mod_cast hk
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at hk'
    have := Int.mul_le_of_le_ediv (by omega : 0 < rows) hk'
    have e : ((k : ℤ) + 1) * rows = k * rows + rows := by ring
    omega
  refine ⟨kr, ?_⟩
  rw [h5 k hk]
  have e : min (rows * ConvK2.rowBytes image) (count - k * (rows * ConvK2.rowBytes image))
      = min rows (image.size.2 - k * rows) * ConvK2.rowBytes image := by
    rw [hc, min_mul_of_nonneg _ _ hrow.le]; congr 1; ring
  have pos : 0 < min rows (image.size.2 - k * rows) * ConvK2.rowBytes image :=
    mul_pos (lt_min (by omega) (by omega)) hrow
  unfold ConvK2.cutPlace
  rw [e, max_eq_right pos.le, if_neg pos.ne']
  congr 1; ring

end ProjModel.Gen.projections.gridshift.tiles

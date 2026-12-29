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

/-- A single uncompressed chunky strip with more rows than fit in 8 KiB is cut into `ceil(height / rows)` strips of
`rows` whole rows, contiguous from its offset; only the rows per strip and the places change. -/
theorem ConvK2.chop_single_strip_spec (image : ImageTiles) (offset count : ℤ)
    (hp : image.places = #[(offset, count)]) (hl : image.layout = .Strips) (hst : image.storage = .Chunky)
    (hr : image.reading = .Raw) (hcount : 0 ≤ count) (hrow : 0 < ConvK2.rowBytes image)
    (hcut : ConvK2.cutRows image < image.tile.2) (hh : 0 ≤ image.size.2) :
    ∃ out, chop_single_strip (α := ℝ) image = .ok out ∧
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
  have w : Rs.wrapU 32 rows = rows := by
    unfold Rs.wrapU; exact Int.emod_eq_of_lt (by omega) (by omega)
  have e1 : (image.size.1 * image.spp * image.bits + 8 - 1).tdiv 8 = ConvK2.rowBytes image := rfl
  have e2 : max ((8192 : ℤ).tdiv (ConvK2.rowBytes image)) 1 = rows := rfl
  have i0 : Rs.idx image.places 0 = (offset, count) := by rw [hp]; rfl
  unfold chop_single_strip
  rw [if_neg (by rw [hp]; simp)]
  simp only [i0, hl, hst, hr, decide_true, Bool.and_self, not_true, if_false, Rs.imax, Rs.imin, e1, e2, pure_bind]
  rw [if_neg (ne_of_gt hrow), if_neg (not_le.mpr hcut)]
  simp only [← hsb, ← hstrips]
  generalize hs : (forIn (m := Except Unit) (Rs.rangeI 0 strips) _ _) = loop
  have key : ∃ r : Array (ℤ × ℤ) × ℤ × ℤ, loop = .ok r ∧ (r.1.size : ℤ) = strips ∧
      ∀ k (hk : k < r.1.size), r.1[k] = ConvK2.cutPlace offset count sb k := by
    rw [← hs]
    refine Exists.imp (p := fun r : Array (ℤ × ℤ) × ℤ × ℤ => _ ∧ ((r.1.size : ℤ) = strips ∧
        (∀ k (hk : k < r.1.size), r.1[k] = ConvK2.cutPlace offset count sb k) ∧
        r.2.1 = count - min (strips * sb) count ∧ r.2.2 = offset + min (strips * sb) count))
      (fun r h => ⟨h.1, h.2.1, h.2.2.1⟩)
      (range_ok 0 strips strips0 ((#[], count, offset) : Array (ℤ × ℤ) × ℤ × ℤ)
        (fun _ s => pure (ForInStep.yield
          (s.1.push (if min sb s.2.1 = 0 then 0 else s.2.2, min sb s.2.1), s.2.1 - min sb s.2.1,
            s.2.2 + min sb s.2.1)))
      (fun i s => (s.1.size : ℤ) = i ∧ (∀ k (hk : k < s.1.size), s.1[k] = ConvK2.cutPlace offset count sb k) ∧
        s.2.1 = count - min (i * sb) count ∧ s.2.2 = offset + min (i * sb) count)
      ⟨rfl, by intro k hk; simp at hk, by simp [hcount], by simp [hcount]⟩
      (by
        rintro i ⟨pl, left, at'⟩ hi0 hi ⟨a, b, c, d⟩
        simp only at a b c d
        refine ⟨_, rfl, ?_⟩
        have q : 0 ≤ i * sb := mul_nonneg hi0 sb0.le
        have e : (i + 1) * sb = i * sb + sb := by ring
        have bytes : min sb left = max 0 (min sb (count - i * sb)) := by omega
        refine ⟨by simp [a], ?_, by simp only; omega, by simp only; omega⟩
        intro k hk
        simp only at hk ⊢
        rw [Array.getElem_push]
        split_ifs with h h0
        · exact b k h
        · have : k = pl.size := by rw [Array.size_push] at hk; omega
          subst this
          unfold ConvK2.cutPlace
          rw [a, ← bytes, if_pos h0]
        · have : k = pl.size := by rw [Array.size_push] at hk; omega
          subst this
          unfold ConvK2.cutPlace
          rw [a, ← bytes, if_neg h0]
          congr 1
          omega))
  obtain ⟨⟨places, left, at'⟩, k1, k2, k3⟩ := key
  rw [k1]
  refine ⟨_, rfl, rfl, ?_, k2, k3⟩
  simp only [w]

/-- When the single strip holds exactly the rows of the image, the `k`-th cut strip is `min rows (height - k·rows)`
whole rows, never empty, the partial last one included, starting `k·rows` rows after the offset. -/
theorem ConvK2.chop_single_strip_rows (image : ImageTiles) (offset count : ℤ)
    (hp : image.places = #[(offset, count)]) (hl : image.layout = .Strips) (hst : image.storage = .Chunky)
    (hr : image.reading = .Raw) (hrow : 0 < ConvK2.rowBytes image) (hcut : ConvK2.cutRows image < image.tile.2)
    (hh : 0 ≤ image.size.2) (hc : count = image.size.2 * ConvK2.rowBytes image) :
    ∃ out, chop_single_strip (α := ℝ) image = .ok out ∧
      ∀ k (hk : k < out.places.size), (k : ℤ) * ConvK2.cutRows image < image.size.2 ∧
        out.places[k] = (offset + k * ConvK2.cutRows image * ConvK2.rowBytes image,
          min (ConvK2.cutRows image) (image.size.2 - k * ConvK2.cutRows image) * ConvK2.rowBytes image) := by
  obtain ⟨out, h1, -, -, h4, h5⟩ := ConvK2.chop_single_strip_spec image offset count hp hl hst hr
    (hc ▸ mul_nonneg hh hrow.le) hrow hcut hh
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

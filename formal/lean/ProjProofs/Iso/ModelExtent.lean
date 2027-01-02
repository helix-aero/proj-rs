import ProjProofs.Iso.BoundingBox
import ProjModel.Gen.iso19111.metadata.s01

/-! # `iso19111::metadata::Extent` -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.metadata.Extent

open LotC Gen.iso19111.model

/-- Two boxes that contain each other, with bounds in degrees, are the same box, the antimeridian included. -/
theorem box_contains_antisymm (a b : BoundingBox ℝ) (ha : BoundingBox.Valid a) (hb : BoundingBox.Valid b)
    (h1 : a.contains b = true) (h2 : b.contains a = true) : a = b := by
  obtain ⟨aw0, aw1, ae0, ae1, an, asn⟩ := ha
  obtain ⟨bw0, bw1, be0, be1, bn, bsn⟩ := hb
  rw [BoundingBox.contains_eq] at h1 h2
  obtain ⟨⟨s1, n1⟩, l1⟩ := h1
  obtain ⟨⟨s2, n2⟩, l2⟩ := h2
  have s : a.south = b.south := le_antisymm s1 s2
  have n : a.north = b.north := le_antisymm n2 n1
  have key : a.west = b.west ∧ a.east = b.east := by
    by_cases fa : a.west = -180 ∧ a.east = 180
    · by_cases fb : b.west = -180 ∧ b.east = 180
      · exact ⟨fa.1.trans fb.1.symm, fa.2.trans fb.2.symm⟩
      · rw [if_neg fb, if_pos fa] at l2; exact l2.elim
    · by_cases fb : b.west = -180 ∧ b.east = 180
      · rw [if_neg fa, if_pos fb] at l1; exact l1.elim
      · rw [if_neg fa, if_neg fb] at l1
        rw [if_neg fb, if_neg fa] at l2
        split_ifs at l1 l2 with p q <;> first
          | exact ⟨by linarith [l1.2.1, l2.2.1], by linarith [l1.2.2, l2.2.2]⟩
          | exact ⟨by linarith [l1.1, l2.1], by linarith [l1.2, l2.2]⟩
          | (exfalso; linarith [l1.1])
          | (exfalso; linarith [l2.1])
          | (exfalso; rcases l1 with h | h <;> rcases l2 with k | k <;>
              first | linarith | (apply q; linarith [k.1, k.2]) | (apply p; linarith [k.1, k.2]))
  cases a; cases b
  simp_all

/-- With one box each, and one holding the other, the common extent does not depend on the order. -/
theorem intersection_comm_of_contains (x y : Extent ℝ) (a b : BoundingBox ℝ) (hx : x.geographic = #[a]) (hy : y.geographic = #[b])
    (ha : BoundingBox.Valid a) (hb : BoundingBox.Valid b) (h : a.contains b = true) (ne : b.contains a = false) :
    x.intersection y = some y ∧ y.intersection x = some y := by
  have c1 : x.contains y = true := by simp [Extent.contains, hx, hy, Rs.idx, h]
  have c2 : y.contains x = false := by simp [Extent.contains, hx, hy, Rs.idx, ne]
  unfold Extent.intersection
  simp [hx, hy, c1, c2]

/-- When each holds the other, the two boxes are equal, so the two answers hold the same box. -/
theorem intersection_comm_of_mutual (x y : Extent ℝ) (a b : BoundingBox ℝ) (hx : x.geographic = #[a]) (hy : y.geographic = #[b])
    (ha : BoundingBox.Valid a) (hb : BoundingBox.Valid b) (h : a.contains b = true) (k : b.contains a = true) :
    x.intersection y = some y ∧ y.intersection x = some x ∧ x.geographic = y.geographic := by
  have c1 : x.contains y = true := by simp [Extent.contains, hx, hy, Rs.idx, h]
  have c2 : y.contains x = true := by simp [Extent.contains, hx, hy, Rs.idx, k]
  refine ⟨?_, ?_, by rw [hx, hy, box_contains_antisymm a b ha hb h k]⟩ <;> unfold Extent.intersection <;> simp [hx, hy, c1, c2]

/-- An extent without exactly one box is taken to hold and to meet everything, yet it has no common part with anything. -/
theorem unknown_area (x y : Extent ℝ) (h : x.geographic.size ≠ 1) :
    x.contains y = true ∧ x.intersects y = true ∧ x.intersection y = none ∧ y.intersection x = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Extent.contains, h]
  · simp [Extent.intersects, h]
  · unfold Extent.intersection; simp [h]
  · unfold Extent.intersection; simp [h]

/-- Equivalent extents have the same dates, as many height ranges, and the same bounds for each of them. -/
theorem equivalent_same_heights_and_dates (x y : Extent ℝ) (h : x.is_equivalent_to y = true) :
    x.temporal = y.temporal ∧ ∃ n : x.vertical.size = y.vertical.size, ∀ (i : ℕ) (hi : i < x.vertical.size),
      x.vertical[i].minimum = (y.vertical[i]'(n ▸ hi)).minimum ∧ x.vertical[i].maximum = (y.vertical[i]'(n ▸ hi)).maximum := by
  unfold Extent.is_equivalent_to at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, hv⟩, ht⟩ := h
  obtain ⟨n, hv⟩ := hv
  have n : x.vertical.size = y.vertical.size := by simpa using n
  refine ⟨ht, n, fun i hi => ?_⟩
  rw [Array.all_eq_true] at hv
  have := hv i (by simp [Array.size_zip, ← n, hi])
  simp only [Array.getElem_zip] at this
  unfold VerticalExtent.eq at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2⟩

end ProjModel.Gen.iso19111.metadata.Extent

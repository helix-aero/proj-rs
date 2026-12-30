import ProjProofs.Reals
import ProjModel.Gen.projections.gridshift.s01
import ProjModel.Gen.projections.gridshift.geotiff.coded.s01
import ProjModel.Gen.projections.gridshift.geotiff.s00
import ProjModel.Gen.projections.gridshift.tiles.s04
import ProjModel.Gen.projections.models.defmodel.s00

/-! # Small parts of the grid readers, as the source writes them -/

set_option linter.unusedSectionVars false

namespace ProjModel.U6Grids

open Gen.outside Gen.projections.gridshift Gen.projections.models.defmodel

variable {α : Type} [Num α]

/-- The year of the clock: 1970 and the seconds since then over the 31 557 600 of a year of 365.25 days; a clock set before 1970 gives 1970 exactly. For a clock from 1970 on it is the year the rest
of the model uses. The clock is a value of the outside. -/
theorem u6_now_year :
    ((now_year_written : ℝ) = if 0 ≤ Rs.wrapI 64 Rs.World.seconds then 1970 + (Rs.wrapI 64 Rs.World.seconds : ℝ) / 31557600 else 1970) ∧
      (0 ≤ Rs.World.seconds → Rs.World.seconds < 2 ^ 63 → (now_year_written : ℝ) = now_year) := by
  have year : ((365.25 : ℝ) * (24.0 : ℝ)) * (3600.0 : ℝ) = 31557600 := by norm_num
  have base : (1970.0 : ℝ) = 1970 := by norm_num
  have main : (now_year_written : ℝ) = if 0 ≤ Rs.wrapI 64 Rs.World.seconds then 1970 + (Rs.wrapI 64 Rs.World.seconds : ℝ) / 31557600 else 1970 := by
    have range : Rs.wrapI 64 Rs.World.seconds < 2 ^ 63 := by unfold Rs.wrapI; norm_num only; split <;> omega
    have e : now_year_written (α := ℝ) = 1970.0 + (((Option.map (fun t : ℤ => Int.tdiv t 1000) (since_epoch (α := ℝ)).toOption).getD 0 : ℤ) : ℝ) / (((365.25 : ℝ) * (24.0 : ℝ)) * (3600.0 : ℝ)) := rfl
    rw [e, year, base]
    unfold since_epoch unix_seconds
    dsimp only
    generalize Rs.wrapI 64 Rs.World.seconds = s at range ⊢
    by_cases h : s < 0
    · rw [ite_eq_left h, ite_eq_right (by omega)]
      show (1970 : ℝ) + ((0 : ℤ) : ℝ) / 31557600 = 1970
      simp
    · rw [ite_eq_right h, ite_eq_left (by omega)]
      show (1970 : ℝ) + ((Int.tdiv (Rs.wrapU 64 s * 1000) 1000 : ℤ) : ℝ) / 31557600 = _
      have : Rs.wrapU 64 s = s := Int.emod_eq_of_lt (by omega) (by norm_num only at range ⊢; omega)
      rw [this, Int.mul_tdiv_cancel _ (by norm_num)]
  refine ⟨main, fun h0 h1 => ?_⟩
  have w : Rs.wrapI 64 Rs.World.seconds = Rs.World.seconds := by
    unfold Rs.wrapI
    norm_num only at h1 ⊢
    rw [Int.emod_eq_of_lt h0 (by omega), ite_eq_right (by omega)]
  rw [main, w, ite_eq_left h0]
  show _ = (1970.0 : ℝ) + ((Rs.World.seconds : ℤ) : ℝ) / (((365.25 : ℝ) * (24.0 : ℝ)) * (3600.0 : ℝ))
  rw [year, base]

/-- By definition: the work is done with the files kept open, and what the flag of the thread is set to when it ends is what it was before: closed, its first value. -/
theorem u6_restore {T : Type} [Inhabited T] (body : Bool → T) : with_files_kept_open_written (α := α) body = (body true, KEEP_OPEN (α := α)) ∧ KEEP_OPEN (α := α) = false := ⟨rfl, rfl⟩

/-- By definition: a read of a TIFF gives its own answer or its own error, as the stand-in does. The program also turns a panic of the decoder into that error, which the model has not. -/
theorem u6_contained {T : Type} [Inhabited T] (read : Unit → Except Unit T) : geotiff.contained_written (α := α) read = read () ∧ geotiff.contained_written (α := α) read = geotiff.contained (α := α) read :=
  ⟨rfl, rfl⟩

/-- By definition: with the list of the thread at its first value, no chunk is missing, and none is left after; the first list is the one of the stand-in. -/
theorem u6_take_missing : tiles.take_missing_written (α := α) = (tiles.take_missing (α := α), #[]) ∧ tiles.take_missing (α := α) = #[] := ⟨rfl, rfl⟩

/-- The bytes of a chunk, for a place and a size of 64 bits: refused exactly when the place is past 2^63 or when the file ends before the last byte, unless no byte is asked. Otherwise they are the
`size` bytes from `offset` on, and the file is then read up to there. -/
theorem u6_chunk_bytes (reader : File) (offset size : ℤ) (h0 : 0 ≤ offset) (h1 : offset < 2 ^ 64) (h2 : 0 ≤ size) (h3 : size < 2 ^ 64) :
    (geotiff.coded.chunk_bytes_written (α := α) reader offset size = .error () ↔ 2 ^ 63 ≤ offset ∨ (size ≠ 0 ∧ (reader.bytes.size : ℤ) < offset + size)) ∧
      ∀ bytes after, geotiff.coded.chunk_bytes_written (α := α) reader offset size = .ok (bytes, after) →
        bytes = reader.bytes.extract offset.toNat (offset + size).toNat ∧ (bytes.size : ℤ) = size ∧ after.bytes = reader.bytes ∧ (1 ≤ size → after.at' = offset + size) := by
  have key : geotiff.coded.chunk_bytes_written (α := α) reader offset size = if 2 ^ 63 ≤ offset then .error () else
      let start := min offset reader.bytes.size
      let stop := start + min size (reader.bytes.size - start)
      if ((reader.bytes.extract start.toNat stop.toNat).size : ℤ) ≠ size then .error () else .ok (reader.bytes.extract start.toNat stop.toNat, { reader with at' := stop }) := by
    unfold geotiff.coded.chunk_bytes_written File.seek
    dsimp only
    by_cases big : 2 ^ 63 ≤ offset
    · have w : Rs.wrapI 64 offset < 0 := by
        unfold Rs.wrapI
        norm_num only at h1 big ⊢
        rw [Int.emod_eq_of_lt h0 h1, ite_eq_left (by omega)]
        omega
      rw [ite_eq_left w, ite_eq_left big]
      rfl
    · have w : Rs.wrapI 64 offset = offset := by
        unfold Rs.wrapI
        norm_num only at h1 big ⊢
        rw [Int.emod_eq_of_lt h0 h1, ite_eq_right (by omega)]
      have u : Rs.wrapU 64 offset = offset := Int.emod_eq_of_lt h0 h1
      rw [w, ite_eq_right (by omega), ite_eq_right big, u, ite_eq_left (by omega)]
      rfl
  rw [key]
  by_cases big : 2 ^ 63 ≤ offset
  · rw [ite_eq_left big]
    exact ⟨⟨fun _ => .inl big, fun _ => rfl⟩, fun _ _ h => by cases h⟩
  · rw [ite_eq_right big]
    dsimp only
    rw [Array.size_extract]
    split
    · next h =>
      refine ⟨⟨fun _ => .inr ⟨fun c => h (by omega), ?_⟩, fun _ => rfl⟩, fun _ _ h => by cases h⟩
      by_contra c
      exact h (by omega)
    · next h =>
      refine ⟨⟨fun h => (by cases h), fun c => ?_⟩, fun bytes after r => ?_⟩
      · rcases c with c | ⟨c, d⟩
        · exact absurd c big
        · exact absurd h (by omega)
      · injection r with r
        injection r with r1 r2
        subst r1 r2
        refine ⟨?_, ?_, rfl, fun k => ?_⟩
        · by_cases z : size = 0
          · subst z
            rw [Array.extract_eq_empty_of_le (by omega), Array.extract_eq_empty_of_le (by omega)]
          · congr 2 <;> omega
        · rw [Array.size_extract]; omega
        · dsimp only; omega

/-- The value of a grid inside a cell, for each of the three numbers its nodes hold (the first, the second, the third): the sum of the four nodes with the four weights, as `map` and `interpolate` write it.
With the weights of a point at the fractions `x` and `y` of the cell, on real numbers, it is the bilinear interpolation, and it stays between the bounds of the four nodes. -/
theorem u6_cell (c : Cell α) (w : Weights α) :
    let interpolate := fun (f : α × α × α → α) => f c.c00 * w.m00 + f c.c01 * w.m01 + f c.c10 * w.m10 + f c.c11 * w.m11
    c.first w = interpolate (fun v => v.1) ∧ c.second w = interpolate (fun v => v.2.1) ∧ c.third w = interpolate (fun v => v.2.2) := ⟨rfl, rfl, rfl⟩

theorem u6_cell_between (c : Cell ℝ) (x y lo hi : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    let w : Weights ℝ := ⟨(1 - x) * (1 - y), x * (1 - y), (1 - x) * y, x * y⟩
    let within := fun (f : ℝ × ℝ × ℝ → ℝ) => ∀ v ∈ [c.c00, c.c10, c.c01, c.c11], lo ≤ f v ∧ f v ≤ hi
    (within (fun v => v.1) → lo ≤ c.first w ∧ c.first w ≤ hi) ∧ (within (fun v => v.2.1) → lo ≤ c.second w ∧ c.second w ≤ hi) ∧
      (within (fun v => v.2.2) → lo ≤ c.third w ∧ c.third w ≤ hi) := by
  have a : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith) (by linarith)
  have b : 0 ≤ x * (1 - y) := mul_nonneg (by linarith) (by linarith)
  have d : 0 ≤ (1 - x) * y := mul_nonneg (by linarith) (by linarith)
  have e : 0 ≤ x * y := mul_nonneg (by linarith) (by linarith)
  have all : ∀ p q r s : ℝ, lo ≤ p ∧ p ≤ hi → lo ≤ q ∧ q ≤ hi → lo ≤ r ∧ r ≤ hi → lo ≤ s ∧ s ≤ hi →
      lo ≤ p * ((1 - x) * (1 - y)) + r * ((1 - x) * y) + q * (x * (1 - y)) + s * (x * y) ∧ p * ((1 - x) * (1 - y)) + r * ((1 - x) * y) + q * (x * (1 - y)) + s * (x * y) ≤ hi := by
    intro p q r s hp hq hr hs
    have one : (1 - x) * (1 - y) + (1 - x) * y + x * (1 - y) + x * y = 1 := by ring
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hp.1 a, mul_le_mul_of_nonneg_right hr.1 d, mul_le_mul_of_nonneg_right hq.1 b, mul_le_mul_of_nonneg_right hs.1 e]
    · nlinarith [mul_le_mul_of_nonneg_right hp.2 a, mul_le_mul_of_nonneg_right hr.2 d, mul_le_mul_of_nonneg_right hq.2 b, mul_le_mul_of_nonneg_right hs.2 e]
  dsimp only
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    exact all _ _ _ _ (h c.c00 (by simp)) (h c.c10 (by simp)) (h c.c01 (by simp)) (h c.c11 (by simp))

end ProjModel.U6Grids

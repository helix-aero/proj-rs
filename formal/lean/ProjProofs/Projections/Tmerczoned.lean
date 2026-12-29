import ProjProofs.LemmasB
import ProjModel.Gen.projections.tmerczoned.s00

/-! # `tmerczoned`: transverse Mercator zones side by side -/

namespace ProjModel.Gen.projections.tmerczoned

open Real LemmasB

/-- `trunc_i32` of a number that is not negative and holds in an `i32` is its integer part. -/
theorem trunc_floor {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 2 ^ 31) : trunc_i32 v = ⌊v⌋ := by
  have hf : (Num.trunc v : ℝ) = ⌊v⌋ := by
    show (if 0 ≤ v then (⌊v⌋ : ℝ) else (⌈v⌉ : ℝ)) = _
    rw [ite_eq_left h0]
  have f0 : 0 ≤ ⌊v⌋ := Int.floor_nonneg.mpr h0
  have f1 : ⌊v⌋ ≤ 2 ^ 31 - 1 := by
    have : ⌊v⌋ < 2 ^ 31 := Int.floor_lt.mpr (by exact_mod_cast h1)
    omega
  have g0 : (0 : ℝ) ≤ ⌊v⌋ := by exact_mod_cast f0
  have g1 : (⌊v⌋ : ℝ) ≤ 2 ^ 31 - 1 := by exact_mod_cast f1
  unfold trunc_i32
  simp only [Id.run, pure, hf]
  num_goal
  rw [ite_eq_right]
  · unfold Rs.satInt
    have ht : Num.toInt (⌊v⌋ : ℝ) = ⌊v⌋ := by
      show (if (0 : ℝ) ≤ ⌊v⌋ then ⌊(⌊v⌋ : ℝ)⌋ else ⌈(⌊v⌋ : ℝ)⌉) = _
      rw [ite_eq_left g0, Int.floor_intCast]
    simp only [ht]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · push_cast
    rw [not_or, not_lt, not_lt]
    constructor <;> linarith

/-- The inverse finds the zone of the forward when the easting in the zone, `e`, is under half the spacing of the zones
(500 km). -/
theorem zone_found {e offset : ℝ} {n : ℤ} (ho : 0 < offset) (he : |e| < offset / 2) (h0 : 0 < n) (h1 : n < 2 ^ 31 - 1) :
    trunc_i32 ((e + n * offset) / offset + 0.5) = n := by
  have hb := abs_lt.mp he
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
  have n2 : (n : ℝ) < 2 ^ 31 - 1 := by exact_mod_cast h1
  have e1 : (e + n * offset) / offset + 0.5 = n + (e / offset + 1 / 2) := by field_simp; norm_num; ring
  have b1 : -(1 / 2) < e / offset := by rw [lt_div_iff₀ ho]; linarith
  have b2 : e / offset < 1 / 2 := by rw [div_lt_iff₀ ho]; linarith
  rw [trunc_floor (by rw [e1]; linarith) (by rw [e1]; linarith), e1, Int.floor_eq_iff]
  constructor <;> linarith

/-- Past half the spacing the zone found first is the next one, with a wide `width` (12 degrees at the equator): the inverse
then has to look at the neighbour too (`Zoned.inverse_next`). PROJ 9.9.1 stops there and gives another point. -/
theorem zone_missed {e offset : ℝ} {n : ℤ} (ho : 0 < offset) (he : offset / 2 ≤ e) (he' : e < offset) (h0 : 0 < n)
    (h1 : n < 2 ^ 31 - 2) : trunc_i32 ((e + n * offset) / offset + 0.5) = n + 1 := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
  have n2 : (n : ℝ) < 2 ^ 31 - 2 := by exact_mod_cast h1
  have e1 : (e + n * offset) / offset + 0.5 = n + (e / offset + 1 / 2) := by field_simp; norm_num; ring
  have b1 : 1 / 2 ≤ e / offset := by rw [le_div_iff₀ ho]; linarith
  have b2 : e / offset < 1 := by rw [div_lt_iff₀ ho]; linarith
  rw [trunc_floor (by rw [e1]; linarith) (by rw [e1]; linarith), e1, Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

end ProjModel.Gen.projections.tmerczoned

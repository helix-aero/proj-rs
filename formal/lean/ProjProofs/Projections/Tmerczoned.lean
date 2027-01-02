import ProjProofs.LemmasB
import ProjModel.Gen.projections.tmerczoned.s01

/-! # `tmerczoned`: transverse Mercator zones side by side -/

namespace ProjModel.Gen.projections.tmerczoned

open Real LemmasB

/-- `whole_zone` of a number that is not negative and under `2^31 - 1` is its integer part. -/
theorem whole_floor {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 2 ^ 31 - 1) : whole_zone v = .ok ⌊v⌋ := by
  have hf : (Num.trunc v : ℝ) = ⌊v⌋ := by
    show (if 0 ≤ v then (⌊v⌋ : ℝ) else (⌈v⌉ : ℝ)) = _
    rw [ite_eq_left h0]
  have f0 : 0 ≤ ⌊v⌋ := Int.floor_nonneg.mpr h0
  have g0 : (0 : ℝ) ≤ ⌊v⌋ := by exact_mod_cast f0
  have g1 : (⌊v⌋ : ℝ) < 2 ^ 31 - 1 := lt_of_le_of_lt (Int.floor_le v) h1
  have f1 : ⌊v⌋ < 2 ^ 31 - 1 := by exact_mod_cast g1
  unfold whole_zone
  simp only [hf]
  rw [ite_eq_left (by num_goal; rw [abs_of_nonneg g0]; push_cast; linarith)]
  congr 1
  unfold Rs.satInt
  have ht : Num.toInt (⌊v⌋ : ℝ) = ⌊v⌋ := by
    show (if (0 : ℝ) ≤ ⌊v⌋ then ⌊(⌊v⌋ : ℝ)⌋ else ⌈(⌊v⌋ : ℝ)⌉) = _
    rw [ite_eq_left g0, Int.floor_intCast]
  simp only [ht]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A zone past what 32 bits hold is refused, both ways. -/
theorem whole_refused {v : ℝ} (h : 2 ^ 31 ≤ |v|) : whole_zone v = .error .OutsideDomain := by
  have t : |v| - 1 < |(Num.trunc v : ℝ)| := by
    show _ < |(if 0 ≤ v then (⌊v⌋ : ℝ) else (⌈v⌉ : ℝ))|
    split
    · rename_i c
      rw [abs_of_nonneg c, abs_of_nonneg (by exact_mod_cast Int.floor_nonneg.mpr c)]
      linarith [Int.lt_floor_add_one v]
    · rename_i c
      have c := not_le.mp c
      rw [abs_of_neg c, abs_of_nonpos (by exact_mod_cast Int.ceil_le.mpr (by simpa using c.le))]
      linarith [Int.ceil_lt_add_one v]
  unfold whole_zone
  num_goal
  rw [ite_eq_right]
  push_cast
  linarith

/-- The inverse finds the zone of the forward when the easting in the zone, `e`, is under half the spacing of the zones
(500 km). -/
theorem zone_found {e offset : ℝ} {n : ℤ} (ho : 0 < offset) (he : |e| < offset / 2) (h0 : 0 < n) (h1 : n < 2 ^ 31 - 1) :
    whole_zone ((e + n * offset) / offset + 0.5) = .ok n := by
  have hb := abs_lt.mp he
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
  have n2 : (n : ℝ) + 1 ≤ 2 ^ 31 - 1 := by exact_mod_cast h1
  have e1 : (e + n * offset) / offset + 0.5 = n + (e / offset + 1 / 2) := by field_simp; norm_num; ring
  have b1 : -(1 / 2) < e / offset := by rw [lt_div_iff₀ ho]; linarith
  have b2 : e / offset < 1 / 2 := by rw [div_lt_iff₀ ho]; linarith
  rw [whole_floor (by rw [e1]; linarith) (by rw [e1]; linarith), e1]
  congr 1
  rw [Int.floor_eq_iff]
  constructor <;> linarith

/-- Past half the spacing the zone found first is the next one, with a wide `width` (12 degrees at the equator): the inverse
then has to look at the neighbour too (`Zoned.inverse_next`). PROJ 9.9.1 stops there and gives another point. -/
theorem zone_missed {e offset : ℝ} {n : ℤ} (ho : 0 < offset) (he : offset / 2 ≤ e) (he' : e < offset) (h0 : 0 < n)
    (h1 : n < 2 ^ 31 - 2) : whole_zone ((e + n * offset) / offset + 0.5) = .ok (n + 1) := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast h0
  have n2 : (n : ℝ) + 1 ≤ 2 ^ 31 - 2 := by exact_mod_cast h1
  have e1 : (e + n * offset) / offset + 0.5 = n + (e / offset + 1 / 2) := by field_simp; norm_num; ring
  have b1 : 1 / 2 ≤ e / offset := by rw [le_div_iff₀ ho]; linarith
  have b2 : e / offset < 1 := by rw [div_lt_iff₀ ho]; linarith
  rw [whole_floor (by rw [e1]; linarith) (by rw [e1]; linarith), e1]
  congr 1
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

end ProjModel.Gen.projections.tmerczoned

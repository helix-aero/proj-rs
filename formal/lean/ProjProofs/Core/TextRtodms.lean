import ProjProofs.Reals
import ProjModel.Gen.dms

/-! # `rtodms`: what is written for an angle that rounds to whole minutes, and the trimming of zeros -/

namespace ProjModel.TextE2R

open ProjModel

theorem c_int_int (k : ℤ) (h0 : 0 ≤ k) (h1 : k ≤ 2147483647) : Gen.dms.c_int (α := ℝ) (k : ℝ) = k := by
  unfold Gen.dms.c_int
  have ht : (Num.trunc (k : ℝ) : ℝ) = k := by
    show Real'.trunc (k : ℝ) = k
    unfold Real'.trunc
    rw [if_pos (by exact_mod_cast h0), Int.floor_intCast]
  have hi : Num.toInt (k : ℝ) = k := by
    show (if 0 ≤ (k : ℝ) then ⌊(k : ℝ)⌋ else ⌈(k : ℝ)⌉) = k
    rw [if_pos (by exact_mod_cast h0), Int.floor_intCast]
  simp only [ht]
  rw [if_pos]
  · unfold Rs.satInt
    simp only [hi]
    rw [if_neg (by omega), if_neg (by omega)]
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    have a : (0 : ℝ) ≤ k := by exact_mod_cast h0
    have b : (k : ℝ) ≤ 2147483647 := by exact_mod_cast h1
    constructor
    · exact le_trans (by norm_num) a
    · exact le_trans b (by norm_num)

private theorem rem60 (q r : ℕ) (hr : r < 60) :
    (Num.rem (((60 * q + r : ℕ) : ℝ)) (60.0 : ℝ) : ℝ) = r := by
  show ((60 * q + r : ℕ) : ℝ) - 60.0 * Real'.trunc (((60 * q + r : ℕ) : ℝ) / 60.0) = r
  have e : (60.0 : ℝ) = 60 := by norm_num
  rw [e]
  have hf : ⌊((60 * q + r : ℕ) : ℝ) / 60⌋ = (q : ℤ) := by
    rw [Int.floor_eq_iff]
    have : (r : ℝ) < 60 := by exact_mod_cast hr
    have : (0 : ℝ) ≤ r := by positivity
    push_cast
    constructor <;> [rw [le_div_iff₀ (by norm_num)]; rw [div_lt_iff₀ (by norm_num)]] <;> linarith
  unfold Real'.trunc
  rw [if_pos (by positivity), hf]
  push_cast; ring

/-- When the angle rounds to a whole number of minutes, the default format writes `DdM'` and the letter, or
`Dd` and the letter when the minutes are zero too: no seconds. -/
theorem degrees_text_whole (value : ℝ) (letter : Option Char) (deg min : ℕ) (hm : min < 60) (hd : deg ≤ 2147483647)
    (room : Int)
    (hr : ⌊value * 206264806.24709636 + 0.5⌋ = (((deg * 60 + min) * 60000 : ℕ) : ℤ)) :
    Gen.dms.degrees_text (α := ℝ) value letter (Gen.dms.DmsFormat.default' (α := ℝ)) room
      = Gen.dms.cut (α := ℝ)
          (toString (deg : ℤ) ++ "d" ++ (if min = 0 then "" else toString (min : ℤ) ++ "'")
            ++ (match letter with | some c => String.singleton c | none => "")) room := by
  have hres : Rs.rangeI 0 3 = #[0, 1, 2] := by with_unfolding_all rfl
  have e1 : (1.0 : ℝ) = 1 := by norm_num
  have e10 : (10.0 : ℝ) = 10 := by norm_num
  have e60 : (60.0 : ℝ) = 60 := by norm_num
  unfold Gen.dms.degrees_text Gen.dms.DmsFormat.default'
  simp only [hres]
  simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil, pure_bind, if_true,
    show (Gen.dms.DmsWidth.Trimmed = Gen.dms.DmsWidth.Fixed) = False by simp, if_false]
  have res : ((1.0 : ℝ) * 10.0 * 10.0 * 10.0) = 1000 := by norm_num
  rw [res]
  have hn : (Num.floor (value * 206264806.24709636 + 0.5) : ℝ) = (((deg * 60 + min) * 60000 : ℕ) : ℝ) := by
    show ((⌊value * 206264806.24709636 + 0.5⌋ : ℤ) : ℝ) = _
    rw [hr]; norm_cast
  rw [hn]
  have hsec : (Num.rem ((((deg * 60 + min) * 60000 : ℕ) : ℝ) / 1000) (60.0 : ℝ) : ℝ) = 0 := by
    have : (((deg * 60 + min) * 60000 : ℕ) : ℝ) / 1000 = ((60 * (deg * 60 + min) + 0 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this, rem60 _ 0 (by omega), Nat.cast_zero]
  have hr1 : (Num.floor ((((deg * 60 + min) * 60000 : ℕ) : ℝ) / (1000 * 60.0)) : ℝ) = ((60 * deg + min : ℕ) : ℝ) := by
    show ((⌊(((deg * 60 + min) * 60000 : ℕ) : ℝ) / (1000 * 60.0)⌋ : ℤ) : ℝ) = _
    have : (((deg * 60 + min) * 60000 : ℕ) : ℝ) / (1000 * 60.0) = ((60 * deg + min : ℕ) : ℝ) := by
      rw [e60]; push_cast; ring
    rw [this, Int.floor_natCast]; norm_cast
  rw [hsec, hr1]
  have hmin : Gen.dms.c_int (α := ℝ) (Num.rem ((60 * deg + min : ℕ) : ℝ) (60.0 : ℝ)) = (min : ℤ) := by
    rw [rem60 deg min hm]
    exact_mod_cast c_int_int min (by omega) (by omega)
  have hdeg : Gen.dms.c_int (α := ℝ) (Num.floor (((60 * deg + min : ℕ) : ℝ) / (60.0 : ℝ))) = (deg : ℤ) := by
    have : (Num.floor (((60 * deg + min : ℕ) : ℝ) / (60.0 : ℝ)) : ℝ) = ((deg : ℤ) : ℝ) := by
      show ((⌊((60 * deg + min : ℕ) : ℝ) / (60.0 : ℝ)⌋ : ℤ) : ℝ) = _
      congr 1
      rw [Int.floor_eq_iff, e60]
      have : (min : ℝ) < 60 := by exact_mod_cast hm
      have : (0 : ℝ) ≤ min := by positivity
      push_cast
      constructor <;> [rw [le_div_iff₀ (by norm_num)]; rw [div_lt_iff₀ (by norm_num)]] <;> linarith
    rw [this]
    exact c_int_int deg (by omega) (by omega)
  rw [hmin, hdeg]
  have z : Num.eq (0 : ℝ) (0.0 : ℝ) := by show (0 : ℝ) = 0.0; norm_num
  rw [if_neg (not_not.mpr z)]
  by_cases h0 : min = 0
  · subst h0; cases letter <;> simp <;> rfl
  · rw [if_pos (by exact_mod_cast h0), if_neg h0]
    cases letter <;> simp [String.append_assoc] <;> rfl

/-- The literal of `degrees_text` turns a whole number of minutes back into its count of thousandths of a second. -/
theorem floor_conv (k : ℕ) (hk : k ≤ 21660) :
    ⌊(k : ℝ) * Real.pi / 10800 * 206264806.24709636 + 0.5⌋ = ((k * 60000 : ℕ) : ℤ) := by
  have lo := Real.pi_gt_d20
  have hi := Real.pi_lt_d20
  have hk' : (k : ℝ) ≤ 21660 := by exact_mod_cast hk
  have k0 : (0 : ℝ) ≤ k := by positivity
  have e : (0.5 : ℝ) = 1 / 2 := by norm_num
  have a : (k : ℝ) * 3.14159265358979323846 ≤ k * Real.pi := mul_le_mul_of_nonneg_left lo.le k0
  have b : (k : ℝ) * Real.pi ≤ k * 3.14159265358979323847 := mul_le_mul_of_nonneg_left hi.le k0
  have eq : (k : ℝ) * Real.pi / 10800 * 206264806.24709636
      = (k * Real.pi) * (206264806.24709636 / 10800) := by ring
  rw [Int.floor_eq_iff, e, eq]
  push_cast
  constructor
  · have := mul_le_mul_of_nonneg_right a (show (0 : ℝ) ≤ 206264806.24709636 / 10800 by norm_num)
    norm_num at this ⊢; linarith
  · have := mul_le_mul_of_nonneg_right b (show (0 : ℝ) ≤ 206264806.24709636 / 10800 by norm_num)
    norm_num at this ⊢; linarith

theorem lossy_bytes (s : String) : Rs.fromUtf8Lossy (Rs.bytes s) = s := by
  have h : Rs.utf8 (Rs.bytes s) = s.toByteArray := by
    apply ByteArray.ext
    unfold Rs.utf8 Rs.bytes
    apply Array.toList_inj.mp
    simp [Function.comp_def]
  unfold Rs.fromUtf8Lossy String.fromUTF8?
  rw [h, dif_pos s.isValidUTF8]
  rfl

theorem cut_all (s : String) (room : Int) (h : (s.utf8ByteSize : Int) ≤ room) :
    Gen.dms.cut (α := ℝ) s room = Rs.bytes s := by
  unfold Gen.dms.cut
  show Rs.slice (Rs.bytes s) 0 room = Rs.bytes s
  have hs : (Rs.bytes s).size = s.utf8ByteSize := by
    unfold Rs.bytes
    rw [Array.size_map]; rfl
  unfold Rs.slice
  apply Array.toList_inj.mp
  rw [Array.toList_extract, List.extract_eq_take_drop, Int.toNat_zero, List.drop_zero, Nat.sub_zero,
    List.take_of_length_le]
  rw [Array.length_toList, hs]; omega

/-- A whole number of minutes, up to 361 degrees, is written `DdM'N` south or north of zero with its letter:
the angle `±(deg + min/60)·π/180` comes out with exactly its degrees and minutes. -/
theorem rtodms_whole (neg : Bool) (deg min : ℕ) (hm : min < 60) (hd : deg ≤ 360) (hpos : 0 < deg * 60 + min)
    (N S : Char) (hN : N ≠ '\x00') (hS : S ≠ '\x00') (room : ℕ) (hroom0 : room ≠ 0)
    (hroom : (toString (deg : ℤ) ++ "d" ++ (if min = 0 then "" else toString (min : ℤ) ++ "'")
      ++ String.singleton (if neg then S else N)).utf8ByteSize ≤ room) :
    Gen.dms.rtodms (α := ℝ) ((if neg then -1 else 1) * (((deg * 60 + min : ℕ) : ℝ) * Real.pi / 10800))
        (Gen.dms.DmsSign.Hemisphere N S) (Gen.dms.DmsFormat.default' (α := ℝ)) room
      = toString (deg : ℤ) ++ "d" ++ (if min = 0 then "" else toString (min : ℤ) ++ "'")
          ++ String.singleton (if neg then S else N) := by
  have v0 : (0 : ℝ) < ((deg * 60 + min : ℕ) : ℝ) * Real.pi / 10800 := by
    have : (0 : ℝ) < ((deg * 60 + min : ℕ) : ℝ) := by exact_mod_cast hpos
    have := Real.pi_pos
    positivity
  have body : ∀ c : Char, (toString (deg : ℤ) ++ "d" ++ (if min = 0 then "" else toString (min : ℤ) ++ "'")
        ++ String.singleton c).utf8ByteSize ≤ room →
      Rs.fromUtf8Lossy (Gen.dms.degrees_text (α := ℝ) (((deg * 60 + min : ℕ) : ℝ) * Real.pi / 10800) (some c)
        (Gen.dms.DmsFormat.default' (α := ℝ)) room)
      = toString (deg : ℤ) ++ "d" ++ (if min = 0 then "" else toString (min : ℤ) ++ "'") ++ String.singleton c := by
    intro c hc
    rw [degrees_text_whole _ _ deg min hm (by omega) _ (floor_conv _ (by omega))]
    rw [cut_all _ _ (by exact_mod_cast hc), lossy_bytes]
  have z : (0.0 : ℝ) = 0 := by norm_num
  have hr : ((room : ℕ) : Int) ≠ 0 := by exact_mod_cast hroom0
  unfold Gen.dms.rtodms Gen.dms.letter_of
  rw [if_neg hr]
  cases neg
  · simp only [Bool.false_eq_true, if_false, one_mul, z] at hroom ⊢
    rw [if_neg (not_lt.mpr v0.le)]
    simp only [ne_eq, hN, not_false_eq_true, decide_true, if_true, pure_bind]
    rw [body N hroom]
    simp [Id.run]
    rfl
  · simp only [if_true, neg_one_mul, z] at hroom ⊢
    rw [if_pos (neg_lt_zero.mpr v0)]
    simp only [ne_eq, hS, not_false_eq_true, decide_true, if_true, pure_bind, neg_neg]
    rw [body S hroom]
    simp [Id.run]
    rfl

end ProjModel.TextE2R

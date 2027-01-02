import ProjProofs.Reals
import ProjModel.Gen.dms

/-! # `trim_seconds`: which zeros go -/

namespace ProjModel.TextE2T

open ProjModel

private theorem back (bytes : Array Int) (hb : ∀ i, Rs.idx bytes i = bytes.toList.getD i.toNat default)
    (f : ℕ → Int → Id (ForInStep Int))
    (hf : ∀ k p, f k p = if ¬(p > 0 ∧ Rs.idx bytes p = 48) then pure (.done p) else pure (.yield (p - 1)))
    (i z : ℕ) (hz : ∀ k, i < k → k ≤ i + z → Rs.idx bytes k = 48)
    (hstop : ¬((i : Int) > 0 ∧ Rs.idx bytes i = 48)) (l : List ℕ) (hl : z < l.length) :
    (forIn l ((i + z : ℕ) : Int) f : Id Int) = pure (i : Int) := by
  induction z generalizing l with
  | zero =>
    cases l with
    | nil => simp at hl
    | cons a r => rw [List.forIn_cons, hf, Nat.add_zero, if_pos hstop]; rfl
  | succ z ih =>
    cases l with
    | nil => simp at hl
    | cons a r =>
      have h48 := hz (i + (z + 1)) (by omega) (le_refl _)
      rw [List.forIn_cons, hf, if_neg (not_not.mpr ⟨by omega, h48⟩)]
      simp only [pure_bind]
      rw [show ((i + (z + 1) : ℕ) : Int) - 1 = ((i + z : ℕ) : Int) by push_cast; ring]
      exact ih (fun k h1 h2 => hz k h1 (by omega)) r (by simpa using hl)

private theorem idx_list (bytes : Array Int) (i : Int) : Rs.idx bytes i = bytes.toList.getD i.toNat default := by
  simp [Rs.idx, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- The zeros that end the seconds go; the point goes with them when no decimal is left. `suf` is the quote and
the letter; `suffix_len` is its length plus one, as `degrees_text` passes it. -/
theorem trim_zeros (pre suf : List Int) (c : Int) (z : ℕ) (hc : c ≠ 48) (hz : 0 < z ∨ c = 46)
    (hlen : z < Rs.loopFuel) :
    Gen.dms.trim_seconds (α := ℝ) (pre ++ c :: (List.replicate z 48 ++ suf)).toArray ((suf.length : Int) + 1)
      = ((if c = 46 then pre else pre ++ [c]) ++ suf).toArray := by
  set L := pre ++ c :: (List.replicate z 48 ++ suf) with hL
  have hsize : (Int.ofNat L.toArray.size) = ((pre.length + z + 1 + suf.length : ℕ) : Int) := by
    rw [hL]; simp; omega
  have hq : ((pre.length + z + 1 + suf.length : ℕ) : Int) - ((suf.length : Int) + 1) = ((pre.length + z : ℕ) : Int) := by
    push_cast; ring
  have hget : ∀ k, pre.length < k → k ≤ pre.length + z → Rs.idx L.toArray (k : Int) = 48 := by
    intro k h1 h2
    rw [idx_list, List.toList_toArray, Int.toNat_natCast, hL, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, k - pre.length = j + 1 := ⟨k - pre.length - 1, by omega⟩
    rw [hj, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
      if_pos (by omega)]
    rfl
  have hpc : Rs.idx L.toArray (pre.length : Int) = c := by
    rw [idx_list, List.toList_toArray, Int.toNat_natCast, hL, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (le_refl _)]
    simp
  have hloop := back L.toArray (idx_list _) (fun _ p =>
      if ¬(p > 0 ∧ Rs.idx L.toArray p = 48) then pure (.done p) else pure (.yield (p - 1))) (fun _ _ => rfl)
    pre.length z hget (by rw [hpc]; exact fun h => hc h.2)
    (List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1)) (by rw [List.length_range']; omega)
  unfold Gen.dms.trim_seconds
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, hsize, hq]
  rw [if_neg (by push_cast; omega), hloop]
  simp only [pure_bind, hpc]
  have tail : Rs.slice L.toArray (((pre.length + z : ℕ) : Int) + 1) ((pre.length + z + 1 + suf.length : ℕ) : Int)
      = suf.toArray := by
    apply Array.toList_inj.mp
    have e : L = (pre ++ c :: List.replicate z 48) ++ suf := by simp [hL]
    have n : (((pre.length + z : ℕ) : Int) + 1).toNat = (pre ++ c :: List.replicate z 48).length := by
      simp; omega
    unfold Rs.slice
    rw [Array.toList_extract, List.extract_eq_take_drop, n, Int.toNat_natCast, List.toList_toArray, e,
      List.drop_left' rfl, List.take_of_length_le]
    simp; omega
  have front : ∀ p : ℕ, p ≤ L.length → Rs.slice L.toArray 0 (p : Int) = (L.take p).toArray := by
    intro p _
    apply Array.toList_inj.mp
    simp [Rs.slice, List.extract_eq_take_drop]
  by_cases h46 : c = 46
  · rw [if_neg (not_not.mpr h46), if_pos h46, if_pos (by push_cast; omega), tail,
      front _ (by rw [hL]; simp)]
    have : L.take pre.length = pre := by rw [hL, List.take_left' rfl]
    rw [this]; simp
  · have hz' : 0 < z := hz.resolve_right h46
    rw [if_pos h46, if_neg h46, if_pos (by push_cast; omega), tail,
      show (pre.length : Int) + 1 = ((pre.length + 1 : ℕ) : Int) by push_cast; ring,
      front _ (by rw [hL]; simp)]
    have : L.take (pre.length + 1) = pre ++ [c] := by
      rw [hL, show pre ++ c :: (List.replicate z 48 ++ suf) = (pre ++ [c]) ++ (List.replicate z 48 ++ suf) by simp,
        List.take_left' (by simp)]
    rw [this]; simp

end ProjModel.TextE2T

import ProjProofs.Core.TextDms
import ProjProofs.Core.TextStrtod
import ProjProofs.Core.TextRtodms

/-! # `dmstor` on `DdM'H`, and `rtodms` then `dmstor` on whole minutes -/

namespace ProjModel.TextF2

open ProjModel ProjModel.TextE2D ProjModel.TextE2N ProjModel.TextE2R

private theorem copy_loop (L : List Int) (hk : ∀ c ∈ L, Kept c) (hlen : L.length ≤ 63)
    (f : ℕ → Array Int × Int → Id (ForInStep (Array Int × Int)))
    (hf : ∀ k (s : Array Int × Int), f k s = if ¬(Int.ofNat s.1.size < Gen.dms.MAX_WORK (α := ℝ) - 1 ∧
          (Option.map (fun c => Rs.isGraphic c || decide (c = 194) || decide (c = 176))
            (Rs.getO L.toArray s.2)).getD false = true)
      then pure (.done (s.1, s.2)) else pure (.yield (s.1.push (Rs.idx L.toArray s.2), s.2 + 1)))
    (suf pre : List Int) (e : L = pre ++ suf) (l : List ℕ) (hl : suf.length < l.length) :
    (forIn l (pre.toArray, (pre.length : Int)) f : Id _) = pure (L.toArray, (L.length : Int)) := by
  induction suf generalizing pre l with
  | nil =>
    cases l with
    | nil => simp at hl
    | cons a r =>
      rw [List.append_nil] at e
      subst e
      rw [List.forIn_cons, hf, if_pos]
      · rfl
      · simp only [getO_nat, List.getElem?_eq_none (le_refl _)]; simp
  | cons c suf ih =>
    cases l with
    | nil => simp at hl
    | cons a r =>
      have hg : L[pre.length]? = some c := by rw [e]; simp
      have hpre : pre.length < 63 := by
        have := congrArg List.length e
        simp at this; omega
      rw [List.forIn_cons, hf, if_neg]
      · simp only [pure_bind]
        have hi : Rs.idx L.toArray (pre.length : Int) = c := by simp [Rs.idx, hg]
        have := ih (pre ++ [c]) (by simp [e]) r (by simpa using hl)
        rw [hi]
        simpa using this
      · rw [not_not]
        refine ⟨?_, ?_⟩
        · simp [Gen.dms.MAX_WORK]; omega
        · rw [getO_nat, hg]; exact hk c (by rw [e]; simp)
/-- `DdM'H`: degrees and minutes weighted by `VM`, negated for `S` and `W`, every byte read. -/
theorem dmstor_dm (ds ms : List Int) (h : Int) (neg : Bool) (d m : ℝ)
    (hh : h ∈ (if neg then [83, 115, 87, 119] else [78, 110, 69, 101] : List Int))
    (h1 : Starts ds) (h2 : Starts ms)
    (hk : ∀ c ∈ ds ++ 100 :: (ms ++ [39, h]), Kept c)
    (hlen : (ds ++ 100 :: (ms ++ [39, h])).length ≤ 63)
    (hD : Gen.dms.strtod_before_d (α := ℝ) (ds ++ 100 :: (ms ++ [39, h])).toArray = (d, (ds.length : Int)))
    (hM : Gen.dms.strtod_before_d (α := ℝ) (ms ++ [39, h]).toArray = (m, (ms.length : Int))) :
    Gen.dms.dmstor_with_end (α := ℝ) (ds ++ 100 :: (ms ++ [39, h])).toArray
      = ((if neg then -1 else 1) * (d * Rs.idx Gen.dms.VM 0 + m * Rs.idx Gen.dms.VM 1),
          (((ds ++ 100 :: (ms ++ [39, h])).length : ℕ) : Int)) := by
  obtain ⟨c0, t0, e0, d0⟩ := h1
  obtain ⟨c1, t1, e1, d1⟩ := h2
  generalize hL : ds ++ 100 :: (ms ++ [39, h]) = L at hk hlen hD ⊢
  have dig : ∀ c : Int, (Rs.isDigit c || decide (c = 46)) = true → c = 46 ∨ (48 ≤ c ∧ c ≤ 57) := by
    intro c hc
    simp only [Rs.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  have hc0 := dig c0 d0
  have g0 : L[0]? = some c0 := by rw [← hL, e0]; rfl
  have r0 : L.length < 1000000 := by omega
  have g0' : Rs.getO L.toArray 0 = some c0 := by
    have := getO_nat L 0
    rw [Nat.cast_zero] at this
    rw [this, g0]
  unfold Gen.dms.dmstor_with_end
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hfuel : 5 ≤ (Rs.loopFuel - 0 + 1 - 1) / 1 := by unfold Rs.loopFuel; omega
  have hfuel2 : L.length < (Rs.loopFuel - 0 + 1 - 1) / 1 := by unfold Rs.loopFuel; omega
  generalize (Rs.loopFuel - 0 + 1 - 1) / 1 = N at hfuel hfuel2 ⊢
  have hws : (forIn (List.range' 0 N) (0 : Int) (fun _ i =>
      if ¬(Option.map (fun x__ => Rs.isAsciiWs x__) (Rs.getO L.toArray i)).getD false = true then
        pure (ForInStep.done i) else pure (ForInStep.yield (i + 1))) : Id Int) = pure 0 := by
    have hw : Rs.isAsciiWs c0 = false := by
      unfold Rs.isAsciiWs
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [List.range'_succ, List.forIn_cons, if_pos (by rw [g0']; simp [hw])]
    rfl
  rw [hws]
  simp only [pure_bind]
  have hcopy := copy_loop L hk hlen (fun _ s =>
      if ¬(Int.ofNat s.1.size < Gen.dms.MAX_WORK (α := ℝ) - 1 ∧
          (Option.map (fun c => Rs.isGraphic c || decide (c = 194) || decide (c = 176))
            (Rs.getO L.toArray s.2)).getD false = true)
      then pure (.done (s.1, s.2)) else pure (.yield (s.1.push (Rs.idx L.toArray s.2), s.2 + 1)))
    (fun _ _ => rfl) L [] rfl (List.range' 0 N) (by simpa using hfuel2)
  rw [show (([] : List Int).toArray) = #[] from rfl] at hcopy
  simp only [List.length_nil, Nat.cast_zero] at hcopy
  rw [hcopy]
  simp only [pure_bind, g0']
  rw [if_neg (by omega)]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 4 := ⟨N - 4, by omega⟩
  simp only [List.range'_succ, List.forIn_cons]
  have sl : ∀ (pre suf : List Int), L = pre ++ suf →
      Rs.slice L.toArray (pre.length : Int) (Int.ofNat L.toArray.size) = suf.toArray := by
    intro pre suf e
    apply Array.toList_inj.mp
    simp [Rs.slice, e, List.extract_eq_take_drop]
    omega
  have s0 : Rs.slice L.toArray 0 (Int.ofNat L.toArray.size) = L.toArray := by simpa using sl [] L rfl
  have p1 : Rs.getO L.toArray (ds.length : Int) = some 100 := by
    rw [getO_nat, ← hL]; simp
  have c1d := dig c1 d1
  have at1 : ds ++ 100 :: (ms ++ [39, h]) = (ds ++ [100]) ++ (ms ++ [39, h]) := by simp
  have at3 : ds ++ 100 :: (ms ++ [39, h]) = (ds ++ [100] ++ ms ++ [39]) ++ [h] := by simp
  have l2 : ((ds ++ [100]).length : Int) + (ms.length : Int) + 1 = ((ds ++ [100] ++ ms ++ [39]).length : Int) := by
    simp only [List.length_append, List.length_cons, List.length_nil]; push_cast; ring
  have gAt : ∀ (pre suf : List Int), L = pre ++ suf → Rs.getO L.toArray (pre.length : Int) = suf.head? := by
    intro pre suf e
    rw [getO_nat, e, List.getElem?_append_right (le_refl _), Nat.sub_self, List.head?_eq_getElem?]
  have g1 : Rs.getO L.toArray ((ds ++ [100]).length : Int) = some c1 := by
    rw [gAt _ _ (hL.symm.trans at1), e1]; rfl
  have g3 : Rs.getO L.toArray ((ds ++ [100] ++ ms ++ [39]).length : Int) = some h := by
    rw [gAt _ _ (hL.symm.trans at3)]; rfl
  have p2 : Rs.getO L.toArray (((ds ++ [100]).length : Int) + (ms.length : Int)) = some 39 := by
    have := gAt (ds ++ [100] ++ ms) [39, h] (by rw [← hL]; simp)
    rw [List.length_append, Nat.cast_add] at this
    rw [this]; rfl
  have sM := sl _ _ (hL.symm.trans at1)
  have isD : ∀ c : Int, (Rs.isDigit c || decide (c = 46)) = true →
      (Option.map (fun c => Rs.isDigit c || decide (c = 46)) (some c)).getD false = true := fun c hc => hc
  have nD : (Option.map (fun c => Rs.isDigit c || decide (c = 46)) (some h)).getD false = false := by
    cases neg <;> simp only [Bool.false_eq_true, if_false, if_true, List.mem_cons, List.not_mem_nil, or_false] at hh <;>
      rcases hh with rfl | rfl | rfl | rfl <;> rfl
  rw [if_neg (show ¬¬(0 : Int) < 3 by omega), if_neg (not_not.mpr (by rw [g0']; exact isD _ d0))]
  rw [s0, hD]
  simp only [zero_add (ds.length : Int), p1]
  rw [if_neg (show ¬(0 : Int) < 0 by omega)]
  simp only [pure_bind]
  rw [show (ds.length : Int) + 1 = ((ds ++ [100]).length : Int) by simp]
  rw [if_neg (show ¬¬(0 : Int) + 1 < 3 by omega), if_neg (not_not.mpr (by rw [g1]; exact isD _ d1))]
  rw [sM, hM]
  simp only [p2]
  rw [if_neg (show ¬(1 : Int) < 0 + 1 by omega)]
  simp only [pure_bind]
  rw [l2]
  rw [if_neg (show ¬¬(1 : Int) + 1 < 3 by omega), if_pos (by rw [g3, nD]; simp)]
  simp only [pure_bind]
  have hlast : (L.length : Int) = ((ds ++ [100] ++ ms ++ [39]).length : Int) + 1 := by
    rw [← hL]; simp only [List.length_append, List.length_cons, List.length_nil]; push_cast; ring
  have z : (0.0 : ℝ) = 0 := by norm_num
  rw [g3, hlast]
  cases neg <;> simp only [Bool.false_eq_true, if_false, if_true, List.mem_cons, List.not_mem_nil, or_false] at hh ⊢ <;>
    rcases hh with rfl | rfl | rfl | rfl
  all_goals
    simp only [Option.bind_some, Gen.dms.SYMBOLS]
    simp [List.findIdx?_toArray, List.findIdx?_cons, z]
    try ring
/-- The bytes of an ASCII string are its characters' codes. -/
private theorem bytes_ascii (l : List Char) (h : ∀ c ∈ l, c.toNat < 128) : Rs.bytes (String.ofList l) = bytes l := by
  have key : Rs.utf8 (bytes l) = l.utf8Encode := by
    have := fromUtf8_ascii l h
    unfold Rs.fromUtf8 at this
    split at this
    · next s hs =>
      have e : s = String.ofList l := by injection this
      subst e
      unfold String.fromUTF8? at hs
      split at hs
      · have := congrArg String.toByteArray (Option.some.inj hs)
        rw [String.toByteArray_ofList] at this
        exact this
      · exact absurd hs (by simp)
    · exact absurd this (by simp)
  have u : (String.ofList l).toUTF8 = Rs.utf8 (bytes l) := by
    rw [key]; exact String.toByteArray_ofList
  unfold Rs.bytes
  rw [u]
  unfold Rs.utf8 bytes
  apply Array.toList_inj.mp
  simp only [Array.toList_map, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  have := h c hc
  have hb : (byte c).toNat = c.toNat := by unfold byte; omega
  simp only [Function.comp_apply, hb]
  unfold byte
  rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']
  omega
private theorem toString_nat (n : Nat) : toString (n : Int) = String.ofList (Nat.toDigits 10 n) := rfl
private theorem digits_toDigits (n : Nat) : Digits (Nat.toDigits 10 n) := by
  intro c hc
  have h := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) hc
  unfold Char.isDigit at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  have h1 : 48 ≤ c.toNat := UInt32.le_iff_toNat_le.mp h.1
  have h2 : c.toNat ≤ 57 := UInt32.le_iff_toNat_le.mp h.2
  unfold Rs.isDigit byte
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega
private theorem val_toDigits (n : Nat) : TextE2N.val (Nat.toDigits 10 n) = n := by
  have := Nat.ofDigitChars_toDigits (b := 10) (n := n) (by omega) (by omega)
  rw [Nat.ofDigitChars_eq_foldl] at this
  exact this
private theorem int_before_d (ds rest : List Char) (hd : Digits ds) (hne : ds ≠ []) (hl : ds.length ≤ 3)
    (hr : ∀ c, rest.head? = some c → c = 'd' ∨ c = '\'') :
    Gen.dms.strtod_before_d (α := ℝ) (bytes (ds ++ rest)).toList.toArray
      = ((TextE2N.val ds : ℝ), (ds.length : Int)) := by
  have hnum : ∀ x ∈ ds.map byte, (decide (x = 100) || decide (x = 68)) = false := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have := digit_range (hd c hc)
    simp only [Bool.or_eq_false_iff, byte]
    exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (((bytes (ds ++ rest)).findIdx? (fun c => decide (c = 100) || decide (c = 68))).map
      Int.ofNat).getD (Int.ofNat (bytes (ds ++ rest)).size) = ((ds.length + k : ℕ) : Int) := by
    simp only [bytes, List.findIdx?_toArray, List.map_append, List.findIdx?_append,
      List.findIdx?_eq_none_iff.mpr hnum, Option.none_or, List.size_toArray, List.length_append, List.length_map]
    cases (rest.map byte).findIdx? (fun c => decide (c = 100) || decide (c = 68)) with
    | none => exact ⟨rest.length, by simp⟩
    | some i => exact ⟨i, by simp [Nat.add_comm]⟩
  have hs : Rs.slice (bytes (ds ++ rest)) 0 ((ds.length + k : ℕ) : Int) = bytes (ds ++ rest.take k) := by
    apply Array.toList_inj.mp
    have e1 : ((ds.length : Int) + (k : Int)).toNat = ds.length + k := by omega
    simp [Rs.slice, bytes, List.extract_eq_take_drop, List.take_append, List.map_take, e1, List.take_of_length_le]
  rw [Array.toArray_toList]
  unfold Gen.dms.strtod_before_d
  simp only [hk, hs]
  have := strtod_decimal ds [] (rest.take k) hd (by simp [Digits]) hne false (by simp)
    (by unfold Rs.loopFuel; omega) (by simp) (by
      intro c hc
      have hc' : rest.head? = some c := by
        cases rest with
        | nil => simp at hc
        | cons a t =>
          cases k with
          | zero => simp at hc
          | succ k => simpa using hc
      rcases hr c hc' with rfl | rfl <;> refine ⟨by decide, by decide, by decide, by decide⟩)
  simpa using this
private theorem starts_digits (ds : List Char) (hd : Digits ds) (hne : ds ≠ []) : Starts (ds.map byte) := by
  obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact ⟨byte c, t.map byte, rfl, by rw [hd c (by simp)]; rfl⟩
private theorem kept_digits (ds : List Char) (hd : Digits ds) : ∀ c ∈ ds.map byte, Kept c := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  have := digit_range (hd c hc)
  unfold Kept Rs.isGraphic byte
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega
private theorem near (n : ℕ) (hn : n ≤ 21660) (neg : Bool) :
    |(if neg then -1 else 1) * ((Gen.dms.DEG_TO_RAD : ℝ) * ((n : ℝ) / 60))
      - (if neg then -1 else 1) * ((n : ℝ) * Real.pi / 10800)| ≤ 1e-15 := by
  have e : (Gen.dms.DEG_TO_RAD : ℝ) = 0.017453292519943296 := rfl
  have lo := Real.pi_gt_d20
  have hi := Real.pi_lt_d20
  have h1 : |(Gen.dms.DEG_TO_RAD : ℝ) - Real.pi / 180| ≤ 1e-18 := by
    rw [e, abs_le]; constructor <;> norm_num at lo hi ⊢ <;> linarith
  have h2 : (n : ℝ) / 60 ≤ 361 := by
    have : (n : ℝ) ≤ 21660 := by exact_mod_cast hn
    linarith
  have h3 : |(Gen.dms.DEG_TO_RAD : ℝ) * ((n : ℝ) / 60) - (n : ℝ) * Real.pi / 10800| ≤ 1e-15 := by
    rw [show (Gen.dms.DEG_TO_RAD : ℝ) * ((n : ℝ) / 60) - (n : ℝ) * Real.pi / 10800
      = ((Gen.dms.DEG_TO_RAD : ℝ) - Real.pi / 180) * ((n : ℝ) / 60) by ring, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) / 60 by positivity)]
    exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans (by norm_num)
  rw [← mul_sub, abs_mul]
  have : |(if neg then -1 else 1 : ℝ)| = 1 := by cases neg <;> simp
  rw [this, one_mul]; exact h3
/-- What `rtodms` writes for `±(deg + min/60)` degrees reads back, every byte, within `1e-15` radian. -/
theorem rtodms_dmstor_dm (neg : Bool) (min : ℕ) (hm : min < 60) (hm0 : min ≠ 0) (deg : ℕ) (hd : deg ≤ 360)
    (N S : Char) (hN : N ∈ ['N', 'n', 'E', 'e']) (hS : S ∈ ['S', 's', 'W', 'w']) (room : ℕ) (hroom : 16 ≤ room) :
    let a : ℝ := (if neg then -1 else 1) * (((deg * 60 + min : ℕ) : ℝ) * Real.pi / 10800)
    let t := Gen.dms.rtodms (α := ℝ) a (Gen.dms.DmsSign.Hemisphere N S) (Gen.dms.DmsFormat.default' (α := ℝ)) room
    Gen.dms.dmstor_with_end (α := ℝ) (Rs.bytes t)
        = ((if neg then -1 else 1) * ((Gen.dms.DEG_TO_RAD : ℝ) * ((deg : ℝ) + (min : ℝ) / 60)), Int.ofNat (Rs.bytes t).size)
      ∧ |(Gen.dms.dmstor_with_end (α := ℝ) (Rs.bytes t)).1 - a| ≤ 1e-15 := by
  intro a t
  set h : Char := if neg then S else N with hh
  have hh' : h ∈ (if neg then ['S', 's', 'W', 'w'] else ['N', 'n', 'E', 'e'] : List Char) := by
    rw [hh]; cases neg <;> simp only [Bool.false_eq_true, if_false, if_true] <;> assumption
  have facts : h.toNat < 128 ∧ Kept (byte h) ∧ N ≠ '\x00' ∧ S ≠ '\x00'
      ∧ byte h ∈ (if neg then [83, 115, 87, 119] else [78, 110, 69, 101] : List Int) := by
    have nz : N ≠ '\x00' ∧ S ≠ '\x00' := by
      constructor
      · rintro rfl; exact absurd hN (by decide)
      · rintro rfl; exact absurd hS (by decide)
    revert hh'
    generalize h = x
    cases neg <;> simp only [Bool.false_eq_true, if_false, if_true, List.mem_cons, List.not_mem_nil, or_false] <;>
      rintro (rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by unfold Kept; decide, nz.1, nz.2, by decide⟩
  obtain ⟨h128, hkh, hN0, hS0, hb⟩ := facts
  have hdd := digits_toDigits deg
  have ldeg : (Nat.toDigits 10 deg).length ≤ 3 := (Nat.length_toDigits_le_iff (by omega) (by omega)).mpr (by omega)
  have hmd := digits_toDigits min
  have lmin : (Nat.toDigits 10 min).length ≤ 2 := (Nat.length_toDigits_le_iff (by omega) (by omega)).mpr (by omega)
  set l : List Char := Nat.toDigits 10 deg ++ 'd' :: (Nat.toDigits 10 min ++ ['\'', h]) with hl
  have lascii : ∀ c ∈ l, c.toNat < 128 := by
    intro c hc
    rw [hl] at hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | rfl | hc | rfl | rfl
    · have := digit_range (hdd c hc); omega
    · decide
    · have := digit_range (hmd c hc); omega
    · decide
    · exact h128
  have llen : l.length ≤ 16 := by rw [hl]; simp; omega
  have str : toString (deg : ℤ) ++ "d" ++ (if min = 0 then "" else toString (min : ℤ) ++ "'")
      ++ String.singleton h = String.ofList l := by
    rw [if_neg hm0, toString_nat, toString_nat, hl]
    apply String.toList_inj.mp
    simp
  have hsz : ∀ s : String, (Rs.bytes s).size = s.utf8ByteSize := by
    intro s; unfold Rs.bytes; rw [Array.size_map]; rfl
  have hbytes : Rs.bytes (String.ofList l) = bytes l := bytes_ascii l lascii
  have ht : t = String.ofList l := by
    have := rtodms_whole neg deg min (by omega) hd (by omega) N S hN0 hS0 room (by omega) (by
      rw [← hh, str, ← hsz, hbytes]; simp [bytes]; omega)
    rw [← hh, str] at this
    exact this
  have hr : Gen.dms.dmstor_with_end (α := ℝ) (bytes l)
      = ((if neg then -1 else 1) * ((Gen.dms.DEG_TO_RAD : ℝ) * ((deg : ℝ) + (min : ℝ) / 60)), (l.length : Int)) := by
    have e : l.map byte = (Nat.toDigits 10 deg).map byte ++ 100 :: ((Nat.toDigits 10 min).map byte ++ [39, byte h]) := by
      simp [hl, byte]
    have hD := int_before_d (Nat.toDigits 10 deg) ('d' :: (Nat.toDigits 10 min ++ ['\'', h])) hdd Nat.toDigits_ne_nil ldeg
      (by simp)
    have hM := int_before_d (Nat.toDigits 10 min) ['\'', h] hmd Nat.toDigits_ne_nil (by omega) (by simp)
    simp only [bytes, List.toList_toArray, List.map_append, List.map_cons, List.map_nil, show byte 'd' = 100 from rfl,
      show byte '\'' = 39 from rfl, val_toDigits] at hD hM
    have := dmstor_dm ((Nat.toDigits 10 deg).map byte) ((Nat.toDigits 10 min).map byte) (byte h) neg deg min hb
      (starts_digits _ hdd Nat.toDigits_ne_nil) (starts_digits _ hmd Nat.toDigits_ne_nil)
      (by
        intro c hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with hc | rfl | hc | rfl | rfl
        · exact kept_digits _ hdd c hc
        · unfold Kept; decide
        · exact kept_digits _ hmd c hc
        · unfold Kept; decide
        · exact hkh)
      (by rw [← e, List.length_map]; omega) (by simpa using hD) (by simpa using hM)
    rw [bytes, e, this, ← e, List.length_map]
    have e0 : (Rs.idx Gen.dms.VM 0 : ℝ) = 0.017453292519943296 := rfl
    have e1 : (Rs.idx Gen.dms.VM 1 : ℝ) = 0.0002908882086657216 := rfl
    have e2 : (Gen.dms.DEG_TO_RAD : ℝ) = 0.017453292519943296 := rfl
    rw [e0, e1, e2]
    refine Prod.ext ?_ rfl
    norm_num
    ring
  have hfin : Gen.dms.dmstor_with_end (α := ℝ) (Rs.bytes t)
      = ((if neg then -1 else 1) * ((Gen.dms.DEG_TO_RAD : ℝ) * ((deg : ℝ) + (min : ℝ) / 60)), Int.ofNat (Rs.bytes t).size) := by
    rw [ht, hbytes, hr]; simp [bytes]
  refine ⟨hfin, ?_⟩
  rw [hfin]
  have := near (deg * 60 + min) (by omega) neg
  have ev : (deg : ℝ) + (min : ℝ) / 60 = (((deg * 60 + min : ℕ)) : ℝ) / 60 := by push_cast; ring
  rw [ev]
  exact this

end ProjModel.TextF2

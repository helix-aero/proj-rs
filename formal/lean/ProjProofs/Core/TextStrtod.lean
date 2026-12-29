import ProjProofs.Reals
import ProjModel.Gen.dms

/-! # C `strtod` as `dms.rs` rewrites it: the number read from a run of digits -/

namespace ProjModel.TextE2N

open ProjModel

theorem scan (p : Int → Prop) [DecidablePred p] (f : ℕ → Int → Id (ForInStep Int))
    (hf : ∀ k i, f k i = if p i then pure (.yield (i + 1)) else pure (.done i)) (l : List ℕ) (n : ℕ) (i : Int)
    (h1 : ∀ k < n, p (i + k)) (h2 : ¬ p (i + n)) (hl : n < l.length) :
    (forIn l i f : Id Int) = pure (i + n) := by
  induction n generalizing i l with
  | zero =>
    cases l with
    | nil => simp at hl
    | cons a r =>
      rw [List.forIn_cons, hf, if_neg (by simpa using h2)]; simp
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons a r =>
      rw [List.forIn_cons, hf, if_pos (by simpa using h1 0 (by omega))]
      simp only [pure_bind]
      rw [ih r (i + 1) (fun k hk => by
          have := h1 (k + 1) (by omega)
          rwa [show i + 1 + (k : Int) = i + ((k + 1 : ℕ) : Int) by push_cast; ring])
        (by rwa [show i + 1 + (n : Int) = i + ((n + 1 : ℕ) : Int) by push_cast; ring]) (by simpa using hl)]
      congr 1; push_cast; ring

/-- The number a run of ASCII digits writes. -/
def val (l : List Char) : ℕ := l.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

def byte (c : Char) : Int := c.toNat

/-- The bytes of an ASCII text. -/
def bytes (l : List Char) : Array Int := (l.map byte).toArray

def Digits (l : List Char) : Prop := ∀ c ∈ l, Rs.isDigit (byte c) = true

theorem digit_range {c : Char} (h : Rs.isDigit (byte c) = true) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  unfold Rs.isDigit byte at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  omega

theorem fromUtf8_ascii (l : List Char) (h : ∀ c ∈ l, c.toNat < 128) : Rs.fromUtf8 (bytes l) = .ok (String.ofList l) := by
  have e : ∀ l : List Char, (∀ c ∈ l, c.toNat < 128) → Rs.utf8 (bytes l) = l.utf8Encode := by
    intro l
    induction l with
    | nil => intro _; apply ByteArray.ext; simp [Rs.utf8, bytes]
    | cons c r ih =>
      intro h
      have hc := h c (by simp)
      have h1 : c.utf8Size = 1 := by
        have hv : c.val.toNat = c.toNat := rfl
        unfold Char.utf8Size
        rw [if_pos]
        rw [UInt32.le_iff_toNat_le, hv]; simp; omega
      rw [List.utf8Encode_cons, List.utf8Encode_singleton, String.utf8EncodeChar_eq_singleton h1,
        ← ih (fun d hd => h d (by simp [hd]))]
      apply ByteArray.ext
      have hv : c.val.toUInt8 = c.toNat.toUInt8 := by
        apply UInt8.toNat_inj.mp; rfl
      simp [Rs.utf8, bytes, byte, hv]
  have e2 : String.fromUTF8? (l.utf8Encode) = some (String.ofList l) := by
    rw [← String.toByteArray_ofList]
    unfold String.fromUTF8?
    rw [dif_pos (String.ofList l).isValidUTF8]
    rfl
  unfold Rs.fromUtf8
  rw [e l h, e2]

theorem getO_bytes (l : List Char) (k : ℕ) : Rs.getO (bytes l) (k : Int) = l[k]?.map byte := by
  simp [Rs.getO, bytes]

/-- A digit at position `i`: what the scanning loops of `strtod` test. -/
def digitAt (t : Array Int) (i : Int) : Prop :=
  ((Option.map (fun x => Rs.isDigit x) (Rs.getO t i)).getD false) = true

instance (t : Array Int) (i : Int) : Decidable (digitAt t i) := by unfold digitAt; infer_instance

/-- The digit loop from the start of a run of digits stops right after it. -/
theorem digit_loop (pre ds rest : List Char) (hd : Digits ds) (hr : ∀ c, rest.head? = some c → Rs.isDigit (byte c) = false)
    (hl : ds.length < Rs.loopFuel) (f : ℕ → Int → Id (ForInStep Int))
    (hf : ∀ k i, f k i = if digitAt (bytes (pre ++ ds ++ rest)) i then pure (.yield (i + 1)) else pure (.done i)) :
    (forIn (List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1)) (pre.length : Int) f : Id Int)
      = pure ((pre.length + ds.length : ℕ) : Int) := by
  rw [scan (digitAt (bytes (pre ++ ds ++ rest))) f hf _ ds.length]
  · push_cast; rfl
  · intro k hk
    unfold digitAt
    rw [← Nat.cast_add, getO_bytes, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
    exact hd _ (List.getElem_mem hk)
  · unfold digitAt
    rw [← Nat.cast_add, getO_bytes, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_right (le_refl _), Nat.sub_self, ← List.head?_eq_getElem?]
    cases h : rest.head? with
    | none => simp
    | some c => simp [hr c h]
  · rw [List.length_range']; omega

private theorem ofSci_neg (m e : ℕ) : (OfScientific.ofScientific m true e : ℝ) = m / 10 ^ e := by
  show ((Rat.ofScientific m true e : ℚ) : ℝ) = _
  rw [Rat.ofScientific_true_def, Rat.mkRat_eq_div]
  push_cast; ring

private theorem digit_ne {c : Char} (h : Rs.isDigit (byte c) = true) : c ≠ '+' ∧ c ≠ '-' ∧ c ≠ '.' := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert h <;> decide

private theorem digits_of (l : List Char) (h : Digits l) (hne : l ≠ []) : Rs.digits l = some (val l) := by
  unfold Rs.digits val
  rw [if_neg]
  rw [Bool.or_eq_true, not_or]
  refine ⟨by simpa using hne, ?_⟩
  have : l.all (fun c => Rs.isDigit (Rs.cp c)) = true := List.all_eq_true.mpr h
  simp [this]

private theorem lower_head (c : Char) (t : List Char) (h : Rs.isDigit (byte c) = true) :
    Rs.lower (String.ofList (c :: t)) ≠ "inf" ∧ Rs.lower (String.ofList (c :: t)) ≠ "infinity"
      ∧ Rs.lower (String.ofList (c :: t)) ≠ "nan" := by
  have hc := digit_range h
  have hl : Rs.lowerC c = c := by
    unfold Rs.lowerC Rs.isUpper Rs.cp
    rw [if_neg]; rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
  have key : ∀ (w : String), (∀ d, w.toList.head? = some d → ¬ d.toNat ≤ 57) → Rs.lower (String.ofList (c :: t)) ≠ w := by
    intro w hw e
    have := congrArg (fun s : String => s.toList.head?) e
    simp only [Rs.lower, String.toList_ofList, List.map_cons, List.head?_cons, hl] at this
    exact hw c this.symm hc.2
  refine ⟨key _ ?_, key _ ?_, key _ ?_⟩ <;> intro d hd <;> simp at hd <;> subst hd <;> decide

/-- A run of digits, with or without a point and more digits, parses as the decimal it writes. -/
theorem parseF_decimal (ds fs : List Char) (hd : Digits ds) (hf : Digits fs) (hne : ds ≠ []) (point : Bool)
    (hp : point = false → fs = []) (hl : fs.length ≤ 5000) :
    (Rs.parseF (String.ofList (ds ++ (if point then '.' :: fs else []))) : Except Unit ℝ)
      = .ok ((val (ds ++ fs) : ℝ) / 10 ^ fs.length) := by
  obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc := hd c (by simp)
  have hn := digit_ne hc
  have hw := lower_head c (t ++ (if point then '.' :: fs else [])) hc
  have htake : ∀ (l r : List Char), Digits l → (∀ d, r.head? = some d → Rs.isDigit (Rs.cp d) = false) →
      (l ++ r).takeWhile (fun c => Rs.isDigit (Rs.cp c)) = l ∧ (l ++ r).dropWhile (fun c => Rs.isDigit (Rs.cp c)) = r := by
    intro l r hl hr
    have h1 : ∀ a ∈ l, Rs.isDigit (Rs.cp a) = true := hl
    rw [List.takeWhile_append_of_pos h1, List.dropWhile_append_of_pos h1]
    cases r with
    | nil => simp
    | cons d u =>
      have := hr d rfl
      simp [this]
  have hpt : ∀ d, (if point then '.' :: fs else []).head? = some d → Rs.isDigit (Rs.cp d) = false := by
    intro d h
    cases point
    · simp at h
    · simp at h; subst h; decide
  obtain ⟨t1, t2⟩ := htake (c :: t) _ hd hpt
  have hm : (Rs.digits ((c :: t) ++ fs)).getD 0 = val ((c :: t) ++ fs) := by
    rw [digits_of _ (fun x hx => (List.mem_append.mp hx).elim (hd x) (hf x)) (by simp)]; rfl
  rw [List.cons_append] at t1 t2 ⊢
  unfold Rs.parseF
  rw [String.toList_ofList]
  split
  rename_i neg body heq
  have hsplit : neg = false ∧ body = c :: (t ++ (if point then '.' :: fs else [])) := by
    split at heq
    · next h => exact absurd (List.cons.inj h).1 hn.2.1
    · next h => exact absurd (List.cons.inj h).1 hn.1
    · cases heq; exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hsplit
  have hfr := htake fs [] hf (by simp)
  simp only [List.append_nil] at hfr
  have key : ∀ x : Except Unit ℝ, x = (if val (c :: t ++ fs) = 0 then .ok (OfScientific.ofScientific 0 true 0 : ℝ)
      else if (0 : Int) - fs.length < -5000 then .ok (OfScientific.ofScientific 0 true 0 : ℝ)
      else if 5000 < (0 : Int) - fs.length then .ok Num.infinity
      else .ok (OfScientific.ofScientific (val (c :: t ++ fs)) (decide ((0 : Int) - fs.length < 0))
        ((0 : Int) - fs.length).natAbs : ℝ)) → x = .ok ((val (c :: t ++ fs) : ℝ) / 10 ^ fs.length) := by
    rintro x rfl
    by_cases h0 : val (c :: t ++ fs) = 0
    · rw [if_pos h0, h0]
      exact congrArg _ ((ofSci_neg 0 0).trans (by simp))
    · rw [if_neg h0, if_neg (by omega), if_neg (by omega)]
      refine congrArg _ ?_
      cases fs with
      | nil =>
        show ((Rat.ofScientific _ false 0 : ℚ) : ℝ) = _
        simp [Rat.ofScientific_false_def]
      | cons a u =>
        have : (decide ((0 : Int) - ((a :: u).length : Int) < 0)) = true := by simp; omega
        rw [this]
        have e : ((0 : Int) - ((a :: u).length : Int)).natAbs = (a :: u).length := by omega
        rw [e]
        exact ofSci_neg _ _
  apply key
  cases point
  · obtain rfl := hp rfl
    simp only [Bool.false_eq_true, if_false, List.append_nil] at hw t1 t2 ⊢
    rw [if_neg (by rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq, not_or]; exact ⟨hw.1, hw.2.1⟩),
      if_neg (by rw [beq_iff_eq]; exact hw.2.2)]
    rw [t1, t2]
    simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, if_false, List.append_nil, List.isEmpty_nil, hm,
      beq_iff_eq, List.length_nil]
    simp only [List.append_nil] at hm ⊢
    rw [hm]
  · simp only [if_true] at hw t1 t2 ⊢
    rw [if_neg (by rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq, not_or]; exact ⟨hw.1, hw.2.1⟩),
      if_neg (by rw [beq_iff_eq]; exact hw.2.2)]
    rw [t1, t2]
    simp only [hfr.1, hfr.2, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, if_false, hm, beq_iff_eq]

/-- `strtod` on `ddd` or `ddd.ddd`, followed by anything that cannot continue it, gives the decimal written
and the bytes it takes. -/
theorem strtod_decimal (ds fs rest : List Char) (hd : Digits ds) (hf : Digits fs) (hne : ds ≠ []) (point : Bool)
    (hp : point = false → fs = []) (hl : ds.length < Rs.loopFuel) (hl2 : fs.length ≤ 5000)
    (hr : ∀ c, rest.head? = some c → Rs.isDigit (byte c) = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E') :
    Gen.dms.strtod (α := ℝ) (bytes (ds ++ (if point then '.' :: fs else []) ++ rest))
      = ((val (ds ++ fs) : ℝ) / 10 ^ fs.length, (((ds ++ (if point then '.' :: fs else [])).length : ℕ) : Int)) := by
  have hfl : fs.length < Rs.loopFuel := by unfold Rs.loopFuel; omega
  obtain ⟨c, t, hct⟩ := List.exists_cons_of_ne_nil hne
  have hc := hd c (by simp [hct])
  have hcr := digit_range hc
  set num := ds ++ (if point then '.' :: fs else []) with hnum
  have h0 : Rs.getO (bytes (num ++ rest)) 0 = some (byte c) := by
    have := getO_bytes (num ++ rest) 0
    rw [Nat.cast_zero] at this
    rw [this, hnum, hct]; rfl
  have hws : (forIn (List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1)) (0 : Int) (fun _ i =>
      if ¬(Option.map (fun x__ => Rs.isAsciiWs x__) (Rs.getO (bytes (num ++ rest)) i)).getD false = true then
        pure (ForInStep.done i) else pure (ForInStep.yield (i + 1))) : Id Int) = pure 0 := by
    have hw : Rs.isAsciiWs (byte c) = false := by
      unfold Rs.isAsciiWs byte
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
    rw [scan (fun i => (Option.map (fun x__ => Rs.isAsciiWs x__) (Rs.getO (bytes (num ++ rest)) i)).getD false = true)
      _ (fun _ i => by split_ifs <;> rfl) _ 0]
    · simp
    · omega
    · simp [h0, hw]
    · rw [List.length_range']; unfold Rs.loopFuel; omega
  have hloop1 : (forIn (List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1)) (0 : Int) (fun _ i =>
      if ¬(Option.map (fun x__ => Rs.isDigit x__) (Rs.getO (bytes (num ++ rest)) i)).getD false = true then
        pure (ForInStep.done i) else pure (ForInStep.yield (i + 1))) : Id Int) = pure (ds.length : Int) := by
    have hstop : ∀ d, ((if point then '.' :: fs else []) ++ rest).head? = some d → Rs.isDigit (byte d) = false := by
      intro d h
      cases point
      · exact (hr d (by simpa using h)).1
      · simp at h; subst h; decide
    have := digit_loop [] ds ((if point then '.' :: fs else []) ++ rest) hd hstop hl
      (fun _ i => if ¬(Option.map (fun x__ => Rs.isDigit x__) (Rs.getO (bytes (num ++ rest)) i)).getD false = true then
        pure (ForInStep.done i) else pure (ForInStep.yield (i + 1)))
      (fun _ i => by
        unfold digitAt
        rw [ite_not]
        simp only [hnum, List.nil_append, List.append_assoc])
    simpa using this
  have hds : ds.length ≠ 0 := by simp [hne]
  have hexp : ∀ k : ℕ, k = num.length →
      Rs.getO (bytes (num ++ rest)) (k : Int) ≠ some 101 ∧ Rs.getO (bytes (num ++ rest)) (k : Int) ≠ some 69 := by
    intro k hk
    rw [getO_bytes, hk, List.getElem?_append_right (le_refl _), Nat.sub_self, ← List.head?_eq_getElem?]
    have ne : ∀ (d a : Char), byte d = byte a → d = a := fun d a h =>
      Char.toNat_inj.mp (by unfold byte at h; exact_mod_cast h)
    cases h : rest.head? with
    | none => simp
    | some d =>
      obtain ⟨_, _, he, hE⟩ := hr d h
      exact ⟨fun x => he (ne d 'e' (Option.some.inj x)), fun x => hE (ne d 'E' (Option.some.inj x))⟩
  have hvalue : (((Rs.fromUtf8 (Rs.slice (bytes (num ++ rest)) 0 (num.length : Int))).toOption.bind fun s =>
      (Rs.parseF s : Except Unit ℝ).toOption).getD 0.0) = (val (ds ++ fs) : ℝ) / 10 ^ fs.length := by
    have hslice : Rs.slice (bytes (num ++ rest)) 0 (num.length : Int) = bytes num := by
      apply Array.toList_inj.mp
      simp [Rs.slice, bytes, List.extract_eq_take_drop]
    have hascii : ∀ x ∈ num, x.toNat < 128 := by
      intro x hx
      rcases List.mem_append.mp (hnum ▸ hx) with h | h
      · have := digit_range (hd x h); omega
      · cases point
        · simp at h
        · rcases List.mem_cons.mp h with rfl | h
          · decide
          · have := digit_range (hf x h); omega
    rw [hslice, fromUtf8_ascii num hascii]
    simp only [Except.toOption, Option.bind_some]
    rw [hnum, parseF_decimal ds fs hd hf hne point hp hl2]
    rfl
  unfold Gen.dms.strtod
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [hws]
  simp only [pure_bind]
  rw [if_neg (by
    rw [h0]; intro h
    split at h
    · next e => unfold byte at e; simp only [Option.some.injEq] at e; omega
    · next e => unfold byte at e; simp only [Option.some.injEq] at e; omega
    · exact Bool.false_ne_true h)]
  rw [hloop1]
  simp only [pure_bind]
  have hdot : Rs.getO (bytes (num ++ rest)) (ds.length : Int) = some 46 ↔ point = true := by
    rw [getO_bytes, hnum, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
      ← List.head?_eq_getElem?]
    cases point
    · simp only [Bool.false_eq_true, if_false, List.nil_append, iff_false]
      intro h
      obtain ⟨d, hd1, hd2⟩ := Option.map_eq_some_iff.mp h
      refine (hr d hd1).2.1 (Char.toNat_inj.mp ?_)
      unfold byte at hd2; show d.toNat = 46; omega
    · simp [byte]
  cases point
  · obtain rfl := hp rfl
    have hn : num.length = ds.length := by simp [hnum]
    rw [if_neg (by rw [hdot]; simp), if_neg (by omega)]
    rw [if_neg (by
      intro h
      split at h
      · next e => exact (hexp _ hn.symm).1 e
      · next e => exact (hexp _ hn.symm).2 e
      · exact Bool.false_ne_true h)]
    rw [← hn, hvalue]; rfl
  · have hn : num.length = ds.length + 1 + fs.length := by simp [hnum]; omega
    have hstop : ∀ d, rest.head? = some d → Rs.isDigit (byte d) = false := fun d h => (hr d h).1
    have hloop2 := digit_loop (ds ++ ['.']) fs rest hf hstop hfl
      (fun _ i => if ¬(Option.map (fun x__ => Rs.isDigit x__) (Rs.getO (bytes (num ++ rest)) i)).getD false = true then
        pure (ForInStep.done i) else pure (ForInStep.yield (i + 1)))
      (fun _ i => by
        unfold digitAt
        rw [ite_not]
        simp [hnum])
    have e1 : ((ds ++ ['.']).length : Int) = (ds.length : Int) + 1 := by simp
    rw [e1] at hloop2
    rw [if_pos (by rw [hdot]), hloop2]
    simp only [pure_bind]
    have e2 : (((ds ++ ['.']).length + fs.length : ℕ) : Int) = (num.length : Int) := by simp [hn]
    rw [e2, if_neg (by rw [hn]; push_cast; omega), if_neg (by
      intro h
      split at h
      · next e => exact (hexp _ rfl).1 e
      · next e => exact (hexp _ rfl).2 e
      · exact Bool.false_ne_true h)]
    rw [hvalue]; rfl

end ProjModel.TextE2N

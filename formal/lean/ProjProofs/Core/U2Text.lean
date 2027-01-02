import ProjProofs.Reals
import ProjModel.Gen.bin.cs2cs

/-! # cs2cs: the texts of numbers: zeros, widths -/

namespace ProjModel.U2Text

open ProjModel Gen.bin.cs2cs

variable {α : Type} [Num α]

/-- A `while` that ends before the rounds of the model run out gives what its step leaves unchanged. -/
theorem u2_text_while {σ : Type} (I : σ → Prop) (μ : σ → ℕ) (g : σ → σ) (f : ℕ → σ → Id (ForInStep σ))
    (h : ∀ a s, I s → (f a s = pure (.done (g s))) ∨
      ∃ s', f a s = pure (.yield s') ∧ g s = g s' ∧ μ s' < μ s ∧ I s') (n : ℕ) (s : σ) (hs : I s) (hn : μ s < n) :
    (forIn [0:n] s f : Id σ) = pure (g s) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hl : μ s < (List.range' 0 (Std.Legacy.Range.size [0:n])).length := by
    rw [List.length_range']; simpa [Std.Legacy.Range.size] using hn
  revert hl
  generalize List.range' 0 (Std.Legacy.Range.size [0:n]) = l
  intro hl
  clear hn
  induction l generalizing s with
  | nil => simp at hl
  | cons a l ih =>
    rw [List.forIn_cons]
    rcases h a s hs with e | ⟨s', e, e2, e3, e4⟩
    · rw [e]; rfl
    · rw [e, e2]
      exact ih s' e4 (by simp only [List.length_cons] at hl; omega)

/-! ## The zeros at the end of a fraction -/

/-- The text is ASCII: one byte a character. -/
def u2_Ascii (l : List Char) : Prop := ∀ c ∈ l, c.toNat < 128

private theorem u2_size {c : Char} (h : c.toNat < 128) : c.utf8Size = 1 := by
  have hv : c.val.toNat = c.toNat := rfl
  unfold Char.utf8Size
  rw [ite_eq_left]
  rw [UInt32.le_iff_toNat_le, hv]; simp; omega

theorem u2_bytes (l : List Char) (h : u2_Ascii l) : Rs.bytes (String.ofList l) = (l.map fun c => (c.toNat : Int)).toArray := by
  have e : (l.utf8Encode).data.toList.map (fun b => (b.toNat : Int)) = l.map fun c => (c.toNat : Int) := by
    induction l with
    | nil => rfl
    | cons c r ih =>
      have hc := h c (by simp)
      rw [List.utf8Encode_cons, List.utf8Encode_singleton, String.utf8EncodeChar_eq_singleton (u2_size hc)]
      have hv : c.val.toUInt8.toNat = c.toNat := by
        have : c.val.toNat = c.toNat := rfl
        rw [UInt32.toNat_toUInt8, this]; omega
      simp [ih fun d hd => h d (by simp [hd])]
      exact_mod_cast hv
  apply Array.toList_inj.mp
  rw [← e]
  unfold Rs.bytes
  rw [Array.toList_map]
  rfl

private theorem u2_take (l : List Char) (h : u2_Ascii l) : ∀ n, n ≤ l.length → Rs.takeBytes l n = some (l.take n) := by
  induction l with
  | nil => intro n hn; obtain rfl : n = 0 := by simpa using hn
           rfl
  | cons c r ih =>
    intro n hn
    cases n with
    | zero => rfl
    | succ n =>
      have := u2_size (h c (by simp))
      unfold Rs.takeBytes
      rw [this, ite_eq_left (by omega)]
      change Option.map (c :: ·) (Rs.takeBytes r n) = _
      rw [ih (fun d hd => h d (by simp [hd])) n (by simpa using hn)]; rfl

theorem u2_slice (l : List Char) (h : u2_Ascii l) (n : ℕ) (hn : n ≤ l.length) :
    Rs.sliceStr (String.ofList l) 0 n = String.ofList (l.take n) := by
  unfold Rs.sliceStr Rs.getStr
  rw [ite_eq_right (by simp)]
  rw [String.toList_ofList, Int.toNat_natCast, u2_take l h n hn]
  cases l <;> rfl

private theorem u2_find (w f : List Char) (hw : '.' ∉ w) : ∀ k, Rs.locate (Rs.pChar '.') (w ++ '.' :: f) k = some (k + w.length, 1) := by
  induction w with
  | nil => intro k; rfl
  | cons c w ih =>
    intro k
    have hc : c ≠ '.' := fun e => hw (by simp [e])
    rw [List.cons_append]
    have e : ∀ t, Rs.locate (Rs.pChar '.') (c :: t) k = Rs.locate (Rs.pChar '.') t (k + 1) := by
      intro t
      conv_lhs => unfold Rs.locate
      simp [Rs.pChar, Rs.pFn, hc]
    rw [e, ih (fun e => hw (by simp [e])) (k + 1), List.length_cons]; congr 2; omega

private theorem u2_find_none (w : List Char) (hw : '.' ∉ w) : ∀ k, Rs.locate (Rs.pChar '.') w k = none := by
  induction w with
  | nil => intro k; rfl
  | cons c w ih =>
    intro k
    have hc : c ≠ '.' := fun e => hw (by simp [e])
    have e : Rs.locate (Rs.pChar '.') (c :: w) k = Rs.locate (Rs.pChar '.') w (k + 1) := by
      conv_lhs => unfold Rs.locate
      simp [Rs.pChar, Rs.pFn, hc]
    rw [e, ih (fun e => hw (by simp [e])) (k + 1)]

theorem u2_strip_no_fraction (text : String) (h : '.' ∉ text.toList) : strip_fraction_zeros (α := α) text = text := by
  unfold strip_fraction_zeros Rs.find
  rw [u2_find_none _ h]; rfl

theorem u2_strip_fraction_zeros (w f : List Char) (hw : '.' ∉ w) (ha : u2_Ascii (w ++ '.' :: f))
    (hl : (w ++ '.' :: f).length < Rs.loopFuel) :
    strip_fraction_zeros (α := α) (String.ofList (w ++ '.' :: f)) =
      String.ofList (w ++ if f.rdropWhile (· = '0') = [] then [] else '.' :: f.rdropWhile (· = '0')) := by
  have hbw : Rs.bytesOf w = w.length := by
    have : ∀ l : List Char, u2_Ascii l → Rs.bytesOf l = l.length := by
      intro l hl
      induction l with
      | nil => rfl
      | cons c r ih =>
        have := ih fun d hd => hl d (by simp [hd])
        unfold Rs.bytesOf at this ⊢
        simp only [List.map_cons, List.sum_cons, List.length_cons, this, u2_size (hl c (by simp))]; omega
    exact this w fun c hc => ha c (by simp [hc])
  have hsize : (Rs.bytes (String.ofList (w ++ '.' :: f))).size = w.length + 1 + f.length := by
    rw [u2_bytes _ ha]; simp; omega
  unfold strip_fraction_zeros Rs.find
  rw [String.toList_ofList, u2_find w f hw]
  simp only [Id.run, Option.map_some, Nat.zero_add, List.take_left, hbw]
  have hloop : ∀ g : ℕ → Int → Id (ForInStep Int), (∀ a i, g a i =
      if ¬ (i > (w.length : Int) + 1 ∧ Rs.idx (Rs.bytes (String.ofList (w ++ '.' :: f))) (i - 1) = 48) then pure (.done i)
        else pure (.yield (i - 1))) →
      (forIn [0:Rs.loopFuel] (Int.ofNat (Rs.bytes (String.ofList (w ++ '.' :: f))).size) g : Id Int) =
        pure ((w.length : Int) + 1 + (f.rdropWhile (· = '0')).length) := by
    intro g hg
    have := u2_text_while (fun i => (w.length : Int) + 1 ≤ i ∧ i ≤ w.length + 1 + f.length) (fun i => i.toNat - (w.length + 1))
      (fun i => (w.length : Int) + 1 + ((f.take (i.toNat - (w.length + 1))).rdropWhile (· = '0')).length) g ?_ Rs.loopFuel
      (Int.ofNat (Rs.bytes (String.ofList (w ++ '.' :: f))).size) (by rw [hsize]; simp)
      (by rw [hsize]; simp at hl ⊢; omega)
    · rw [this, hsize]
      have e : (Int.ofNat (w.length + 1 + f.length)).toNat - (w.length + 1) = f.length := by simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]; omega
      simp only [e, List.take_length]
    · rintro a i ⟨h1, h2⟩
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = w.length + 1 + m := ⟨(i - (w.length + 1)).toNat, by omega⟩
      have hm : m ≤ f.length := by omega
      have em : ((w.length : Int) + 1 + m).toNat - (w.length + 1) = m := by omega
      rw [hg]
      cases m with
      | zero =>
        left
        rw [ite_eq_left (by simp)]
        simp only [em, List.take_zero]; simp
      | succ m =>
        have hf : m < f.length := by omega
        have ei : ((w.length : Int) + 1 + ((m + 1 : ℕ) : Int) - 1) = ((w.length + 1 + m : ℕ) : Int) := by push_cast; ring
        have hidx : Rs.idx (Rs.bytes (String.ofList (w ++ '.' :: f))) ((w.length + 1 + m : ℕ) : Int) = (f[m].toNat : Int) := by
          rw [u2_bytes _ ha]
          have : (w ++ '.' :: f)[w.length + 1 + m]? = some f[m] := by
            rw [List.getElem?_append_right (by omega), show w.length + 1 + m - w.length = m + 1 by omega]
            simp [hf]
          unfold Rs.idx
          rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, Int.toNat_natCast, this]; rfl
        have etake : f.take (m + 1) = f.take m ++ [f[m]] := by rw [List.take_succ_eq_append_getElem hf]
        have ez : ((f[m].toNat : Int) = 48) ↔ f[m] = '0' := by
          constructor
          · intro h
            apply Char.toNat_inj.mp
            have : ('0' : Char).toNat = 48 := rfl
            omega
          · intro h; rw [h]; rfl
        simp only [ei, hidx, ez]
        by_cases hz : f[m] = '0'
        · right
          rw [ite_eq_right (by simp [hz])]
          have em' : ((w.length + 1 + m : ℕ) : Int).toNat - (w.length + 1) = m := by omega
          refine ⟨_, rfl, ?_, by simp only [em, em']; omega, by push_cast; omega, by push_cast; omega⟩
          simp only [em, em', etake]
          rw [List.rdropWhile_concat_pos _ _ _ (by simpa using hz)]
        · left
          rw [ite_eq_left (by simp [hz])]
          simp only [em, etake]
          rw [List.rdropWhile_concat_neg _ _ _ (by simpa using hz), ← etake]
          rw [List.length_take, Nat.min_eq_left (by omega)]
  rw [hloop _ (fun _ _ => rfl)]
  have hpre : f.rdropWhile (· = '0') <+: f := List.rdropWhile_prefix _ f
  have hle := hpre.length_le
  have hcut := List.prefix_iff_eq_take.mp hpre
  generalize f.rdropWhile (· = '0') = r at hle hcut ⊢
  simp only [pure_bind]
  cases r with
  | nil =>
    rw [ite_eq_left (by simp), ite_eq_left rfl]
    have := u2_slice (w ++ '.' :: f) ha w.length (by simp)
    rw [List.take_left] at this
    rw [List.append_nil]; exact this
  | cons c r =>
    rw [ite_eq_right (by simp; omega), ite_eq_right (by simp)]
    have := u2_slice (w ++ '.' :: f) ha (w.length + 1 + (c :: r).length) (by simp at hle ⊢; omega)
    rw [show w.length + 1 + (c :: r).length = w.length + (1 + (c :: r).length) by omega, List.take_length_add_append,
      Nat.add_comm 1, List.take_succ_cons, ← hcut] at this
    rw [← this]
    change Rs.sliceStr _ 0 _ = _
    congr 1; push_cast; ring

/-! ## Widths -/

private theorem u2_slen (l : List Char) (h : u2_Ascii l) : Rs.slen (String.ofList l) = l.length := by
  have : (Rs.bytes (String.ofList l)).size = l.length := by rw [u2_bytes l h]; simp
  unfold Rs.slen
  rw [← this]
  simp [Rs.bytes, String.utf8ByteSize]

/-- `n` zeros after the sign of a number, or before a number without a sign. -/
def u2_zeros (n : ℕ) : List Char → List Char
  | '-' :: t => '-' :: (List.replicate n '0' ++ t)
  | '+' :: t => '+' :: (List.replicate n '0' ++ t)
  | t => List.replicate n '0' ++ t

theorem u2_pad_number (body : List Char) (fmt : NumFmt) (h : u2_Ascii body) :
    let missing := (fmt.width.getD 0).toNat - body.length
    (pad_number (α := α) (String.ofList body) fmt).toList =
        (if fmt.zero_pad = true then u2_zeros missing body else List.replicate missing ' ' ++ body) ∧
      (pad_number (α := α) (String.ofList body) fmt).length = max body.length (fmt.width.getD 0).toNat := by
  intro missing
  have main : (pad_number (α := α) (String.ofList body) fmt).toList =
        (if fmt.zero_pad = true then u2_zeros missing body else List.replicate missing ' ' ++ body) := by
    have same : missing = 0 → body = (if fmt.zero_pad = true then u2_zeros missing body else List.replicate missing ' ' ++ body) := by
      intro e
      rw [e]
      split_ifs
      · unfold u2_zeros; split <;> rfl
      · rfl
    unfold pad_number
    rw [u2_slen body h]
    cases hw : fmt.width with
    | none =>
      refine Eq.trans ?_ (same (by simp [missing, hw]))
      exact String.toList_ofList
    | some w =>
      by_cases h0 : w > 0
      swap
      · refine Eq.trans ?_ (same (by simp only [missing, hw, Option.getD_some]; omega))
        have e : Option.filter (fun width => decide (width > 0)) (some w) = none := by simp [Option.filter, h0]
        rw [e]
        exact String.toList_ofList
      simp only [Id.run, Option.filter, h0, decide_true, ite_true, ge_iff_le]
      by_cases h1 : w ≤ body.length
      · refine Eq.trans ?_ (same (by simp only [missing, hw, Option.getD_some]; omega))
        rw [ite_eq_left h1]
        change (String.ofList body).toList = body
        rw [String.toList_ofList]
      rw [ite_eq_right h1]
      have em : missing = w.toNat - body.length := by simp [missing, hw]
      cases hz : fmt.zero_pad with
      | false =>
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true, ite_false]
        change (Rs.padLeft _ _ _).toList = _
        simp [Rs.padLeft, em]
      | true =>
        simp only [not_true_eq_false, ite_true, ite_false]
        cases body with
        | nil =>
          change (Rs.padLeft _ _ _).toList = _
          simp [Rs.padLeft, em, u2_zeros]
        | cons c t =>
          have ht : u2_Ascii t := fun d hd => h d (by simp [hd])
          have hs : ∀ hc : (#['-', '+'] : Array Char).contains c = true,
              Rs.stripPrefix (String.ofList (c :: t)) (Rs.pAny #['-', '+']) = some (String.ofList t) := by
            intro hc
            unfold Rs.stripPrefix Rs.pAny Rs.pFn
            rw [String.toList_ofList]
            simp only [hc, ite_true]; rfl
          have sign : ∀ hc : (#['-', '+'] : Array Char).contains c = true,
              ((match Rs.stripPrefix (String.ofList (c :: t)) (Rs.pAny #['-', '+']) with
              | some rest => (pure (Rs.sliceStr (String.ofList (c :: t)) 0 (((c :: t).length : Int) - Rs.slen rest) ++
                  Rs.padLeft (w - (c :: t).length).toNat '0' "" ++ rest) : Id String)
              | _ => pure (Rs.padLeft w.toNat '0' (String.ofList (c :: t)))) : Id String).toList =
              c :: (List.replicate missing '0' ++ t) := by
            intro hc
            rw [hs hc]
            simp only
            rw [u2_slen t ht]
            have e1 : (((c :: t).length : Int) - t.length) = ((1 : ℕ) : Int) := by simp
            rw [e1, u2_slice (c :: t) h 1 (by simp)]
            change (String.ofList [c] ++ Rs.padLeft _ _ _ ++ String.ofList t).toList = _
            have e2 : (w - ((c :: t).length : Int)).toNat = missing := by rw [em]; omega
            rw [e2]
            simp [Rs.padLeft]
          by_cases c1 : c = '-'
          · subst c1; exact sign (by simp)
          · by_cases c2 : c = '+'
            · subst c2; exact sign (by simp)
            · have hn : Rs.stripPrefix (String.ofList (c :: t)) (Rs.pAny #['-', '+']) = none := by
                unfold Rs.stripPrefix Rs.pAny Rs.pFn
                rw [String.toList_ofList]
                simp [c1, c2]
              rw [hn]
              change (Rs.padLeft _ _ _).toList = _
              unfold u2_zeros
              split
              · rename_i h; exact absurd (List.cons.inj h).1 c1
              · rename_i h; exact absurd (List.cons.inj h).1 c2
              · simp [Rs.padLeft, em, Nat.add_comm]
  refine ⟨main, ?_⟩
  rw [← String.length_toList, main]
  split_ifs
  · unfold u2_zeros; split <;> simp [missing] <;> omega
  · simp [missing]; omega

end ProjModel.U2Text

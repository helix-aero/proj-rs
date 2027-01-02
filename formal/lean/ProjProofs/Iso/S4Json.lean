import ProjProofs.Reals
import ProjModel.Gen.iso19111.json.s02

/-! # Small functions of `src/iso19111/json.rs`: which texts are taken for a WKT or a PROJ string, numbers, codes, errors -/

namespace ProjModel.S4Json

open ProjModel Gen.iso19111 Gen.iso19111.json Gen.iso19111.model

variable {α : Type} [Num α]

private theorem s4_starts (s q : String) : Rs.startsWith s (Rs.pStr q) = true ↔ q.toList <+: s.toList := by
  unfold Rs.startsWith Rs.pStr
  rw [← List.isPrefixOf_iff_prefix]
  split <;> simp_all

private theorem s4_locate (q s : List Char) (k : Nat) :
    (Rs.locate (fun s => if q.isPrefixOf s then some q.length else none) s k).isSome = true ↔ q <:+: s := by
  induction s generalizing k with
  | nil =>
    unfold Rs.locate
    by_cases c : q.isPrefixOf ([] : List Char) = true
    · have := List.isPrefixOf_iff_prefix.1 c
      simp only [c, ite_true, Option.isSome_some, true_iff]; exact this.isInfix
    · have : ¬ q <+: [] := fun h => c (List.isPrefixOf_iff_prefix.2 h)
      simp only [c, Bool.false_eq_true, ite_false, Option.isSome_none, false_iff]
      intro h; exact this (by simpa using h)
  | cons a t ih =>
    unfold Rs.locate
    by_cases c : q.isPrefixOf (a :: t) = true
    · simp only [c, ite_true, Option.isSome_some, true_iff]
      exact (List.isPrefixOf_iff_prefix.1 c).isInfix
    · have : ¬ q <+: a :: t := fun h => c (List.isPrefixOf_iff_prefix.2 h)
      simp only [c, Bool.false_eq_true, ite_false]
      rw [ih, List.infix_cons_iff]
      exact ⟨.inr, fun h => h.resolve_left this⟩

private theorem s4_contains (s q : String) : Rs.contains s (Rs.pStr q) = true ↔ q.toList <:+: s.toList :=
  s4_locate q.toList s.toList 0

private theorem s4_strip_plus (s q : String) :
    Rs.startsWith ((Rs.stripPrefix s (Rs.pChar '+')).getD s) (Rs.pStr q) = true ↔
      (q.toList <+: s.toList ∧ s.toList.head? ≠ some '+') ∨ '+' :: q.toList <+: s.toList := by
  rw [s4_starts]
  unfold Rs.stripPrefix Rs.pChar Rs.pFn
  rcases e : s.toList with _ | ⟨c, r⟩
  · simp [e]
  · by_cases h : c = '+'
    · subst h; simp [List.cons_prefix_cons]
    · simp [h, e, List.cons_prefix_cons, Ne.symm h]

/-- A step of a PROJ string: exactly when a word is `proj=` or `+proj=` and what follows. -/
theorem s4_has_proj_step (t : String) : has_proj_step (α := α) t = true ↔
    ∃ w ∈ Rs.words t, "proj=".toList <+: w.toList ∨ "+proj=".toList <+: w.toList := by
  unfold has_proj_step
  rw [Array.any_eq_true']
  refine exists_congr fun w => and_congr_right fun _ => ?_
  rw [s4_strip_plus]
  refine or_congr ⟨And.left, fun h => ⟨h, ?_⟩⟩ Iff.rfl
  obtain ⟨r, hr⟩ := h
  rw [← hr]; simp

/-- What goes to the PROJ string parser: exactly the texts that open with `proj=`, `init=` or `title=`, with one `+` or none
before it, and those that hold `proj=` or `init=` after a space, with one `+` or none between. -/
theorem s4_is_proj_string_text (t : String) : is_proj_string_text (α := α) t = true ↔
    (∃ k ∈ ["proj=", "init=", "title=", "+proj=", "+init=", "+title="], k.toList <+: t.toList) ∨
      ∃ k ∈ [" +proj=", " proj=", " +init=", " init="], k.toList <:+: t.toList := by
  have key : ∀ k : String, k.toList.head? ≠ some '+' → k.toList ≠ [] →
      (Rs.startsWith ((Rs.stripPrefix t (Rs.pChar '+')).getD t) (Rs.pStr k) = true ↔
        k.toList <+: t.toList ∨ '+' :: k.toList <+: t.toList) := by
    intro k h h0
    rw [s4_strip_plus]
    refine or_congr ⟨And.left, fun p => ⟨p, ?_⟩⟩ Iff.rfl
    obtain ⟨r, hr⟩ := p
    rw [← hr, List.head?_append_of_ne_nil _ h0]; exact h
  unfold is_proj_string_text
  dsimp only
  simp only [Bool.or_eq_true, s4_contains]
  rw [key "proj=" (by decide) (by decide), key "init=" (by decide) (by decide), key "title=" (by decide) (by decide)]
  have e1 : '+' :: "proj=".toList = "+proj=".toList := by decide
  have e2 : '+' :: "init=".toList = "+init=".toList := by decide
  have e3 : '+' :: "title=".toList = "+title=".toList := by decide
  rw [e1, e2, e3]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  generalize ("proj=".toList <+: t.toList) = a1
  generalize ("+proj=".toList <+: t.toList) = a2
  generalize ("init=".toList <+: t.toList) = a3
  generalize ("+init=".toList <+: t.toList) = a4
  generalize ("title=".toList <+: t.toList) = a5
  generalize ("+title=".toList <+: t.toList) = a6
  generalize (" +proj=".toList <:+: t.toList) = b1
  generalize (" proj=".toList <:+: t.toList) = b2
  generalize (" +init=".toList <:+: t.toList) = b3
  generalize (" init=".toList <:+: t.toList) = b4
  tauto

/-- Over the reals: a whole number is written with no decimal, any other one with up to 15 digits. -/
theorem s4_format_json_number (x : ℝ) :
    ((∃ n : ℤ, x = n) → format_json_number (α := ℝ) x = Num.fixed 0 x) ∧
    ((¬ ∃ n : ℤ, x = n) → format_json_number (α := ℝ) x = wkt.format_g (α := ℝ) x 15) := by
  have t : (Num.eq (x - Num.trunc x) (0.0 : ℝ)) ↔ ∃ n : ℤ, x = n := by
    rw [num_eq]
    show x - Real'.trunc x = (0.0 : ℝ) ↔ _
    have z : (0.0 : ℝ) = 0 := by norm_num
    rw [z, sub_eq_zero]
    constructor
    · intro h
      unfold Real'.trunc at h
      split at h
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    · rintro ⟨n, rfl⟩
      unfold Real'.trunc
      split <;> simp
  unfold format_json_number
  constructor
  · intro h; rw [ite_eq_left ⟨rfl, t.2 h⟩]
  · intro h; rw [ite_eq_right fun k => h (t.1 k.2)]

/-- The code of a CRS in the EPSG list: that of its first identifier whose space is EPSG, whatever the case; none exactly
when it has no such identifier. -/
theorem s4_epsg_code_of (c : Crs α) :
    (∀ k, epsg_code_of c = some k ↔ ∃ a i b, (c.identifiers).toList = a ++ i :: b ∧ i.code = k ∧
      Rs.eqIgnoreCase i.code_space "EPSG" = true ∧ ∀ j ∈ a, Rs.eqIgnoreCase j.code_space "EPSG" = false) ∧
    (epsg_code_of c = none ↔ ∀ i ∈ c.identifiers, Rs.eqIgnoreCase i.code_space "EPSG" = false) := by
  unfold epsg_code_of Crs.authority_code Identifier.code'
  constructor
  · intro k
    rw [← Array.find?_toList, Option.map_eq_some_iff]
    simp only [List.find?_eq_some_iff_append]
    constructor
    · rintro ⟨i, ⟨h, a, b, e, n⟩, rfl⟩
      exact ⟨a, i, b, e, rfl, h, fun j hj => by simpa using n j hj⟩
    · rintro ⟨a, i, b, e, rfl, h, n⟩
      exact ⟨i, ⟨h, a, b, e, fun j hj => by simpa using n j hj⟩, rfl⟩
  · rw [Option.map_eq_none_iff, Array.find?_eq_none]
    simp

/-- By definition: the texts of two errors, both of the same kind. -/
theorem s4_json_errors (t : String) :
    invalid (α := α) t = .Invalid t ∧ wms_invalid (α := α) = .Invalid "invalid WMS AUTO CRS definition" := ⟨rfl, rfl⟩

/-- By definition: the format asked for nothing writes on several lines, by two spaces, with the schema 0.7 of PROJ; asked for a
layout, only the layout changes. -/
theorem s4_json_format (l : JsonLines) :
    JsonFormat.default' (α := α) = ⟨.Multi, 2, "https://proj.org/schemas/v0.7/projjson.schema.json"⟩ ∧
    JsonFormat.with_lines (α := α) l = ⟨l, 2, "https://proj.org/schemas/v0.7/projjson.schema.json"⟩ ∧
    (JsonFormat.with_lines (α := α) l = JsonFormat.default' (α := α) ↔ l = .Multi) :=
  ⟨rfl, rfl, fun h => congrArg JsonFormat.lines h, fun h => h ▸ rfl⟩

/-! ## A text that opens as a WKT -/

/-- A letter or a digit of ASCII, or `_`. -/
def s4_word (c : Char) : Prop := Rs.isAlnum (Rs.cp c) = true ∨ c = '_'

private def s4_wordy (n : Int) : Bool := Rs.isAlnum n || decide (n = (95 : Int))

private theorem s4_wordy_iff (n : Int) : s4_wordy n = true ↔
    65 ≤ n ∧ n ≤ 90 ∨ 97 ≤ n ∧ n ≤ 122 ∨ 48 ≤ n ∧ n ≤ 57 ∨ n = 95 := by
  simp [s4_wordy, Rs.isAlnum, Rs.isAlpha, Rs.isDigit, Rs.isUpper, Rs.isLower, or_assoc]

private theorem s4_word_iff (c : Char) : s4_word c ↔ s4_wordy (Rs.cp c) = true := by
  unfold s4_word s4_wordy
  rw [Bool.or_eq_true, decide_eq_true_eq]
  refine or_congr Iff.rfl ?_
  unfold Rs.cp
  constructor
  · rintro rfl; rfl
  · intro h
    apply Char.toNat_inj.1
    exact_mod_cast h

private def s4_enc (l : List Char) : List Int := l.flatMap fun c => (String.utf8EncodeChar c).map fun b => (b.toNat : Int)

private theorem s4_bytes (l : List Char) : (Rs.bytes (String.ofList l)).toList = s4_enc l := by
  have e : (String.ofList l).toUTF8 = l.utf8Encode := String.toByteArray_ofList
  unfold Rs.bytes s4_enc
  rw [e, Array.toList_map]
  simp [List.utf8Encode, List.map_flatMap]

private theorem s4_enc_word (c : Char) (h : s4_word c) :
    (String.utf8EncodeChar c).map (fun b => (b.toNat : Int)) = [Rs.cp c] ∧ c.utf8Size = 1 := by
  have h := (s4_wordy_iff _).1 ((s4_word_iff c).1 h)
  have v : c.val.toNat = c.toNat := rfl
  have b : c.toNat ≤ 127 := by unfold Rs.cp at h; omega
  constructor
  · unfold String.utf8EncodeChar
    simp only [v, b, ite_true, List.map_cons, List.map_nil, Rs.cp]
    simp; omega
  · unfold Char.utf8Size
    rw [ite_eq_left]
    rw [UInt32.le_iff_toNat_le, v]; exact b

private theorem s4_enc_not (c : Char) (h : ¬ s4_word c) :
    ∃ b r, (String.utf8EncodeChar c).map (fun b => (b.toNat : Int)) = b :: r ∧ s4_wordy b = false := by
  have h : ¬ s4_wordy (Rs.cp c) = true := fun k => h ((s4_word_iff c).2 k)
  have v : c.val.toNat = c.toNat := rfl
  have big : ∀ n : Int, 128 ≤ n → s4_wordy n = false := by
    intro n hn
    rw [Bool.eq_false_iff]; intro k; have := (s4_wordy_iff n).1 k; omega
  unfold String.utf8EncodeChar
  simp only [v]
  split_ifs with h1 h2 h3
  · refine ⟨_, _, rfl, ?_⟩
    rw [Bool.eq_false_iff]
    convert h using 2
    simp [Rs.cp]; omega
  all_goals
    refine ⟨_, _, rfl, big _ ?_⟩
    dsimp only
    rw [UInt8.toNat_ofNat']
    omega

private theorem s4_take (k r : List Char) (hk : ∀ c ∈ k, s4_word c) (hr : ∀ c s, r = c :: s → ¬ s4_word c) :
    (s4_enc (k ++ r)).takeWhile s4_wordy = k.map Rs.cp := by
  induction k with
  | nil =>
    cases r with
    | nil => rfl
    | cons c s =>
      obtain ⟨b, t, e, n⟩ := s4_enc_not c (hr c s rfl)
      simp only [s4_enc, List.nil_append, List.flatMap_cons, e, List.cons_append, List.takeWhile_cons, n]
      rfl
  | cons c k ih =>
    have := (s4_enc_word c (hk c (by simp))).1
    have w := (s4_word_iff c).1 (hk c (by simp))
    have ih := ih fun d hd => hk d (by simp [hd])
    unfold s4_enc at ih ⊢
    simp only [List.cons_append, List.flatMap_cons, this, List.nil_append, List.takeWhile_cons, w, ih, ite_true, List.map_cons]

private theorem s4_take_bytes (a b : List Char) : Rs.takeBytes (a ++ b) (Rs.bytesOf a) = some a := by
  induction a with
  | nil => simp [Rs.bytesOf, Rs.takeBytes]
  | cons c r ih =>
    have hc : 0 < c.utf8Size := c.utf8Size_pos
    have hb : Rs.bytesOf (c :: r) = c.utf8Size + Rs.bytesOf r := by simp [Rs.bytesOf]
    obtain ⟨n, hn⟩ : ∃ n, c.utf8Size + Rs.bytesOf r = n + 1 := ⟨c.utf8Size + Rs.bytesOf r - 1, by omega⟩
    rw [hb, hn, List.cons_append, Rs.takeBytes, ← hn, ite_eq_left (by omega), Nat.add_sub_cancel_left, ih]
    · rfl
    · omega

private theorem s4_slen (l : List Char) : Rs.slen (String.ofList l) = Rs.bytesOf l := by
  simp only [Rs.slen, Rs.bytesOf]
  congr 1
  induction l with
  | nil => rfl
  | cons c r ih => rw [List.map_cons, List.sum_cons, ← ih, String.ofList_cons]; simp

private theorem s4_slice_end (a b : List Char) :
    Rs.sliceStr (String.ofList (a ++ b)) (Rs.bytesOf a) (Rs.slen (String.ofList (a ++ b))) = String.ofList b := by
  have h : Rs.bytesOf (a ++ b) = Rs.bytesOf a + Rs.bytesOf b := by simp [Rs.bytesOf]
  have h2 := s4_take_bytes (a ++ b) []
  rw [List.append_nil] at h2
  rw [s4_slen]
  unfold Rs.sliceStr Rs.getStr
  rw [ite_eq_right (by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega)]
  rw [String.toList_ofList, Int.toNat_natCast, Int.toNat_natCast, h2, s4_take_bytes]
  simp

/-- What is taken for a WKT before anything else: exactly the texts that open with a word of ASCII letters, digits and `_`, then
white space or nothing, then `[`. -/
theorem s4_opens_as_wkt (t : String) : opens_as_wkt (α := α) t = true ↔
    ∃ k s r, t.toList = k ++ s ++ '[' :: r ∧ k ≠ [] ∧ (∀ c ∈ k, s4_word c) ∧ ∀ c ∈ s, Rs.isWs c = true := by
  have key : ∀ k r : List Char, t.toList = k ++ r → (∀ c ∈ k, s4_word c) → (∀ c s, r = c :: s → ¬ s4_word c) →
      (opens_as_wkt (α := α) t = true ↔ k ≠ [] ∧ (r.dropWhile Rs.isWs).head? = some '[') := by
    intro k r e hk hr
    have e' : t = String.ofList (k ++ r) := by rw [← e, String.ofList_toList]
    have sz : Rs.bytesOf k = k.length := by
      clear e e' hr
      induction k with
      | nil => rfl
      | cons c k ih =>
        have := (s4_enc_word c (hk c (by simp))).2
        have ih := ih fun d hd => hk d (by simp [hd])
        unfold Rs.bytesOf at ih ⊢
        rw [List.map_cons, List.sum_cons, ih, this, List.length_cons]; omega
    have tk : (Rs.takeWhileA s4_wordy (Rs.bytes t)).size = Rs.bytesOf k := by
      unfold Rs.takeWhileA
      rw [← Array.length_toList, Array.toList_takeWhile, e', s4_bytes, s4_take k r hk hr, List.length_map, sz]
    have u : opens_as_wkt (α := α) t =
        (decide (Int.ofNat (Rs.takeWhileA s4_wordy (Rs.bytes t)).size > (0 : Int)) &&
          Rs.startsWith (Rs.trimStart (Rs.sliceStr t (Int.ofNat (Rs.takeWhileA s4_wordy (Rs.bytes t)).size) (Rs.slen t))) (Rs.pChar '[')) := rfl
    rw [u, tk, Bool.and_eq_true, decide_eq_true_eq]
    have sl := s4_slice_end k r
    rw [← e'] at sl
    rw [show Int.ofNat (Rs.bytesOf k) = (Rs.bytesOf k : Int) from rfl, sl]
    refine and_congr ?_ ?_
    · rw [sz]; cases k <;> simp
    · unfold Rs.startsWith Rs.trimStart Rs.dropWs Rs.pChar Rs.pFn
      rw [String.toList_ofList, String.toList_ofList]
      rcases r.dropWhile Rs.isWs with _ | ⟨c, q⟩
      · simp
      · by_cases h : c = '[' <;> simp [h]
  constructor
  · intro h
    obtain ⟨hk, hd⟩ := (key (t.toList.takeWhile fun c => s4_wordy (Rs.cp c)) (t.toList.dropWhile fun c => s4_wordy (Rs.cp c))
      (List.takeWhile_append_dropWhile).symm (fun c hc => (s4_word_iff c).2 (List.mem_takeWhile_imp (p := fun c => s4_wordy (Rs.cp c)) hc))
      (fun c s e k => by
        have := List.head?_dropWhile_not (fun c => s4_wordy (Rs.cp c)) t.toList
        rw [e] at this
        simp [(s4_word_iff c).1 k] at this)).1 h
    generalize e1 : (t.toList.takeWhile fun c => s4_wordy (Rs.cp c)) = k at *
    generalize e2 : (t.toList.dropWhile fun c => s4_wordy (Rs.cp c)) = r at *
    obtain ⟨q, hq⟩ : ∃ q, r.dropWhile Rs.isWs = '[' :: q := by
      rcases h : r.dropWhile Rs.isWs with _ | ⟨c, q⟩
      · rw [h] at hd; cases hd
      · rw [h] at hd; cases hd; exact ⟨q, rfl⟩
    refine ⟨k, r.takeWhile Rs.isWs, q, ?_, hk, ?_, fun c hc => List.mem_takeWhile_imp hc⟩
    · rw [List.append_assoc, ← hq, List.takeWhile_append_dropWhile, ← e1, ← e2, List.takeWhile_append_dropWhile]
    · intro c hc; rw [← e1] at hc; exact (s4_word_iff c).2 (List.mem_takeWhile_imp (p := fun c => s4_wordy (Rs.cp c)) hc)
  · rintro ⟨k, s, r, e, hk, hw, hs⟩
    refine (key k (s ++ '[' :: r) (by rw [e, List.append_assoc]) hw ?_).2 ⟨hk, ?_⟩
    · intro c q h k
      have k := (s4_wordy_iff _).1 ((s4_word_iff c).1 k)
      cases s with
      | nil => cases h; revert k; decide
      | cons d s =>
        cases h
        have := hs c (by simp)
        simp only [Rs.isWs, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
        unfold Rs.cp at k; omega
    · rw [List.dropWhile_append_of_pos hs]
      rfl

end ProjModel.S4Json

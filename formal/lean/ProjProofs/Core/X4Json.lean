import ProjProofs.LemmasC
import ProjModel.Gen.projsync

/-! # The JSON reader of `projsync`: every text that writes a value is read as this value -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ProjModel.X4Json

open Gen.projsync LotC

variable {α : Type} [Num α]

theorem x4_bytes (s : String) : (Rs.bytes s).toList = s.toList.flatMap fun c => (String.utf8EncodeChar c).map fun b => (b.toNat : Int) := by
  have e : s.toUTF8 = s.toList.utf8Encode := by
    conv_lhs => rw [← String.ofList_toList (s := s)]
    exact String.toByteArray_ofList
  unfold Rs.bytes
  rw [e, Array.toList_map]
  simp [List.utf8Encode, List.map_flatMap]

theorem x4_byte (c : Char) (h : c.toNat < 128) : (String.utf8EncodeChar c).map (fun b => (b.toNat : Int)) = [Rs.cp c] ∧ c.utf8Size = 1 := by
  have v : c.val.toNat = c.toNat := rfl
  constructor
  · unfold String.utf8EncodeChar
    simp only [v, show c.toNat ≤ 127 by omega, ite_true, List.map_cons, List.map_nil, Rs.cp]
    simp; omega
  · unfold Char.utf8Size
    rw [ite_eq_left]
    rw [UInt32.le_iff_toNat_le, v]; exact (by omega : c.toNat ≤ 127)

theorem x4_byte_big (c : Char) (h : ¬ c.toNat < 128) : ∃ b r, (String.utf8EncodeChar c).map (fun b => (b.toNat : Int)) = b :: r ∧ 128 ≤ b := by
  have v : c.val.toNat = c.toNat := rfl
  unfold String.utf8EncodeChar
  simp only [v]
  split_ifs with h1 h2 h3
  · exact absurd h1 (by omega)
  all_goals
    refine ⟨_, _, rfl, ?_⟩
    dsimp only
    rw [UInt8.toNat_ofNat']
    omega

theorem x4_take_bytes (a b : List Char) : Rs.takeBytes (a ++ b) (Rs.bytesOf a) = some a := by
  induction a with
  | nil => simp [Rs.bytesOf, Rs.takeBytes]
  | cons c r ih =>
    have hc : 0 < c.utf8Size := c.utf8Size_pos
    have hb : Rs.bytesOf (c :: r) = c.utf8Size + Rs.bytesOf r := by simp [Rs.bytesOf]
    obtain ⟨n, hn⟩ : ∃ n, c.utf8Size + Rs.bytesOf r = n + 1 := ⟨c.utf8Size + Rs.bytesOf r - 1, by omega⟩
    rw [hb, hn, List.cons_append, Rs.takeBytes, ← hn, ite_eq_left (by omega), Nat.add_sub_cancel_left, ih]
    · rfl
    · omega

theorem x4_slen (l : List Char) : Rs.slen (String.ofList l) = Rs.bytesOf l := by
  simp only [Rs.slen, Rs.bytesOf]
  congr 1
  induction l with
  | nil => rfl
  | cons c r ih => rw [List.map_cons, List.sum_cons, ← ih, String.ofList_cons]; simp

theorem x4_slice_end (a b : List Char) :
    Rs.sliceStr (String.ofList (a ++ b)) (Rs.bytesOf a) (Rs.slen (String.ofList (a ++ b))) = String.ofList b := by
  have h : Rs.bytesOf (a ++ b) = Rs.bytesOf a + Rs.bytesOf b := by simp [Rs.bytesOf]
  have h2 := x4_take_bytes (a ++ b) []
  rw [List.append_nil] at h2
  rw [x4_slen]
  unfold Rs.sliceStr Rs.getStr
  rw [ite_eq_right (by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega)]
  rw [String.toList_ofList, Int.toNat_natCast, Int.toNat_natCast, h2, x4_take_bytes]
  simp

/-- The reader of the text `a ++ r`, placed after `a`. -/
def x4_at (a r : List Char) : Reader := ⟨Rs.bytes (String.ofList (a ++ r)), String.ofList (a ++ r), Rs.bytesOf a⟩

theorem x4_len (a : List Char) : (a.flatMap fun c => (String.utf8EncodeChar c).map fun b => (b.toNat : Int)).length = Rs.bytesOf a := by
  induction a with
  | nil => rfl
  | cons c r ih => rw [List.flatMap_cons, List.length_append, ih, List.length_map, String.length_utf8EncodeChar]; simp [Rs.bytesOf]

theorem x4_peek (a r : List Char) : (x4_at a r).peek (α := α) = r.head?.bind fun c => ((String.utf8EncodeChar c).map fun b => (b.toNat : Int)).head? := by
  unfold Reader.peek x4_at Rs.getO
  dsimp only
  rw [← Array.getElem?_toList, x4_bytes, String.toList_ofList, List.flatMap_append, Int.toNat_natCast, List.getElem?_append_right (by rw [x4_len]), x4_len, Nat.sub_self]
  cases r with
  | nil => rfl
  | cons c t =>
    rw [List.flatMap_cons, List.head?_cons, Option.bind_some]
    by_cases q : c.toNat < 128
    · rw [(x4_byte c q).1]; rfl
    · obtain ⟨b, l, hb, -⟩ := x4_byte_big c q
      rw [hb]; rfl

theorem x4_peek_small (a r : List Char) (c : Char) (h : c.toNat < 128) : (x4_at a (c :: r)).peek (α := α) = some (Rs.cp c) := by
  rw [x4_peek, List.head?_cons, Option.bind_some, (x4_byte c h).1]; rfl

theorem x4_peek_big (a r : List Char) (c : Char) (h : ¬ c.toNat < 128) : ∃ b, 128 ≤ b ∧ (x4_at a (c :: r)).peek (α := α) = some b := by
  obtain ⟨b, l, e, hb⟩ := x4_byte_big c h
  exact ⟨b, hb, by rw [x4_peek, List.head?_cons, Option.bind_some, e]; rfl⟩

theorem x4_step (a r : List Char) (c : Char) : (⟨(x4_at a (c :: r)).bytes, (x4_at a (c :: r)).text, (x4_at a (c :: r)).position + c.utf8Size⟩ : Reader) = x4_at (a ++ [c]) r := by
  unfold x4_at
  simp only [List.append_assoc, List.singleton_append, Reader.mk.injEq, true_and]
  unfold Rs.bytesOf
  rw [List.map_append, List.sum_append]; simp

theorem x4_step_small (a r : List Char) (c : Char) (h : c.toNat < 128) : (⟨(x4_at a (c :: r)).bytes, (x4_at a (c :: r)).text, (x4_at a (c :: r)).position + 1⟩ : Reader) = x4_at (a ++ [c]) r := by
  rw [← x4_step, (x4_byte c h).2]; rfl

/-- Four hexadecimal digits, in small letters or capitals, that write the number `n`. -/
def X4Hex (w : List Char) (n : ℤ) : Prop :=
  ∃ a b c d x y z t, w = [a, b, c, d] ∧ Rs.toDigit a 16 = some x ∧ Rs.toDigit b 16 = some y ∧ Rs.toDigit c 16 = some z ∧ Rs.toDigit d 16 = some t ∧ n = 4096 * x + 256 * y + 16 * z + t

/-- What follows `\u` for the character `c`: its number, or, for a character beyond 65535, the two halves of its pair (RFC 8259, section 7). -/
def X4Point (w : List Char) (c : Char) : Prop :=
  X4Hex w c.toNat ∨ ∃ v1 v2 hi lo, w = v1 ++ '\\' :: 'u' :: v2 ∧ X4Hex v1 hi ∧ X4Hex v2 lo ∧ 55296 ≤ hi ∧ hi < 56320 ∧ 56320 ≤ lo ∧ lo < 57344 ∧ (c.toNat : ℤ) = 65536 + (hi - 55296) * 1024 + (lo - 56320)

theorem x4_radix (a b c d : Char) (x y z w : Int) (ha : Rs.toDigit a 16 = some x) (hb : Rs.toDigit b 16 = some y) (hc : Rs.toDigit c 16 = some z)
    (hd : Rs.toDigit d 16 = some w) : Rs.parseRadix 0 (2 ^ 32 - 1) (String.ofList [a, b, c, d]) 16 = .ok (4096 * x + 256 * y + 16 * z + w) := by
  have small : ∀ (c : Char) (n : Int), Rs.toDigit c 16 = some n → 0 ≤ n ∧ n < 16 := by
    intro c n h
    unfold Rs.toDigit at h
    dsimp only at h
    unfold Rs.lowerI Rs.isDigit Rs.isAlpha Rs.isUpper Rs.isLower at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> omega
  have pa := small _ _ ha
  have pb := small _ _ hb
  have pc := small _ _ hc
  have pd := small _ _ hd
  have pl : a ≠ '+' := by rintro rfl; rw [show Rs.toDigit '+' 16 = none by decide] at ha; cases ha
  have mi : a ≠ '-' := by rintro rfl; rw [show Rs.toDigit '-' 16 = none by decide] at ha; cases ha
  unfold Rs.parseRadix
  dsimp only
  rw [String.toList_ofList]
  have e : (((0 * 16 + x) * 16 + y) * 16 + z) * 16 + w = 4096 * x + 256 * y + 16 * z + w := by ring
  split
  · rename_i n q
    split at q
    · rename_i k; cases k; exact absurd rfl pl
    · rename_i k; cases k; exact absurd rfl mi
    · simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.foldlM_cons, List.foldlM_nil, ha, hb, hc, hd, Option.map_some, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, Option.some.injEq] at q
      rw [← q, e, ite_eq_left (by constructor <;> omega)]
  · rename_i q
    split at q
    · rename_i k; cases k; exact absurd rfl pl
    · rename_i k; cases k; exact absurd rfl mi
    · simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.foldlM_cons, List.foldlM_nil, ha, hb, hc, hd, Option.map_some, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, reduceCtorEq] at q

theorem x4_hex_small (c : Char) (n : ℤ) (h : Rs.toDigit c 16 = some n) : c.toNat < 128 ∧ Rs.isHex (Rs.cp c) = true := by
  unfold Rs.toDigit at h
  dsimp only at h
  unfold Rs.isHex
  have cc : Rs.cp c = c.toNat := rfl
  unfold Rs.lowerI Rs.isDigit Rs.isAlpha Rs.isUpper Rs.isLower at h
  unfold Rs.isDigit
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> omega

theorem x4_utf8 (s : String) : Rs.fromUtf8 (Rs.bytes s) = .ok s := by
  have e : Rs.utf8 (Rs.bytes s) = s.toUTF8 := by
    unfold Rs.utf8 Rs.bytes
    rw [Array.map_map]
    have : ((fun n : ℤ => n.toNat.toUInt8) ∘ fun b : UInt8 => (b.toNat : ℤ)) = id := by
      funext b; simp
    rw [this, Array.map_id]
  unfold Rs.fromUtf8
  rw [e]
  have : String.fromUTF8? s.toUTF8 = some s := by
    unfold String.fromUTF8?
    rw [dif_pos (show s.toUTF8.IsValidUTF8 from s.isValidUTF8)]
    rfl
  rw [this]

theorem x4_cut (a w r : List Char) (h : ∀ c ∈ w, c.toNat < 128) :
    (if (x4_at a (w ++ r)).position ≤ (x4_at a (w ++ r)).position + (w.length : ℤ) ∧ (x4_at a (w ++ r)).position + (w.length : ℤ) ≤ Int.ofNat (x4_at a (w ++ r)).bytes.size then
      some (Rs.slice (x4_at a (w ++ r)).bytes (x4_at a (w ++ r)).position ((x4_at a (w ++ r)).position + (w.length : ℤ))) else none) = some (Rs.bytes (String.ofList w)) ∧
    (⟨(x4_at a (w ++ r)).bytes, (x4_at a (w ++ r)).text, (x4_at a (w ++ r)).position + (w.length : ℤ)⟩ : Reader) = x4_at (a ++ w) r := by
  have ln : Rs.bytesOf w = w.length := by
    induction w with
    | nil => rfl
    | cons c w ih =>
      have := ih (fun d hd => h d (by simp [hd]))
      have c1 := (x4_byte c (h c (by simp))).2
      unfold Rs.bytesOf at this ⊢
      rw [List.map_cons, List.sum_cons, this, c1, List.length_cons]; omega
  have size : ∀ l : List Char, (Rs.bytes (String.ofList l)).size = Rs.bytesOf l := fun l => by rw [← Array.length_toList, x4_bytes, String.toList_ofList, x4_len]
  have app : ∀ l m : List Char, Rs.bytesOf (l ++ m) = Rs.bytesOf l + Rs.bytesOf m := fun l m => by simp [Rs.bytesOf]
  constructor
  · unfold x4_at
    dsimp only
    rw [size, app, app, ln, if_pos ⟨by omega, by rw [Int.ofNat_eq_natCast]; push_cast; omega⟩]
    congr 1
    apply Array.toList_inj.mp
    unfold Rs.slice
    rw [Array.toList_extract, List.extract_eq_drop_take, x4_bytes, x4_bytes, String.toList_ofList, String.toList_ofList, List.flatMap_append, List.flatMap_append, Int.toNat_natCast, ← x4_len a, List.drop_left, x4_len,
      show ((Rs.bytesOf a : ℤ) + (w.length : ℤ)).toNat - Rs.bytesOf a = w.length by omega, ← ln, ← x4_len w, List.take_left]
  · unfold x4_at
    simp only [List.append_assoc, Reader.mk.injEq, true_and]
    rw [app, ln]; push_cast; rfl

theorem x4_hex4 (a w r : List Char) (n : ℤ) (h : X4Hex w n) : Reader.hex4 (α := α) (x4_at a (w ++ r)) = .ok (n, x4_at (a ++ w) r) := by
  obtain ⟨c1, c2, c3, c4, x, y, z, t, rfl, h1, h2, h3, h4, rfl⟩ := h
  have s1 := x4_hex_small _ _ h1
  have s2 := x4_hex_small _ _ h2
  have s3 := x4_hex_small _ _ h3
  have s4 := x4_hex_small _ _ h4
  obtain ⟨e1, e2⟩ := x4_cut a [c1, c2, c3, c4] r (by simp [s1.1, s2.1, s3.1, s4.1])
  have hx : (Rs.bytes (String.ofList [c1, c2, c3, c4])).all (fun x => Rs.isHex x) = true := by
    rw [← Array.all_toList, x4_bytes, String.toList_ofList]
    simp only [List.flatMap_cons, List.flatMap_nil, (x4_byte _ s1.1).1, (x4_byte _ s2.1).1, (x4_byte _ s3.1).1, (x4_byte _ s4.1).1]
    simp [s1.2, s2.2, s3.2, s4.2]
  have rd := x4_radix c1 c2 c3 c4 x y z t h1 h2 h3 h4
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.cast_ofNat] at e1 e2
  unfold Reader.hex4
  dsimp only
  rw [e1]
  simp only [Option.filter, hx, ite_true, Rs.okOr, except_bind_ok, x4_utf8, Except.mapError, rd]
  rw [e2]
  rfl

theorem x4_escape (a w r : List Char) (c : Char) (h : X4Point w c) : Reader.unicode_escape (α := α) (x4_at a (w ++ r)) = .ok (c, x4_at (a ++ w) r) := by
  have ch : Rs.charOf c.toNat = some c := by
    unfold Rs.charOf
    rw [if_pos ⟨by omega, by rw [Int.toNat_natCast]; exact c.valid⟩, Int.toNat_natCast, Char.ofNat_toNat]
  rcases h with h | ⟨v1, v2, hi, lo, rfl, h1, h2, b1, b2, b3, b4, e⟩
  · have v : c.toNat < 55296 ∨ 57344 ≤ c.toNat := by
      have := c.valid
      rcases this with h | h
      · exact .inl h
      · exact .inr (by have := h.1; exact this)
    unfold Reader.unicode_escape
    dsimp only
    rw [x4_hex4 a w r _ h]
    simp only [except_bind_ok]
    rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega), ch]
    rfl
  · have t : v1 ++ '\\' :: 'u' :: v2 ++ r = v1 ++ (['\\', 'u'] ++ (v2 ++ r)) := by simp
    obtain ⟨e1, e2⟩ := x4_cut (a ++ v1) ['\\', 'u'] (v2 ++ r) (by simp)
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.cast_ofNat] at e1 e2
    have e3 : Rs.bytes (String.ofList ['\\', 'u']) = #[92, 117] := by
      apply Array.toList_inj.mp
      rw [x4_bytes, String.toList_ofList]
      simp only [List.flatMap_cons, List.flatMap_nil, (x4_byte '\\' (by decide)).1, (x4_byte 'u' (by decide)).1]
      rfl
    unfold Reader.unicode_escape
    dsimp only
    rw [t, x4_hex4 a v1 _ _ h1]
    simp only [except_bind_ok]
    rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega), e1, e3, if_neg (by simp), e2, x4_hex4 _ v2 r _ h2]
    simp only [except_bind_ok]
    rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega), show (65536 : ℤ) + Rs.shl (hi - 55296) 10 + (lo - 56320) = c.toNat by rw [e]; unfold Rs.shl; norm_num, ch]
    simp [Rs.okOr]

/-- The ways to write the character `c` in a JSON string: itself, when it is no quote, no backslash and no control character, one of the eight escapes of two characters, or its number after `\u`. -/
def X4Char (c : Char) (w : List Char) : Prop :=
  (w = [c] ∧ c ≠ '"' ∧ c ≠ '\\' ∧ 32 ≤ c.toNat) ∨ (∃ e, w = ['\\', e] ∧ (e, c) ∈ [('"', '"'), ('\\', '\\'), ('/', '/'), ('b', '\x08'), ('f', '\x0c'), ('n', '\n'), ('r', '\r'), ('t', '\t')]) ∨
    ∃ v, w = '\\' :: 'u' :: v ∧ X4Point v c

/-- `w` writes the characters `s` between the two quotes of a JSON string. -/
inductive X4Body : List Char → List Char → Prop
  | nil : X4Body [] []
  | cons {c s v w} : X4Char c v → X4Body s w → X4Body (c :: s) (v ++ w)

theorem x4_until {σ ε : Type} (f : ℕ → σ → Except ε (ForInStep σ)) (Inv : ℕ → σ → Prop) (Post : σ → Prop) (no : ∀ s, ¬ Inv 0 s)
    (step : ∀ n x s, Inv (n + 1) s → ∃ t, (f x s = .ok (.done t) ∧ Post t) ∨ (f x s = .ok (.yield t) ∧ Inv n t)) :
    ∀ (l : List ℕ) (n : ℕ) (s : σ), Inv n s → n ≤ l.length → ∃ t, forIn l s f = .ok t ∧ Post t := by
  intro l
  induction l with
  | nil => intro n s h le; obtain rfl : n = 0 := by simpa using le
           exact absurd h (no s)
  | cons a l ih =>
    intro n s h le
    rcases n with _ | n
    · exact absurd h (no s)
    · obtain ⟨t, ⟨e, p⟩ | ⟨e, p⟩⟩ := step n a s h
      · exact ⟨t, by rw [List.forIn_cons, e]; rfl, p⟩
      · obtain ⟨u, e', p'⟩ := ih n t p (by simpa using le)
        exact ⟨u, by rw [List.forIn_cons, e]; exact e', p'⟩

theorem x4_code (c d : Char) (h : Rs.cp c = Rs.cp d) : c = d := by
  unfold Rs.cp at h
  exact Char.toNat_inj.mp (by exact_mod_cast h)

theorem x4_push (s : List Char) (c : Char) : (String.ofList s).push c = String.ofList (s ++ [c]) := by
  apply String.toList_inj.mp; simp

/-- A JSON string is read as the characters that it writes, whatever the text before and after it. -/
theorem x4_string (a s w r : List Char) (h : X4Body s w) (small : s.length < Rs.loopFuel) :
    Reader.string (α := α) (x4_at a ('"' :: w ++ '"' :: r)) = .ok (String.ofList s, x4_at (a ++ '"' :: w ++ ['"']) r) := by
  unfold Reader.string
  dsimp only
  rw [List.cons_append, x4_step_small a _ '"' (by decide), Std.Legacy.Range.forIn_eq_forIn_range']
  generalize hf : (fun (x : ℕ) (s : Option (String × Reader) × Reader × String) => _) = f
  have run := x4_until f
    (fun n q => ∃ s1 s2 b v, s = s1 ++ s2 ∧ X4Body s2 v ∧ n = s2.length + 1 ∧ b ++ v = a ++ '"' :: w ∧ q = (none, x4_at b (v ++ '"' :: r), String.ofList s1))
    (fun q => q.1 = some (String.ofList s, x4_at (a ++ '"' :: w ++ ['"']) r))
    (fun q ⟨s1, s2, b, v, _, _, e, _⟩ => by omega) (by
      rintro n x q ⟨s1, s2, b, v, hs, hb, hn, hw, rfl⟩
      cases hb with
      | nil =>
        rw [List.append_nil] at hw hs
        subst hw hs
        refine ⟨(some (String.ofList s, x4_at (a ++ '"' :: w ++ ['"']) r), x4_at (a ++ '"' :: w ++ ['"']) r, String.ofList s), .inl ⟨?_, rfl⟩⟩
        rw [← hf]
        dsimp only
        rw [List.nil_append, x4_peek_small _ _ '"' (by decide), show Rs.cp '"' = 34 from rfl]
        dsimp only
        rw [x4_step_small _ _ '"' (by decide)]
        rfl
      | @cons c s3 v1 v2 hc hb =>
        have next : s = (s1 ++ [c]) ++ s3 := by rw [hs]; simp
        have cnt : n = s3.length + 1 := by simp at hn; omega
        rcases hc with ⟨rfl, c1, c2, c3⟩ | ⟨e, rfl, he⟩ | ⟨v, rfl, he⟩
        · refine ⟨(none, x4_at (b ++ [c]) (v2 ++ '"' :: r), String.ofList (s1 ++ [c])), .inr ⟨?_, s1 ++ [c], s3, b ++ [c], v2, next, hb, cnt, by rw [← hw]; simp, rfl⟩⟩
          rw [← hf]
          dsimp only
          have q1 : Rs.cp c ≠ 34 := fun e => c1 (x4_code c '"' e)
          have q2 : Rs.cp c ≠ 92 := fun e => c2 (x4_code c '\\' e)
          obtain ⟨y, hy, y1, y2, y3⟩ : ∃ y, (x4_at b ([c] ++ v2 ++ '"' :: r)).peek (α := α) = some y ∧ y ≠ 34 ∧ y ≠ 92 ∧ 31 < y := by
            by_cases q : c.toNat < 128
            · exact ⟨_, x4_peek_small _ _ c q, q1, q2, by unfold Rs.cp; omega⟩
            · obtain ⟨y, hy, e⟩ := x4_peek_big (α := α) b (v2 ++ '"' :: r) c q
              exact ⟨y, e, by omega, by omega, by omega⟩
          rw [hy]
          dsimp only
          split
          · exact absurd rfl y1
          · exact absurd rfl y2
          · rw [if_neg (by omega)]
            have sl : Rs.sliceStr (x4_at b ([c] ++ v2 ++ '"' :: r)).text (x4_at b ([c] ++ v2 ++ '"' :: r)).position (Rs.slen (x4_at b ([c] ++ v2 ++ '"' :: r)).text) = String.ofList ([c] ++ v2 ++ '"' :: r) := x4_slice_end _ _
            have hd : Rs.getO (Rs.chars (String.ofList ([c] ++ v2 ++ '"' :: r))) 0 = some c := by simp [Rs.getO, Rs.chars]
            rw [sl, hd]
            have st := x4_step b (v2 ++ '"' :: r) c
            rw [← x4_push]
            exact congrArg (fun z => (Except.ok (ForInStep.yield (none, z, (String.ofList s1).push c)) : Except String _)) st
        · refine ⟨(none, x4_at (b ++ ['\\', e]) (v2 ++ '"' :: r), String.ofList (s1 ++ [c])), .inr ⟨?_, s1 ++ [c], s3, b ++ ['\\', e], v2, next, hb, cnt, by rw [← hw]; simp, rfl⟩⟩
          rw [← hf]
          dsimp only
          have es : e.toNat < 128 := by
            simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
            rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
          rw [show ['\\', e] ++ v2 ++ '"' :: r = '\\' :: e :: (v2 ++ '"' :: r) by simp, x4_peek_small _ _ '\\' (by decide), show Rs.cp '\\' = 92 from rfl]
          dsimp only
          rw [x4_step_small _ _ '\\' (by decide), x4_peek_small _ _ e es]
          have st : (⟨(x4_at b ('\\' :: e :: (v2 ++ '"' :: r))).bytes, (x4_at b ('\\' :: e :: (v2 ++ '"' :: r))).text, (x4_at b ('\\' :: e :: (v2 ++ '"' :: r))).position + 1 + 1⟩ : Reader) = x4_at (b ++ ['\\', e]) (v2 ++ '"' :: r) := by
            have h1 := x4_step_small b (e :: (v2 ++ '"' :: r)) '\\' (by decide)
            have h2 := x4_step_small (b ++ ['\\']) (v2 ++ '"' :: r) e es
            rw [← h1] at h2
            rw [show b ++ ['\\', e] = b ++ ['\\'] ++ [e] by simp]
            exact h2
          rw [st, ← x4_push]
          simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at he
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        · refine ⟨(none, x4_at (b ++ '\\' :: 'u' :: v) (v2 ++ '"' :: r), String.ofList (s1 ++ [c])), .inr ⟨?_, s1 ++ [c], s3, b ++ '\\' :: 'u' :: v, v2, next, hb, cnt, by rw [← hw]; simp, rfl⟩⟩
          rw [← hf]
          dsimp only
          have q := x4_escape (α := α) (b ++ ['\\', 'u']) v (v2 ++ '"' :: r) c he
          have st : (⟨(x4_at b ('\\' :: 'u' :: (v ++ (v2 ++ '"' :: r)))).bytes, (x4_at b ('\\' :: 'u' :: (v ++ (v2 ++ '"' :: r)))).text, (x4_at b ('\\' :: 'u' :: (v ++ (v2 ++ '"' :: r)))).position + 1 + 1⟩ : Reader) = x4_at (b ++ ['\\', 'u']) (v ++ (v2 ++ '"' :: r)) := by
            have h1 := x4_step_small b ('u' :: (v ++ (v2 ++ '"' :: r))) '\\' (by decide)
            have h2 := x4_step_small (b ++ ['\\']) (v ++ (v2 ++ '"' :: r)) 'u' (by decide)
            rw [← h1] at h2
            rw [show b ++ ['\\', 'u'] = b ++ ['\\'] ++ ['u'] by simp]
            exact h2
          rw [show '\\' :: 'u' :: v ++ v2 ++ '"' :: r = '\\' :: 'u' :: (v ++ (v2 ++ '"' :: r)) by simp, x4_peek_small _ _ '\\' (by decide), show Rs.cp '\\' = 92 from rfl]
          dsimp only
          rw [x4_step_small _ _ '\\' (by decide), x4_peek_small _ _ 'u' (by decide), show Rs.cp 'u' = 117 from rfl]
          simp only [Rs.okOr, except_bind_ok]
          rw [st, q, ← x4_push, show b ++ ['\\', 'u'] ++ v = b ++ '\\' :: 'u' :: v by simp]
          rfl)
  obtain ⟨t, e, p⟩ := run (List.range' 0 Rs.loopFuel) (s.length + 1) (none, x4_at (a ++ ['"']) (w ++ '"' :: r), "") ⟨[], s, a ++ ['"'], w, rfl, h, rfl, by simp, rfl⟩ (by rw [List.length_range']; omega)
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [e]
  simp only [except_bind_ok, p]
  rfl

/-! ## Blanks, numbers, words -/

/-- The four blanks of JSON. -/
def x4_blank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

theorem x4_sizes (a b : List Char) : Rs.bytesOf (a ++ b) = Rs.bytesOf a + Rs.bytesOf b := by unfold Rs.bytesOf; rw [List.map_append, List.sum_append]

/-- A loop that passes the characters `good` and stops at the first other one, or at the end. -/
theorem x4_pass {m : Type → Type} [Monad m] [LawfulMonad m] (good : Char → Bool) (f : ℕ → Reader → m (ForInStep Reader))
    (go : ∀ x a c r, good c = true → f x (x4_at a (c :: r)) = pure (.yield (x4_at (a ++ [c]) r)))
    (stop : ∀ x a r, (∀ c ∈ r.head?, good c = false) → f x (x4_at a r) = pure (.done (x4_at a r))) (r : List Char) (hr : ∀ c ∈ r.head?, good c = false) :
    ∀ (l : List ℕ) (w a : List Char), (∀ c ∈ w, good c = true) → w.length < l.length → forIn l (x4_at a (w ++ r)) f = pure (x4_at (a ++ w) r) := by
  intro l
  induction l with
  | nil => intro w a _ h; simp at h
  | cons x l ih =>
    intro w a hw hl
    rw [List.forIn_cons]
    cases w with
    | nil => rw [List.nil_append, stop x a r hr, pure_bind, List.append_nil]
    | cons c w =>
      rw [List.cons_append, go x a c _ (hw c (by simp)), pure_bind]
      dsimp only
      rw [ih w (a ++ [c]) (fun d hd => hw d (by simp [hd])) (by simpa using hl)]
      simp

theorem x4_space (a w r : List Char) (hw : ∀ c ∈ w, x4_blank c = true) (hr : ∀ c ∈ r.head?, x4_blank c = false) (small : w.length < Rs.loopFuel) :
    Reader.skip_space (α := α) (x4_at a (w ++ r)) = x4_at (a ++ w) r := by
  have test : ∀ a r, ((Option.map (fun (byte : Int) => decide ((byte = (32 : Int)) ∨ (byte = (9 : Int)) ∨ (byte = (10 : Int)) ∨ (byte = (13 : Int)))) (Rs.getO (x4_at a r).bytes (x4_at a r).position)).getD false) = (r.head?.map x4_blank).getD false := by
    intro a r
    rw [show Rs.getO (x4_at a r).bytes (x4_at a r).position = (x4_at a r).peek (α := α) from rfl]
    cases r with
    | nil => rw [x4_peek]; rfl
    | cons c r =>
      by_cases q : c.toNat < 128
      · rw [x4_peek_small _ _ _ q]
        simp only [Option.map_some, Option.getD_some, List.head?_cons]
        unfold x4_blank
        have k : ∀ d : Char, (c == d) = decide (Rs.cp c = Rs.cp d) := by
          intro d
          by_cases e : c = d
          · rw [e]; simp
          · rw [beq_eq_false_iff_ne.mpr e, decide_eq_false fun h => e (x4_code _ _ h)]
        rw [k, k, k, k, ← Bool.decide_or, ← Bool.decide_or, ← Bool.decide_or]
        refine decide_eq_decide.mpr ?_
        rw [show Rs.cp ' ' = 32 from rfl, show Rs.cp '\t' = 9 from rfl, show Rs.cp '\n' = 10 from rfl, show Rs.cp '\r' = 13 from rfl]
        tauto
      · obtain ⟨b, hb, e⟩ := x4_peek_big (α := α) a r c q
        rw [e]
        simp only [Option.map_some, Option.getD_some, List.head?_cons]
        have : x4_blank c = false := by
          unfold x4_blank
          have k : ∀ d : Char, d.toNat < 128 → (c == d) = false := fun d hd => beq_eq_false_iff_ne.mpr fun e => q (by rw [e]; exact hd)
          rw [k _ (by decide), k _ (by decide), k _ (by decide), k _ (by decide)]; rfl
        rw [this]
        exact decide_eq_false (by omega)
  unfold Reader.skip_space
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine (congrArg Id.run (x4_pass (m := Id) x4_blank _ ?_ ?_ r hr (List.range' _ _ _) w a hw (by simp [Std.Legacy.Range.size]; exact small))).trans rfl
  · intro x a c r hc
    rw [test, List.head?_cons, Option.map_some, Option.getD_some, hc]
    have q : c.toNat < 128 := by
      unfold x4_blank at hc
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with ((rfl | rfl) | rfl) | rfl <;> decide
    rw [if_neg (by simp), x4_step_small _ _ _ q]
  · intro x a r hr
    rw [test, if_pos (by
      cases r with
      | nil => simp
      | cons c r => have := hr c (by simp); simp [this])]

theorem x4_slice_mid (a b c : List Char) :
    Rs.sliceStr (String.ofList (a ++ b ++ c)) (Rs.bytesOf a) (Rs.bytesOf a + Rs.bytesOf b) = String.ofList b := by
  unfold Rs.sliceStr Rs.getStr
  rw [if_neg (by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega)]
  have h1 : ((Rs.bytesOf a : Int) + Rs.bytesOf b).toNat = Rs.bytesOf (a ++ b) := by
    unfold Rs.bytesOf; rw [List.map_append, List.sum_append]; omega
  have h2 : Rs.takeBytes (a ++ b ++ c) (Rs.bytesOf (a ++ b)) = some (a ++ b) := x4_take_bytes _ _
  have h3 : Rs.takeBytes (a ++ b ++ c) (Rs.bytesOf a) = some a := by
    rw [List.append_assoc]; exact x4_take_bytes _ _
  rw [List.append_assoc] at h2 h3
  rw [String.toList_ofList, h1, Int.toNat_natCast, List.append_assoc a b c, h2, h3]
  simp

/-- A digit. -/
def x4_digit (c : Char) : Bool := Rs.isDigit (Rs.cp c)

/-- No fraction, or a point and digits. -/
def X4Fraction (t : List Char) : Prop := t = [] ∨ ∃ fs, (∀ c ∈ fs, x4_digit c = true) ∧ t = '.' :: fs

/-- No exponent, or the letter, a sign if there is one, and digits. -/
def X4Power (t : List Char) : Prop :=
  t = [] ∨ ∃ e sg es, (e = 'e' ∨ e = 'E') ∧ (sg = [] ∨ sg = ['+'] ∨ sg = ['-']) ∧ (∀ c ∈ es, x4_digit c = true) ∧ t = e :: (sg ++ es)

/-- The text `w` of a number of JSON: a sign or none, digits, a fraction or none, an exponent or none. Its value is that of the reader of real numbers, and it has a whole value
when there is neither fraction nor exponent and it fits in 64 bits. -/
def X4Number (w : List Char) (v : α) (u : Option ℤ) : Prop :=
  Rs.parseF (String.ofList w) = .ok v ∧ ∃ sg ds fr ex, w = sg ++ ds ++ (fr ++ ex) ∧ (sg = [] ∨ sg = ['-']) ∧ ds ≠ [] ∧ (∀ c ∈ ds, x4_digit c = true) ∧ X4Fraction fr ∧ X4Power ex ∧
    u = if fr = [] ∧ ex = [] then (Rs.parseInt 0 (2 ^ 64 - 1) (String.ofList w)).toOption else none

theorem x4_digit_small (c : Char) (h : x4_digit c = true) : c.toNat < 128 ∧ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  unfold x4_digit Rs.isDigit Rs.cp at h
  simp at h
  omega

/-- What may follow a value: nothing, a blank, a comma or a closing bracket. -/
def X4Stop (r : List Char) : Prop := ∀ c ∈ r.head?, c ∈ [' ', '\t', '\n', '\r', ',', ']', '}']

theorem x4_digits (a w r : List Char) (hw : ∀ c ∈ w, x4_digit c = true) (hr : ∀ c ∈ r.head?, x4_digit c = false) (small : w.length < Rs.loopFuel) :
    forIn (m := Except String) [:Rs.loopFuel] (x4_at a (w ++ r)) (fun _ s => if ¬ (((Option.map (fun (byte : Int) => Rs.isDigit byte) (Reader.peek (α := α) s)).getD false) = true) then
      pure (ForInStep.done s) else pure (ForInStep.yield ⟨s.bytes, s.text, s.position + 1⟩)) = .ok (x4_at (a ++ w) r) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine x4_pass (m := Except String) x4_digit _ ?_ ?_ r hr (List.range' _ _ _) w a hw (by simp [Std.Legacy.Range.size]; exact small)
  · intro x a c r hc
    have q := (x4_digit_small c hc).1
    rw [x4_peek_small _ _ _ q, if_neg (by have hc' : Rs.isDigit (Rs.cp c) = true := hc; simp [hc']), x4_step_small _ _ _ q]
  · intro x a r hr
    rw [if_pos]
    cases r with
    | nil => rw [x4_peek]; simp
    | cons c r =>
      by_cases q : c.toNat < 128
      · rw [x4_peek_small _ _ _ q]
        have : Rs.isDigit (Rs.cp c) = false := hr c (by simp)
        simp [this]
      · obtain ⟨b, hb, e⟩ := x4_peek_big (α := α) a r c q
        rw [e]; simp [Rs.isDigit]; omega

theorem x4_stop_small (r : List Char) (h : X4Stop r) : ∀ c ∈ r.head?, x4_digit c = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E' := by
  intro c hc
  have := h c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩

theorem x4_peek_is (a r : List Char) (d : Char) (hd : d.toNat < 128) : (x4_at a r).peek (α := α) = some (Rs.cp d) ↔ r.head? = some d := by
  cases r with
  | nil => rw [x4_peek]; simp
  | cons c r =>
    by_cases q : c.toNat < 128
    · rw [x4_peek_small _ _ _ q]
      simp only [Option.some.injEq, List.head?_cons]
      exact ⟨x4_code c d, fun e => by rw [e]⟩
    · obtain ⟨b, hb, e⟩ := x4_peek_big (α := α) a r c q
      rw [e]
      simp only [Option.some.injEq, List.head?_cons]
      constructor
      · intro h; unfold Rs.cp at h; omega
      · intro h; rw [h] at q; exact absurd hd q

/-- The part of `Reader.number` that follows the sign: a helper, tied to the code by `x4_number_eq`. -/
def x4_rest (start : ℤ) (self : Reader) : Except String (Json α × Reader) := do
  let mut self := self
  let digits_start := self.position
  for _ in [0:Rs.loopFuel] do
    if ¬ (((Option.map (fun (byte : Int) => Rs.isDigit byte) (Gen.projsync.Reader.peek (α := α) self)).getD false) = true) then break
    self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
  if self.position = digits_start then
    throw (Gen.projsync.Reader.error (α := α) self "invalid number")
  let mut integer := true
  if (Gen.projsync.Reader.peek (α := α) self) = (some (46 : Int)) then
    integer := false
    self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (byte : Int) => Rs.isDigit byte) (Gen.projsync.Reader.peek (α := α) self)).getD false) = true) then break
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
  if (match Gen.projsync.Reader.peek (α := α) self with | some 101 | some 69 => true | _ => false) = true then
    integer := false
    self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
    if (match Gen.projsync.Reader.peek (α := α) self with | some 43 | some 45 => true | _ => false) = true then
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (byte : Int) => Rs.isDigit byte) (Gen.projsync.Reader.peek (α := α) self)).getD false) = true) then break
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
  let literal := Rs.sliceStr self.text start self.position
  let t'1 ← Except.mapError (fun (_ : Unit) => Gen.projsync.Reader.error (α := α) self "invalid number") (Rs.parseF literal : Except Unit α)
  let value := t'1
  let unsigned := if integer = true then (Rs.parseInt 0 (2 ^ 64 - 1) literal).toOption else none
  return (Gen.projsync.Json.Number value unsigned, self)

/-- The part of `Reader.number` from the exponent to the end: a helper, tied to the code in `x4_number`. -/
def x4_end (start : ℤ) (whole : Bool) (self : Reader) : Except String (Json α × Reader) := do
  let mut self := self
  let mut integer := whole
  if (match Gen.projsync.Reader.peek (α := α) self with | some 101 | some 69 => true | _ => false) = true then
    integer := false
    self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
    if (match Gen.projsync.Reader.peek (α := α) self with | some 43 | some 45 => true | _ => false) = true then
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
    for _ in [0:Rs.loopFuel] do
      if ¬ (((Option.map (fun (byte : Int) => Rs.isDigit byte) (Gen.projsync.Reader.peek (α := α) self)).getD false) = true) then break
      self := ({ self with position := self.position + (1 : Int) } : Gen.projsync.Reader)
  let literal := Rs.sliceStr self.text start self.position
  let t'1 ← Except.mapError (fun (_ : Unit) => Gen.projsync.Reader.error (α := α) self "invalid number") (Rs.parseF literal : Except Unit α)
  let value := t'1
  let unsigned := if integer = true then (Rs.parseInt 0 (2 ^ 64 - 1) literal).toOption else none
  return (Gen.projsync.Json.Number value unsigned, self)

theorem x4_letters (a r : List Char) (c d : Char) (hc : c.toNat < 128) (hd : d.toNat < 128) :
    (∀ e ∈ r.head?, e ≠ c ∧ e ≠ d) → (x4_at a r).peek (α := α) ≠ some (Rs.cp c) ∧ (x4_at a r).peek (α := α) ≠ some (Rs.cp d) := by
  intro h
  exact ⟨fun e => (h c (by rw [(x4_peek_is a r c hc).mp e]; rfl)).1 rfl, fun e => (h d (by rw [(x4_peek_is a r d hd).mp e]; rfl)).2 rfl⟩

theorem x4_end_eq (a p t r : List Char) (v : α) (whole : Bool) (h : X4Power t) (hr : X4Stop r) (val : Rs.parseF (String.ofList (p ++ t)) = .ok v) (small : t.length < Rs.loopFuel) :
    x4_end (Rs.bytesOf a) whole (x4_at (a ++ p) (t ++ r)) = .ok (Json.Number v (if whole = true ∧ t = [] then (Rs.parseInt 0 (2 ^ 64 - 1) (String.ofList (p ++ t))).toOption else none), x4_at (a ++ (p ++ t)) r) := by
  have stop := x4_stop_small r hr
  have lit : Rs.sliceStr (x4_at (a ++ (p ++ t)) r).text (Rs.bytesOf a) (x4_at (a ++ (p ++ t)) r).position = String.ofList (p ++ t) := by
    unfold x4_at
    dsimp only
    rw [x4_sizes a]; push_cast
    exact x4_slice_mid a (p ++ t) r
  unfold x4_end
  dsimp only
  rcases h with rfl | ⟨e, sg, es, he, hsg, hes, rfl⟩
  · rw [List.nil_append, List.append_nil] at *
    have no : (match (x4_at (a ++ p) r).peek (α := α) with | some 101 | some 69 => true | _ => false) = false := by
      obtain ⟨e1, e2⟩ := x4_letters (α := α) (a ++ p) r 'e' 'E' (by decide) (by decide) (fun e he => (stop e he).2.2)
      split
      · rename_i e; exact absurd e e1
      · rename_i e; exact absurd e e2
      · rfl
    rw [no, if_neg Bool.false_ne_true, lit, val]
    simp only [Except.mapError, except_bind_ok, and_true]
    rfl
  · have yes : (match (x4_at (a ++ p) (e :: (sg ++ es) ++ r)).peek (α := α) with | some 101 | some 69 => true | _ => false) = true := by
      rcases he with rfl | rfl <;> rw [List.cons_append, x4_peek_small _ _ _ (by decide)] <;> rfl
    have es1 : e.toNat < 128 := by rcases he with rfl | rfl <;> decide
    have st : (⟨(x4_at (a ++ p) (e :: (sg ++ es) ++ r)).bytes, (x4_at (a ++ p) (e :: (sg ++ es) ++ r)).text, (x4_at (a ++ p) (e :: (sg ++ es) ++ r)).position + 1⟩ : Reader) = x4_at (a ++ p ++ [e]) (sg ++ (es ++ r)) := by
      rw [List.cons_append, x4_step_small _ _ _ es1, List.append_assoc sg]
    have dig := x4_digits (α := α) (a ++ p ++ [e] ++ sg) es r hes (fun c hc => (stop c hc).1) (by simp at small ⊢; omega)
    have fin : a ++ p ++ [e] ++ sg ++ es = a ++ (p ++ e :: (sg ++ es)) := by simp
    rw [fin] at dig
    rw [if_pos yes, st]
    rcases hsg with rfl | hsg
    · have no : (match (x4_at (a ++ p ++ [e]) ([] ++ (es ++ r))).peek (α := α) with | some 43 | some 45 => true | _ => false) = false := by
        obtain ⟨e1, e2⟩ := x4_letters (α := α) (a ++ p ++ [e]) (es ++ r) '+' '-' (by decide) (by decide) (by
          intro c hc
          cases es with
          | nil =>
            have := hr c hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
          | cons d es =>
            obtain rfl : d = c := by simpa using hc
            have := x4_digit_small d (hes d (by simp))
            exact ⟨fun q => by rw [q] at this; exact absurd this.2.1 (by decide), fun q => by rw [q] at this; exact absurd this.2.1 (by decide)⟩)
        rw [List.nil_append]
        split
        · rename_i e; exact absurd e e1
        · rename_i e; exact absurd e e2
        · rfl
      rw [no, if_neg Bool.false_ne_true]
      rw [List.append_nil] at dig
      rw [List.nil_append, dig]
      simp only [except_bind_ok]
      rw [lit, val]
      simp only [Except.mapError, except_bind_ok, if_false, Bool.false_eq_true, reduceCtorEq, and_false]
      rfl
    · obtain ⟨g, rfl, hg⟩ : ∃ g, sg = [g] ∧ (g = '+' ∨ g = '-') := by
        rcases hsg with rfl | rfl
        · exact ⟨_, rfl, .inl rfl⟩
        · exact ⟨_, rfl, .inr rfl⟩
      have g1 : g.toNat < 128 := by rcases hg with rfl | rfl <;> decide
      have yes : (match (x4_at (a ++ p ++ [e]) ([g] ++ (es ++ r))).peek (α := α) with | some 43 | some 45 => true | _ => false) = true := by
        rcases hg with rfl | rfl <;> rw [List.singleton_append, x4_peek_small _ _ _ (by decide)] <;> rfl
      have st2 : (⟨(x4_at (a ++ p) (e :: ([g] ++ es) ++ r)).bytes, (x4_at (a ++ p) (e :: ([g] ++ es) ++ r)).text, (x4_at (a ++ p) (e :: ([g] ++ es) ++ r)).position + 1 + 1⟩ : Reader) = x4_at (a ++ p ++ [e] ++ [g]) (es ++ r) := by
        have q := x4_step_small (a ++ p ++ [e]) (es ++ r) g g1
        rw [show g :: (es ++ r) = [g] ++ (es ++ r) from rfl, ← st] at q
        exact q
      rw [if_pos yes, st2, dig]
      simp only [except_bind_ok]
      rw [lit, val]
      simp only [Except.mapError, except_bind_ok, if_false, Bool.false_eq_true, reduceCtorEq, and_false]
      rfl

theorem x4_number_eq (self : Reader) : Reader.number (α := α) self = if self.peek (α := α) = some 45 then x4_rest self.position ⟨self.bytes, self.text, self.position + 1⟩ else x4_rest self.position self := by
  unfold Reader.number x4_rest
  dsimp only
  by_cases c : self.peek (α := α) = some 45
  · rw [if_pos c, if_pos c]; rfl
  · rw [if_neg c, if_neg c]; rfl

theorem x4_number (a w r : List Char) (v : α) (u : Option ℤ) (h : X4Number w v u) (hr : X4Stop r) (small : w.length < Rs.loopFuel) :
    Reader.number (α := α) (x4_at a (w ++ r)) = .ok (Json.Number v u, x4_at (a ++ w) r) := by
  obtain ⟨val, sg, ds, fr, ex, ht, hs, hne, hd, hfr, hex, hu⟩ := h
  have stop := x4_stop_small r hr
  have open_ex : ∀ c ∈ (ex ++ r).head?, x4_digit c = false ∧ c ≠ '.' := by
    intro c hc
    rcases hex with rfl | ⟨e, sg, es, he, -, -, rfl⟩
    · exact ⟨(stop c hc).1, (stop c hc).2.1⟩
    · obtain rfl : e = c := by simpa using hc
      rcases he with rfl | rfl <;> exact ⟨by decide, by decide⟩
  obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hd0 := x4_digit_small d (hd d (by simp))
  have len := congrArg List.length ht
  simp only [List.length_append] at len
  have tail : x4_rest (Rs.bytesOf a) (x4_at (a ++ sg) ((d :: ds') ++ (fr ++ (ex ++ r)))) = .ok (Json.Number v u, x4_at (a ++ w) r) := by
    have after : ∀ c ∈ (fr ++ (ex ++ r)).head?, x4_digit c = false := by
      rcases hfr with rfl | ⟨fs, -, rfl⟩
      · exact fun c hc => (open_ex c hc).1
      · intro c hc
        obtain rfl : c = '.' := by simpa using hc.symm
        decide
    have dig := x4_digits (α := α) (a ++ sg) (d :: ds') (fr ++ (ex ++ r)) hd after (by omega)
    have moved : ¬ (x4_at (a ++ sg ++ d :: ds') (fr ++ (ex ++ r))).position = (x4_at (a ++ sg) ((d :: ds') ++ (fr ++ (ex ++ r)))).position := by
      unfold x4_at
      dsimp only
      rw [x4_sizes (a ++ sg)]
      have : 0 < Rs.bytesOf (d :: ds') := by unfold Rs.bytesOf; simp [Char.utf8Size_pos]
      omega
    unfold x4_rest
    dsimp only
    rw [dig]
    simp only [except_bind_ok]
    rw [if_neg moved]
    rcases hfr with rfl | ⟨fs, hfs, rfl⟩
    · have q := x4_end_eq a (sg ++ d :: ds') ex r v true hex hr (by rw [ht] at val; simpa using val) (by omega)
      rw [List.nil_append, if_neg (by
        intro e
        have := (x4_peek_is _ (ex ++ r) '.' (by decide)).mp e
        exact (open_ex '.' (by rw [this]; rfl)).2 rfl)]
      rw [show sg ++ d :: ds' ++ ex = w by rw [ht]; simp, ← List.append_assoc a] at q
      rw [hu]
      simp only [true_and] at q ⊢
      rw [← q]
      unfold x4_end
      dsimp only
      rfl
    · have dig2 := x4_digits (α := α) (a ++ sg ++ d :: ds' ++ ['.']) fs (ex ++ r) hfs (fun c hc => (open_ex c hc).1) (by simp at len; omega)
      have q := x4_end_eq a (sg ++ d :: ds' ++ '.' :: fs) ex r v false hex hr (by rw [ht] at val; simpa using val) (by omega)
      rw [List.cons_append, if_pos (show (x4_at _ ('.' :: _)).peek (α := α) = some 46 from x4_peek_small _ _ '.' (by decide)), x4_step_small _ _ _ (by decide), dig2]
      simp only [except_bind_ok]
      rw [show sg ++ d :: ds' ++ '.' :: fs ++ ex = w by rw [ht]; simp] at q
      rw [show a ++ sg ++ d :: ds' ++ ['.'] ++ fs = a ++ (sg ++ d :: ds' ++ '.' :: fs) by simp, hu]
      simp only [Bool.false_eq_true, reduceCtorEq, false_and, if_false] at q ⊢
      rw [← q]
      unfold x4_end
      dsimp only
      rfl
  have al : w ++ r = sg ++ ((d :: ds') ++ (fr ++ (ex ++ r))) := by rw [ht]; simp
  rw [x4_number_eq, al]
  rcases hs with rfl | rfl
  · rw [if_neg]
    · rw [List.append_nil] at tail
      exact tail
    · intro e
      have := (x4_peek_is a _ '-' (by decide)).mp e
      simp at this
      rw [this] at hd0
      exact absurd hd0.2.1 (by decide)
  · have st := x4_step_small a ((d :: ds') ++ (fr ++ (ex ++ r))) '-' (by decide)
    rw [List.singleton_append, if_pos (show (x4_at _ ('-' :: _)).peek (α := α) = some 45 from x4_peek_small _ _ '-' (by decide)), st]
    exact tail

theorem x4_word (a r : List Char) (word : String) (j : Json α) (small : ∀ c ∈ word.toList, c.toNat < 128) :
    Reader.literal (α := α) (x4_at a (word.toList ++ r)) word j = .ok (j, x4_at (a ++ word.toList) r) := by
  have sz : Rs.slen word = Rs.bytesOf word.toList := by
    have := x4_slen word.toList
    rwa [String.ofList_toList] at this
  have pre : (Rs.bytes word).toList.isPrefixOf (Rs.slice (x4_at a (word.toList ++ r)).bytes (x4_at a (word.toList ++ r)).position (Int.ofNat (x4_at a (word.toList ++ r)).bytes.size)).toList = true := by
    rw [List.isPrefixOf_iff_prefix]
    unfold Rs.slice x4_at
    dsimp only
    rw [Array.toList_extract, List.extract_eq_drop_take]
    simp only [Int.toNat_natCast]
    rw [show (Int.ofNat (Rs.bytes (String.ofList (a ++ (word.toList ++ r)))).size).toNat = (Rs.bytes (String.ofList (a ++ (word.toList ++ r)))).toList.length by simp]
    rw [x4_bytes, x4_bytes, String.toList_ofList, List.flatMap_append, ← x4_len a, List.drop_left, List.flatMap_append, List.take_of_length_le (by simp)]
    exact List.prefix_append _ _
  unfold Reader.literal
  dsimp only
  rw [if_pos pre]
  unfold x4_at
  simp only [List.append_assoc, x4_sizes, sz]
  push_cast
  rfl

/-! ## Values -/

/-- Texts one after the other with a comma between them. -/
def x4_join : List (List Char) → List Char
  | [] => []
  | [p] => p
  | p :: q :: l => p ++ ',' :: x4_join (q :: l)

/-- A value of a list with the blanks around it. -/
structure X4Item (α : Type) where
  before : List Char
  text : List Char
  after : List Char
  value : Json α

def X4Item.all (i : X4Item α) : List Char := i.before ++ i.text ++ i.after

def X4Blanks (w : List Char) : Prop := ∀ c ∈ w, x4_blank c = true

/-- What a reader of values must do on this item, whatever is around it. -/
def X4Reads (rec' : Unit → Reader.array.Cycle α) (d : ℤ) (i : X4Item α) : Prop :=
  X4Blanks i.before ∧ X4Blanks i.after ∧ ∀ b a r, X4Blanks b → X4Stop r → (b ++ i.text ++ r).length < Rs.loopFuel → (rec' ()).projsync_Reader_value (x4_at a (b ++ i.text ++ r)) d = .ok (i.value, x4_at (a ++ b ++ i.text) r)

theorem x4_stop_blank (w r : List Char) (hw : X4Blanks w) (hr : X4Stop r) : X4Stop (w ++ r) := by
  cases w with
  | nil => exact hr
  | cons c w =>
    intro d hd
    obtain rfl : c = d := by simpa using hd
    have := hw c (by simp)
    unfold x4_blank at this
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with ((rfl | rfl) | rfl) | rfl <;> simp

theorem x4_stop_cons (c : Char) (r : List Char) (h : c ∈ [' ', '\t', '\n', '\r', ',', ']', '}']) : X4Stop (c :: r) := by
  intro e he
  obtain rfl : c = e := by simpa using he
  exact h

theorem x4_not_blank (c : Char) (r : List Char) (h : x4_blank c = false) : ∀ e ∈ (c :: r).head?, x4_blank e = false := by
  intro e he
  obtain rfl : c = e := by simpa using he
  exact h

theorem x4_array (rec' : Unit → Reader.array.Cycle α) (d : ℤ) (deep : d < 128) (a r : List Char) (items : List (X4Item α)) (ne : items ≠ []) (good : ∀ i ∈ items, X4Reads rec' d i) (hh : ∀ i ∈ items, ∃ c t, i.text = c :: t ∧ x4_blank c = false ∧ c ≠ ']')
    (small : ('[' :: x4_join (items.map X4Item.all) ++ ']' :: r).length < Rs.loopFuel) :
    Reader.array.once rec' (x4_at a ('[' :: x4_join (items.map X4Item.all) ++ ']' :: r)) d = .ok (Json.Array (items.map X4Item.value).toArray, x4_at (a ++ '[' :: x4_join (items.map X4Item.all) ++ [']']) r) := by
  have en : ∀ s : Reader, s.enter (α := α) d = .ok () := fun s => by unfold Reader.enter; rw [if_neg (by show ¬ d ≥ 128; omega)]
  obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨c, t, ht, hc, hc'⟩ := hh i (by simp)
  obtain ⟨T, hT⟩ : ∃ T, x4_join ((i :: rest).map X4Item.all) = i.before ++ (c :: t ++ T) ∧ x4_join (({ i with before := [] } :: rest).map X4Item.all) = c :: t ++ T := by
    cases rest with
    | nil => exact ⟨i.after, by simp [x4_join, X4Item.all, ht], by simp [x4_join, X4Item.all, ht]⟩
    | cons q l => exact ⟨i.after ++ ',' :: x4_join ((q :: l).map X4Item.all), by simp [x4_join, X4Item.all, ht], by simp [x4_join, X4Item.all, ht]⟩
  have gi := good i (by simp)
  have start : (x4_at (a ++ ['[']) (x4_join ((i :: rest).map X4Item.all) ++ ']' :: r)).skip_space (α := α) = x4_at (a ++ ['['] ++ i.before) (x4_join (({ i with before := [] } :: rest).map X4Item.all) ++ ']' :: r) := by
    rw [hT.1, hT.2, List.append_assoc]
    exact x4_space _ _ _ gi.1 (x4_not_blank c _ hc) (by rw [hT.1] at small; simp at small ⊢; omega)
  unfold Reader.array.once
  dsimp only
  rw [en, List.cons_append, x4_step_small _ _ '[' (by decide), start]
  simp only [except_bind_ok]
  rw [if_neg (by
    intro e
    have := (x4_peek_is _ _ ']' (by decide)).mp e
    rw [hT.2] at this
    exact hc' (by simpa using this)), Std.Legacy.Range.forIn_eq_forIn_range']
  generalize hf : (fun (x : ℕ) (s : Option (Json α × Reader) × Reader × Array (Json α)) => _) = f
  have run := x4_until f
    (fun n q => ∃ p rest' acc, n = rest'.length ∧ rest' ≠ [] ∧ (∀ i ∈ rest', X4Reads rec' d i) ∧ acc ++ rest'.map X4Item.value = (i :: rest).map X4Item.value ∧
      p ++ x4_join (rest'.map X4Item.all) = a ++ '[' :: x4_join ((i :: rest).map X4Item.all) ∧ (x4_join (rest'.map X4Item.all) ++ ']' :: r).length < Rs.loopFuel ∧
      q = (none, x4_at p (x4_join (rest'.map X4Item.all) ++ ']' :: r), acc.toArray))
    (fun q => q.1 = some (Json.Array ((i :: rest).map X4Item.value).toArray, x4_at (a ++ '[' :: x4_join ((i :: rest).map X4Item.all) ++ [']']) r))
    (fun q ⟨p, rest', acc, h1, h2, _⟩ => h2 (List.length_eq_zero_iff.mp h1.symm)) (by
      rintro n x q ⟨p, rest', acc, h1, h2, h3, h4, h5, h6, rfl⟩
      obtain ⟨k, l, rfl⟩ := List.exists_cons_of_ne_nil h2
      obtain ⟨kb, ka, kv⟩ := h3 k (by simp)
      cases l with
      | nil =>
        have tx : x4_join ([k].map X4Item.all) ++ ']' :: r = k.before ++ k.text ++ (k.after ++ ']' :: r) := by simp [x4_join, X4Item.all]
        rw [tx] at h6
        have v := kv k.before p (k.after ++ ']' :: r) kb (x4_stop_blank _ _ ka (x4_stop_cons ']' _ (by simp))) h6
        have sp := x4_space (α := α) (p ++ k.before ++ k.text) k.after (']' :: r) ka (x4_not_blank ']' _ rfl) (by simp at h6 ⊢; omega)
        have fin : p ++ k.before ++ k.text ++ k.after ++ [']'] = a ++ '[' :: x4_join ((i :: rest).map X4Item.all) ++ [']'] := by
          rw [← h5]; simp [x4_join, X4Item.all]
        refine ⟨(some (Json.Array ((i :: rest).map X4Item.value).toArray, x4_at (a ++ '[' :: x4_join ((i :: rest).map X4Item.all) ++ [']']) r), x4_at (a ++ '[' :: x4_join ((i :: rest).map X4Item.all) ++ [']']) r, ((i :: rest).map X4Item.value).toArray), .inl ⟨?_, rfl⟩⟩
        rw [← hf]
        dsimp only
        rw [tx, v]
        simp only [except_bind_ok]
        rw [sp, show (x4_at (p ++ k.before ++ k.text ++ k.after) (']' :: r)).peek (α := α) = some 93 from x4_peek_small _ _ ']' (by decide)]
        rw [x4_step_small _ _ ']' (by decide), fin, ← h4]
        simp only [List.push_toArray, List.map_cons, List.map_nil]
        rfl
      | cons k' l =>
        have tx : x4_join ((k :: k' :: l).map X4Item.all) ++ ']' :: r = k.before ++ k.text ++ (k.after ++ ',' :: (x4_join ((k' :: l).map X4Item.all) ++ ']' :: r)) := by simp [x4_join, X4Item.all]
        rw [tx] at h6
        have v := kv k.before p _ kb (x4_stop_blank _ (',' :: (x4_join ((k' :: l).map X4Item.all) ++ ']' :: r)) ka (x4_stop_cons ',' _ (by simp))) h6
        have sp := x4_space (α := α) (p ++ k.before ++ k.text) k.after (',' :: (x4_join ((k' :: l).map X4Item.all) ++ ']' :: r)) ka (x4_not_blank ',' _ rfl) (by simp at h6 ⊢; omega)
        refine ⟨(none, x4_at (p ++ k.before ++ k.text ++ k.after ++ [',']) (x4_join ((k' :: l).map X4Item.all) ++ ']' :: r), (acc ++ [k.value]).toArray), .inr ⟨?_,
          p ++ k.before ++ k.text ++ k.after ++ [','], k' :: l, acc ++ [k.value], by simpa using h1, by simp, fun i hi => h3 i (List.mem_cons_of_mem _ hi), by rw [← h4]; simp, by rw [← h5]; simp [x4_join, X4Item.all], by simp at h6 ⊢; omega, rfl⟩⟩
        rw [← hf]
        dsimp only
        rw [tx, v]
        simp only [except_bind_ok]
        rw [sp, show (x4_at (p ++ k.before ++ k.text ++ k.after) (',' :: (x4_join ((k' :: l).map X4Item.all) ++ ']' :: r))).peek (α := α) = some 44 from x4_peek_small _ _ ',' (by decide)]
        rw [x4_step_small _ _ ',' (by decide)]
        simp only [List.push_toArray]
        rfl)
  have long : ∀ l : List (X4Item α), l.length ≤ (x4_join (l.map X4Item.all)).length + 1 := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      cases l with
      | nil => simp
      | cons q l => simp [x4_join] at ih ⊢; omega
  have sm : (x4_join (({ i with before := [] } :: rest).map X4Item.all) ++ ']' :: r).length < Rs.loopFuel := by
    have := congrArg List.length hT.1
    have e2 := congrArg List.length hT.2
    simp at small this e2 ⊢; omega
  obtain ⟨q, e, h⟩ := run (List.range' [:Rs.loopFuel].start [:Rs.loopFuel].size [:Rs.loopFuel].step) (rest.length + 1) _
    ⟨a ++ ['['] ++ i.before, { i with before := [] } :: rest, [], by simp, by simp, by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨fun c h => by simp at h, gi.2⟩
      · exact good j (by simp [hj]), by simp, by rw [hT.1, hT.2]; simp, sm, rfl⟩ (by
      have := long ({ i with before := [] } :: rest)
      rw [List.length_append] at sm
      simp [Std.Legacy.Range.size] at this sm ⊢; omega)
  rw [e]
  simp only [except_bind_ok, h]
  rfl

/-- A member of an object: the blanks before its key, the key as it is and as it is written, the blanks before the two points, and the value with its blanks. -/
structure X4Member (α : Type) where
  before : List Char
  key : List Char
  body : List Char
  mid : List Char
  item : X4Item α

def X4Member.all (m : X4Member α) : List Char := m.before ++ '"' :: m.body ++ '"' :: m.mid ++ ':' :: m.item.all

def X4Member.pair (m : X4Member α) : String × Json α := (String.ofList m.key, m.item.value)

def X4Keyed (rec' : Unit → Reader.array.Cycle α) (d : ℤ) (m : X4Member α) : Prop :=
  X4Blanks m.before ∧ X4Blanks m.mid ∧ X4Body m.key m.body ∧ X4Reads rec' d m.item

theorem x4_body_long (s w : List Char) (h : X4Body s w) : s.length ≤ w.length := by
  induction h with
  | nil => simp
  | cons c b ih =>
    rcases c with ⟨rfl, -⟩ | ⟨e, rfl, -⟩ | ⟨e, rfl, -⟩ <;> simp <;> omega

theorem x4_object (rec' : Unit → Reader.array.Cycle α) (d : ℤ) (deep : d < 128) (a r : List Char) (items : List (X4Member α)) (ne : items ≠ []) (good : ∀ i ∈ items, X4Keyed rec' d i)
    (small : ('{' :: x4_join (items.map X4Member.all) ++ '}' :: r).length < Rs.loopFuel) :
    Reader.object.once rec' (x4_at a ('{' :: x4_join (items.map X4Member.all) ++ '}' :: r)) d = .ok (Json.Object (items.map X4Member.pair).toArray, x4_at (a ++ '{' :: x4_join (items.map X4Member.all) ++ ['}']) r) := by
  have en : ∀ s : Reader, s.enter (α := α) d = .ok () := fun s => by unfold Reader.enter; rw [if_neg (by show ¬ d ≥ 128; omega)]
  obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨T, hT⟩ : ∃ T, x4_join ((i :: rest).map X4Member.all) = i.before ++ ('"' :: T) ∧ x4_join (({ i with before := [] } :: rest).map X4Member.all) = '"' :: T := by
    cases rest with
    | nil => exact ⟨i.body ++ '"' :: i.mid ++ ':' :: i.item.all, by simp [x4_join, X4Member.all], by simp [x4_join, X4Member.all]⟩
    | cons q l => exact ⟨i.body ++ '"' :: i.mid ++ ':' :: i.item.all ++ ',' :: x4_join ((q :: l).map X4Member.all), by simp [x4_join, X4Member.all], by simp [x4_join, X4Member.all]⟩
  have gi := good i (by simp)
  have start : (x4_at (a ++ ['{']) (x4_join ((i :: rest).map X4Member.all) ++ '}' :: r)).skip_space (α := α) = x4_at (a ++ ['{'] ++ i.before) (x4_join (({ i with before := [] } :: rest).map X4Member.all) ++ '}' :: r) := by
    rw [hT.1, hT.2, List.append_assoc]
    exact x4_space _ _ _ gi.1 (x4_not_blank '"' _ rfl) (by rw [hT.1] at small; simp at small ⊢; omega)
  unfold Reader.object.once
  dsimp only
  rw [en, List.cons_append, x4_step_small _ _ '{' (by decide), start]
  simp only [except_bind_ok]
  rw [if_neg (by
    intro e
    have := (x4_peek_is _ _ '}' (by decide)).mp e
    rw [hT.2] at this
    simp at this), Std.Legacy.Range.forIn_eq_forIn_range']
  generalize hf : (fun (x : ℕ) (s : Option (Json α × Reader) × Reader × Array (String × Json α)) => _) = f
  have one : ∀ (k : X4Member α) (p : List Char) (e : Char) (z : List Char), X4Keyed rec' d k → e ∈ [' ', '\t', '\n', '\r', ',', ']', '}'] → x4_blank e = false → (k.all ++ e :: z).length < Rs.loopFuel →
      (x4_at p (k.all ++ e :: z)).skip_space (α := α) = x4_at (p ++ k.before) ('"' :: k.body ++ '"' :: (k.mid ++ ':' :: (k.item.all ++ e :: z))) ∧
      (x4_at (p ++ k.before ++ '"' :: k.body ++ ['"']) (k.mid ++ ':' :: (k.item.all ++ e :: z))).skip_space (α := α) = x4_at (p ++ k.before ++ '"' :: k.body ++ ['"'] ++ k.mid) (':' :: (k.item.all ++ e :: z)) ∧
      (rec' ()).projsync_Reader_value (x4_at (p ++ k.before ++ '"' :: k.body ++ ['"'] ++ k.mid ++ [':']) (k.item.all ++ e :: z)) d =
        .ok (k.item.value, x4_at (p ++ k.before ++ '"' :: k.body ++ ['"'] ++ k.mid ++ [':'] ++ k.item.before ++ k.item.text) (k.item.after ++ e :: z)) ∧
      (x4_at (p ++ k.before ++ '"' :: k.body ++ ['"'] ++ k.mid ++ [':'] ++ k.item.before ++ k.item.text) (k.item.after ++ e :: z)).skip_space (α := α) = x4_at (p ++ k.all) (e :: z) ∧ k.key.length < Rs.loopFuel ∧
      ¬ (x4_at (p ++ k.before) ('"' :: k.body ++ '"' :: (k.mid ++ ':' :: (k.item.all ++ e :: z)))).peek (α := α) ≠ some 34 ∧
      ¬ (x4_at (p ++ k.before ++ '"' :: k.body ++ ['"'] ++ k.mid) (':' :: (k.item.all ++ e :: z))).peek (α := α) ≠ some 58 := by
    intro k p e z ⟨kb, km, kk, ⟨vb, va, vv⟩⟩ he hb hs
    have kl := x4_body_long _ _ kk
    have t1 : k.all ++ e :: z = k.before ++ ('"' :: k.body ++ '"' :: (k.mid ++ ':' :: (k.item.all ++ e :: z))) := by simp [X4Member.all]
    have t2 : k.item.all ++ e :: z = k.item.before ++ k.item.text ++ (k.item.after ++ e :: z) := by simp [X4Item.all]
    refine ⟨?_, ?_, ?_, ?_, ?_, not_not.mpr (x4_peek_small _ (k.body ++ '"' :: (k.mid ++ ':' :: (k.item.all ++ e :: z))) '"' (by decide)), not_not.mpr (x4_peek_small _ _ ':' (by decide))⟩
    · rw [t1]; exact x4_space _ _ _ kb (x4_not_blank '"' _ rfl) (by simp [X4Member.all] at hs ⊢; omega)
    · exact x4_space _ _ _ km (x4_not_blank ':' _ rfl) (by simp [X4Member.all] at hs ⊢; omega)
    · rw [t2]; exact vv _ _ _ vb (x4_stop_blank _ _ va (x4_stop_cons e _ he)) (by simp [X4Member.all, X4Item.all] at hs ⊢; omega)
    · refine (x4_space _ _ _ va (x4_not_blank e _ hb) (by simp [X4Member.all, X4Item.all] at hs ⊢; omega)).trans ?_
      congr 1
      simp [X4Member.all, X4Item.all]
    · simp [X4Member.all] at hs ⊢; omega
  have run := x4_until f
    (fun n q => ∃ p rest' acc, n = rest'.length ∧ rest' ≠ [] ∧ (∀ i ∈ rest', X4Keyed rec' d i) ∧ acc ++ rest'.map X4Member.pair = (i :: rest).map X4Member.pair ∧
      p ++ x4_join (rest'.map X4Member.all) = a ++ '{' :: x4_join ((i :: rest).map X4Member.all) ∧ (x4_join (rest'.map X4Member.all) ++ '}' :: r).length < Rs.loopFuel ∧
      q = (none, x4_at p (x4_join (rest'.map X4Member.all) ++ '}' :: r), acc.toArray))
    (fun q => q.1 = some (Json.Object ((i :: rest).map X4Member.pair).toArray, x4_at (a ++ '{' :: x4_join ((i :: rest).map X4Member.all) ++ ['}']) r))
    (fun q ⟨p, rest', acc, h1, h2, _⟩ => h2 (List.length_eq_zero_iff.mp h1.symm)) (by
      rintro n x q ⟨p, rest', acc, h1, h2, h3, h4, h5, h6, rfl⟩
      obtain ⟨k, l, rfl⟩ := List.exists_cons_of_ne_nil h2
      have kk := h3 k (by simp)
      cases l with
      | nil =>
        have tx : x4_join ([k].map X4Member.all) ++ '}' :: r = k.all ++ '}' :: r := by simp [x4_join]
        rw [tx] at h6
        obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := one k p '}' r kk (by simp) rfl h6
        have fin : p ++ k.all ++ ['}'] = a ++ '{' :: x4_join ((i :: rest).map X4Member.all) ++ ['}'] := by
          rw [← h5]; simp [x4_join]
        refine ⟨(some (Json.Object ((i :: rest).map X4Member.pair).toArray, x4_at (a ++ '{' :: x4_join ((i :: rest).map X4Member.all) ++ ['}']) r), x4_at (a ++ '{' :: x4_join ((i :: rest).map X4Member.all) ++ ['}']) r, ((i :: rest).map X4Member.pair).toArray), .inl ⟨?_, rfl⟩⟩
        rw [← hf]
        dsimp only
        rw [tx, s1, if_neg s6, x4_string _ _ _ _ kk.2.2.1 s5]
        simp only [except_bind_ok]
        rw [s2, if_neg s7, x4_step_small _ _ ':' (by decide), s3]
        simp only [except_bind_ok]
        rw [s4, show (x4_at (p ++ k.all) ('}' :: r)).peek (α := α) = some 125 from x4_peek_small _ _ '}' (by decide)]
        rw [x4_step_small _ _ '}' (by decide), fin, ← h4]
        simp only [List.push_toArray, List.map_cons, List.map_nil]
        rfl
      | cons k' l =>
        have tx : x4_join ((k :: k' :: l).map X4Member.all) ++ '}' :: r = k.all ++ ',' :: (x4_join ((k' :: l).map X4Member.all) ++ '}' :: r) := by simp [x4_join]
        rw [tx] at h6
        obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := one k p ',' _ kk (by simp) rfl h6
        refine ⟨(none, x4_at (p ++ k.all ++ [',']) (x4_join ((k' :: l).map X4Member.all) ++ '}' :: r), (acc ++ [k.pair]).toArray), .inr ⟨?_,
          p ++ k.all ++ [','], k' :: l, acc ++ [k.pair], by simpa using h1, by simp, fun i hi => h3 i (List.mem_cons_of_mem _ hi), by rw [← h4]; simp, by rw [← h5]; simp [x4_join], by simp at h6 ⊢; omega, rfl⟩⟩
        rw [← hf]
        dsimp only
        rw [tx, s1, if_neg s6, x4_string _ _ _ _ kk.2.2.1 s5]
        simp only [except_bind_ok]
        rw [s2, if_neg s7, x4_step_small _ _ ':' (by decide), s3]
        simp only [except_bind_ok]
        rw [s4, show (x4_at (p ++ k.all) (',' :: (x4_join ((k' :: l).map X4Member.all) ++ '}' :: r))).peek (α := α) = some 44 from x4_peek_small _ _ ',' (by decide)]
        rw [x4_step_small _ _ ',' (by decide)]
        simp only [List.push_toArray]
        rfl)
  have long : ∀ l : List (X4Member α), l.length ≤ (x4_join (l.map X4Member.all)).length + 1 := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      cases l with
      | nil => simp
      | cons q l => simp [x4_join] at ih ⊢; omega
  have sm : (x4_join (({ i with before := [] } :: rest).map X4Member.all) ++ '}' :: r).length < Rs.loopFuel := by
    have := congrArg List.length hT.1
    have e2 := congrArg List.length hT.2
    simp at small this e2 ⊢; omega
  obtain ⟨q, e, h⟩ := run (List.range' [:Rs.loopFuel].start [:Rs.loopFuel].size [:Rs.loopFuel].step) (rest.length + 1) _
    ⟨a ++ ['{'] ++ i.before, { i with before := [] } :: rest, [], by simp, by simp, by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨fun c h => by simp at h, gi.2⟩
      · exact good j (by simp [hj]), by simp [X4Member.pair], by rw [hT.1, hT.2]; simp, sm, rfl⟩ (by
      have := long ({ i with before := [] } :: rest)
      rw [List.length_append] at sm
      simp [Std.Legacy.Range.size] at this sm ⊢; omega)
  rw [e]
  simp only [except_bind_ok, h]
  rfl

/-- The text `w` writes a value that holds no other one: a string, `true`, `false`, `null` or a number. -/
def X4Plain (w : List Char) (j : Json α) : Prop :=
  (∃ s b, X4Body s b ∧ w = '"' :: b ++ ['"'] ∧ j = .Str (String.ofList s)) ∨ (w = "true".toList ∧ j = .Bool) ∨ (w = "false".toList ∧ j = .Bool) ∨ (w = "null".toList ∧ j = .Null) ∨ ∃ v u, X4Number w v u ∧ j = .Number v u

/-- The text `w` writes the value `j`, lists and objects one in the other at most `n` deep, with any blanks where JSON has them (RFC 8259). -/
def X4Writes : ℕ → List Char → Json α → Prop
  | 0, w, j => X4Plain w j
  | n + 1, w, j => X4Plain w j ∨ (∃ b, X4Blanks b ∧ w = '[' :: b ++ [']'] ∧ j = .Array #[]) ∨ (∃ b, X4Blanks b ∧ w = '{' :: b ++ ['}'] ∧ j = .Object #[]) ∨
      (∃ items : List (X4Item α), items ≠ [] ∧ (∀ i ∈ items, X4Blanks i.before ∧ X4Blanks i.after ∧ X4Writes n i.text i.value) ∧ w = '[' :: x4_join (items.map X4Item.all) ++ [']'] ∧ j = .Array (items.map X4Item.value).toArray) ∨
      ∃ items : List (X4Member α), items ≠ [] ∧ (∀ i ∈ items, X4Blanks i.before ∧ X4Blanks i.mid ∧ X4Body i.key i.body ∧ X4Blanks i.item.before ∧ X4Blanks i.item.after ∧ X4Writes n i.item.text i.item.value) ∧
        w = '{' :: x4_join (items.map X4Member.all) ++ ['}'] ∧ j = .Object (items.map X4Member.pair).toArray

theorem x4_first (n : ℕ) (w : List Char) (j : Json α) (h : X4Writes n w j) : ∃ c t, w = c :: t ∧ x4_blank c = false ∧ c ≠ ']' := by
  have plain : X4Plain w j → ∃ c t, w = c :: t ∧ x4_blank c = false ∧ c ≠ ']' := by
    rintro (⟨s, b, -, rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨v, u, ⟨-, sg, ds, fr, ex, rfl, hs, hne, hd, -⟩, -⟩)
    · exact ⟨'"', _, rfl, rfl, by decide⟩
    · exact ⟨'t', _, rfl, rfl, by decide⟩
    · exact ⟨'f', _, rfl, rfl, by decide⟩
    · exact ⟨'n', _, rfl, rfl, by decide⟩
    · obtain ⟨d, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
      have d0 := x4_digit_small d (hd d (by simp))
      have dn : ∀ e : Char, (e.toNat < 48 ∨ 57 < e.toNat) → d ≠ e := fun e he q => by rw [q] at d0; omega
      have db : x4_blank d = false := by
        unfold x4_blank
        rw [beq_eq_false_iff_ne.mpr (dn ' ' (by decide)), beq_eq_false_iff_ne.mpr (dn '\t' (by decide)), beq_eq_false_iff_ne.mpr (dn '\n' (by decide)), beq_eq_false_iff_ne.mpr (dn '\r' (by decide))]; rfl
      rcases hs with rfl | rfl
      · exact ⟨d, _, rfl, db, dn ']' (by decide)⟩
      · exact ⟨'-', _, rfl, rfl, by decide⟩
  cases n with
  | zero => exact plain h
  | succ n =>
    rcases h with h | ⟨b, -, rfl, -⟩ | ⟨b, -, rfl, -⟩ | ⟨i, -, -, rfl, -⟩ | ⟨i, -, -, rfl, -⟩
    · exact plain h
    · exact ⟨'[', _, rfl, rfl, by decide⟩
    · exact ⟨'{', _, rfl, rfl, by decide⟩
    · exact ⟨'[', _, rfl, rfl, by decide⟩
    · exact ⟨'{', _, rfl, rfl, by decide⟩

theorem x4_plain (rec' : Unit → Reader.array.Cycle α) (w : List Char) (j : Json α) (h : X4Plain w j) (a r : List Char) (d : ℤ) (hr : X4Stop r) (small : (w ++ r).length < Rs.loopFuel)
    (sp : (x4_at a (w ++ r)).skip_space (α := α) = x4_at a (w ++ r)) : Reader.value.once rec' (x4_at a (w ++ r)) d = .ok (j, x4_at (a ++ w) r) := by
  unfold Reader.value.once
  dsimp only
  rw [sp]
  rcases h with ⟨s, b, hb, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨v, u, hn, rfl⟩
  · have e : '"' :: b ++ ['"'] ++ r = '"' :: b ++ '"' :: r := by simp
    have l := x4_body_long _ _ hb
    rw [e, show (x4_at a ('"' :: b ++ '"' :: r)).peek (α := α) = some 34 from x4_peek_small a (b ++ '"' :: r) '"' (by decide)]
    rw [x4_string a s b r hb (by simp at small ⊢; omega)]
    simp [Except.map]
  · have q := x4_word (α := α) a r "true" .Bool (by simp)
    rw [show (x4_at a ("true".toList ++ r)).peek (α := α) = some 116 by rw [show "true".toList = ['t', 'r', 'u', 'e'] by decide]; exact x4_peek_small a _ 't' (by decide)]
    rw [q]; rfl
  · have q := x4_word (α := α) a r "false" .Bool (by simp)
    rw [show (x4_at a ("false".toList ++ r)).peek (α := α) = some 102 by rw [show "false".toList = ['f', 'a', 'l', 's', 'e'] by decide]; exact x4_peek_small a _ 'f' (by decide)]
    rw [q]; rfl
  · have q := x4_word (α := α) a r "null" .Null (by simp)
    rw [show (x4_at a ("null".toList ++ r)).peek (α := α) = some 110 by rw [show "null".toList = ['n', 'u', 'l', 'l'] by decide]; exact x4_peek_small a _ 'n' (by decide)]
    rw [q]; rfl
  · have q := x4_number a w r v u hn hr (by simp at small; omega)
    obtain ⟨y, hy, y1⟩ : ∃ y, (x4_at a (w ++ r)).peek (α := α) = some y ∧ (y = 45 ∨ (48 ≤ y ∧ y ≤ 57)) := by
      obtain ⟨-, sg, ds, fr, ex, rfl, hs, hne, hd, -⟩ := hn
      obtain ⟨e, ds', rfl⟩ := List.exists_cons_of_ne_nil hne
      have d0 := x4_digit_small e (hd e (by simp))
      rcases hs with rfl | rfl
      · exact ⟨_, x4_peek_small a _ e d0.1, .inr (by unfold Rs.cp; omega)⟩
      · exact ⟨_, x4_peek_small a _ '-' (by decide), .inl rfl⟩
    have yd : y = 45 ∨ Rs.isDigit y = true := by
      rcases y1 with h | h
      · exact .inl h
      · exact .inr (by unfold Rs.isDigit; simp; omega)
    rw [hy]
    split
    all_goals first
      | (rename_i e; injection e with e; omega)
      | skip
    · rename_i e
      injection e with e
      subst e
      rw [if_pos yd, q]; rfl
    · rename_i e; exact absurd rfl (e _)

theorem x4_value (n : ℕ) : ∀ (w : List Char) (j : Json α), X4Writes n w j → ∀ (m : ℕ) (a b r : List Char) (d : ℤ), 2 * n ≤ m → X4Blanks b → X4Stop r → d + n ≤ 127 → (b ++ w ++ r).length < Rs.loopFuel →
    Reader.value.once (Reader.array.deep m) (x4_at a (b ++ w ++ r)) d = .ok (j, x4_at (a ++ b ++ w) r) := by
  have lead : ∀ (n : ℕ) (w : List Char) (j : Json α), X4Writes n w j → ∀ (rec' : Unit → Reader.array.Cycle α) (a b r : List Char) (d : ℤ), X4Blanks b → (b ++ w ++ r).length < Rs.loopFuel →
      Reader.value.once rec' (x4_at a (b ++ w ++ r)) d = Reader.value.once rec' (x4_at (a ++ b) (w ++ r)) d ∧ (x4_at (a ++ b) (w ++ r)).skip_space (α := α) = x4_at (a ++ b) (w ++ r) := by
    intro n w j h rec' a b r d hb hs
    obtain ⟨c, t, rfl, hc, -⟩ := x4_first n w j h
    have s1 := x4_space (α := α) a b (c :: t ++ r) hb (x4_not_blank c _ hc) (by simp at hs ⊢; omega)
    have s2 := x4_space (α := α) (a ++ b) [] (c :: t ++ r) (by simp) (x4_not_blank c _ hc) (by simp [Rs.loopFuel])
    rw [List.nil_append, List.append_nil] at s2
    rw [← List.append_assoc] at s1
    refine ⟨?_, s2⟩
    unfold Reader.value.once
    dsimp only
    rw [s1, s2]
  induction n with
  | zero =>
    intro w j h m a b r d hm hb hr hd hs
    obtain ⟨l1, l2⟩ := lead 0 w j h (Reader.array.deep m) a b r d hb hs
    rw [l1]
    exact x4_plain _ w j h _ r d hr (by simp at hs ⊢; omega) l2
  | succ n ih =>
    intro w j h m a b r d hm hb hr hd hs
    obtain ⟨l1, l2⟩ := lead (n + 1) w j h (Reader.array.deep m) a b r d hb hs
    rw [l1]
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have hs' : (w ++ r).length < Rs.loopFuel := by simp at hs ⊢; omega
    have dl : d + 1 < 128 := by push_cast at hd; omega
    have reads : ∀ i : X4Item α, X4Blanks i.before → X4Blanks i.after → X4Writes n i.text i.value → X4Reads (Reader.array.deep (m + 1)) (d + 1) i := fun i h1 h2 h3 =>
      ⟨h1, h2, fun b a r hb hr hs => ih i.text i.value h3 m a b r (d + 1) (by omega) hb hr (by push_cast at hd; omega) hs⟩
    rcases h with h | ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩ | ⟨items, ne, good, rfl, rfl⟩ | ⟨items, ne, good, rfl, rfl⟩
    · exact x4_plain _ w j h _ r d hr hs' l2
    · have t : '[' :: e ++ [']'] ++ r = '[' :: (e ++ ']' :: r) := by simp
      rw [t] at l2 ⊢
      have q : Reader.array.once (Reader.array.deep (α := α) (m + 1)) (x4_at (a ++ b) ('[' :: (e ++ ']' :: r))) (d + 1) = .ok (Json.Array #[], x4_at (a ++ b ++ ('[' :: e ++ [']'])) r) := by
        unfold Reader.array.once
        dsimp only
        rw [show Reader.enter (α := α) (x4_at (a ++ b) ('[' :: (e ++ ']' :: r))) (d + 1) = .ok () by unfold Reader.enter; rw [if_neg (by show ¬ d + 1 ≥ 128; omega)], x4_step_small _ _ '[' (by decide),
          x4_space (α := α) (a ++ b ++ ['[']) e (']' :: r) he (x4_not_blank ']' _ rfl) (by simp at hs' ⊢; omega)]
        simp only [except_bind_ok]
        rw [if_pos (show (x4_at _ (']' :: r)).peek (α := α) = some 93 from x4_peek_small _ _ ']' (by decide)), x4_step_small _ _ ']' (by decide)]
        simp
        rfl
      unfold Reader.value.once
      dsimp only
      rw [l2, show (x4_at (a ++ b) ('[' :: (e ++ ']' :: r))).peek (α := α) = some 91 from x4_peek_small _ _ '[' (by decide)]
      rw [show (Reader.array.deep (α := α) (m + 2) ()).projsync_Reader_array = Reader.array.once (Reader.array.deep (m + 1)) from rfl, q]
      simp [Except.map]
    · have t : '{' :: e ++ ['}'] ++ r = '{' :: (e ++ '}' :: r) := by simp
      rw [t] at l2 ⊢
      have q : Reader.object.once (Reader.array.deep (α := α) (m + 1)) (x4_at (a ++ b) ('{' :: (e ++ '}' :: r))) (d + 1) = .ok (Json.Object #[], x4_at (a ++ b ++ ('{' :: e ++ ['}'])) r) := by
        unfold Reader.object.once
        dsimp only
        rw [show Reader.enter (α := α) (x4_at (a ++ b) ('{' :: (e ++ '}' :: r))) (d + 1) = .ok () by unfold Reader.enter; rw [if_neg (by show ¬ d + 1 ≥ 128; omega)], x4_step_small _ _ '{' (by decide),
          x4_space (α := α) (a ++ b ++ ['{']) e ('}' :: r) he (x4_not_blank '}' _ rfl) (by simp at hs' ⊢; omega)]
        simp only [except_bind_ok]
        rw [if_pos (show (x4_at _ ('}' :: r)).peek (α := α) = some 125 from x4_peek_small _ _ '}' (by decide)), x4_step_small _ _ '}' (by decide)]
        simp
        rfl
      unfold Reader.value.once
      dsimp only
      rw [l2, show (x4_at (a ++ b) ('{' :: (e ++ '}' :: r))).peek (α := α) = some 123 from x4_peek_small _ _ '{' (by decide)]
      rw [show (Reader.array.deep (α := α) (m + 2) ()).projsync_Reader_object = Reader.object.once (Reader.array.deep (m + 1)) from rfl, q]
      simp [Except.map]
    · have q := x4_array (Reader.array.deep (m + 1)) (d + 1) dl (a ++ b) r items ne (fun i hi => reads i (good i hi).1 (good i hi).2.1 (good i hi).2.2) (fun i hi => x4_first n _ _ (good i hi).2.2) (by simp at hs' ⊢; omega)
      have t : '[' :: x4_join (items.map X4Item.all) ++ [']'] ++ r = '[' :: x4_join (items.map X4Item.all) ++ ']' :: r := by simp
      rw [t] at l2 ⊢
      unfold Reader.value.once
      dsimp only
      rw [l2, show (x4_at (a ++ b) ('[' :: x4_join (items.map X4Item.all) ++ ']' :: r)).peek (α := α) = some 91 from x4_peek_small _ (x4_join (items.map X4Item.all) ++ ']' :: r) '[' (by decide)]
      rw [show (Reader.array.deep (α := α) (m + 2) ()).projsync_Reader_array = Reader.array.once (Reader.array.deep (m + 1)) from rfl, q]
      simp [Except.map]
    · have q := x4_object (Reader.array.deep (m + 1)) (d + 1) dl (a ++ b) r items ne (fun i hi => ⟨(good i hi).1, (good i hi).2.1, (good i hi).2.2.1, reads i.item (good i hi).2.2.2.1 (good i hi).2.2.2.2.1 (good i hi).2.2.2.2.2⟩) (by simp at hs' ⊢; omega)
      have t : '{' :: x4_join (items.map X4Member.all) ++ ['}'] ++ r = '{' :: x4_join (items.map X4Member.all) ++ '}' :: r := by simp
      rw [t] at l2 ⊢
      unfold Reader.value.once
      dsimp only
      rw [l2, show (x4_at (a ++ b) ('{' :: x4_join (items.map X4Member.all) ++ '}' :: r)).peek (α := α) = some 123 from x4_peek_small _ (x4_join (items.map X4Member.all) ++ '}' :: r) '{' (by decide)]
      rw [show (Reader.array.deep (α := α) (m + 2) ()).projsync_Reader_object = Reader.object.once (Reader.array.deep (m + 1)) from rfl, q]
      simp [Except.map]

/-- Every JSON text is read as the value that it writes: strings with all their escapes, numbers, `true`, `false`, `null`, lists and objects one in the other up to 127 deep, with blanks
wherever JSON has them, before and after the value too. -/
theorem x4_parse (n : ℕ) (deep : n ≤ 127) (b w e : List Char) (j : Json α) (h : X4Writes n w j) (hb : X4Blanks b) (he : X4Blanks e) (small : (b ++ w ++ e).length < Rs.loopFuel) :
    Json.parse (α := α) (String.ofList (b ++ w ++ e)) = .ok j := by
  have hr : X4Stop e := by have := x4_stop_blank e [] he (by intro c hc; simp at hc); simpa using this
  have v := x4_value n w j h Rs.loopFuel [] b e 0 (by simp [Rs.loopFuel]; omega) hb hr (by omega) small
  have s1 := x4_space (α := α) (b ++ w) e [] he (by simp) (by simp at small ⊢; omega)
  have start : (⟨Rs.bytes (String.ofList (b ++ w ++ e)), String.ofList (b ++ w ++ e), 0⟩ : Reader) = x4_at [] (b ++ w ++ e) := rfl
  unfold Json.parse Reader.value
  dsimp only
  rw [start, v]
  simp only [except_bind_ok, List.nil_append]
  rw [List.append_nil] at s1
  rw [s1, if_neg]
  · rfl
  · rw [not_not]
    unfold x4_at
    dsimp only
    rw [← x4_len, ← Array.length_toList, x4_bytes, String.toList_ofList, List.append_nil]
    rfl

/-! ## The list of the files -/

theorem x4_member (l : List (String × Json α)) (once : (l.map Prod.fst).Nodup) (key : String) :
    (∀ v, (key, v) ∈ l → member l.toArray key = some v) ∧ ((∀ v, (key, v) ∉ l) → member l.toArray key = none) := by
  unfold member
  rw [List.reverse_toArray, List.find?_toArray]
  constructor
  · intro v hv
    cases h : l.reverse.find? (fun x => match x with | (name, _) => decide (name = key)) with
    | none =>
      have := List.find?_eq_none.mp h (key, v) (List.mem_reverse.mpr hv)
      simp at this
    | some p =>
      have h1 := List.find?_some h
      have h2 := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
      obtain ⟨k, w⟩ := p
      obtain rfl : k = key := by simpa using h1
      have : (k, w) = (k, v) := List.inj_on_of_nodup_map once h2 hv rfl
      simpa using this
  · intro hv
    rw [List.find?_eq_none.mpr]
    · rfl
    · rintro ⟨k, w⟩ hk
      have := List.mem_reverse.mp hk
      simp only [decide_eq_true_eq]
      rintro rfl
      exact hv w this

/-- The key has this text, or the object has no such key. -/
def X4Text (props : List (String × Json α)) (key : String) (t : Option String) : Prop :=
  (∃ x, t = some x ∧ (key, .Str x) ∈ props) ∨ (t = none ∧ ∀ v, (key, v) ∉ props)

/-- The GeoJSON value `j` tells of the file `e`: its properties, in any order and among any others, hold the name and what is known of the others; no key is there twice. -/
def X4File (j : Json α) (e : Entry α) : Prop :=
  ∃ fm props : List (String × Json α), j = .Object fm.toArray ∧ (fm.map Prod.fst).Nodup ∧ ("properties", .Object props.toArray) ∈ fm ∧ (props.map Prod.fst).Nodup ∧ ("name", .Str e.name) ∈ props ∧
    X4Text props "source_id" e.source_id ∧ X4Text props "area_of_use" e.area_of_use ∧ X4Text props "version_added" e.version_added ∧ X4Text props "version_removed" e.version_removed ∧
    ((∃ v, ("file_size", .Number v (some e.file_size)) ∈ props) ∨ (e.file_size = 0 ∧ ∀ v, ("file_size", v) ∉ props)) ∧
    ((∃ g, ("geometry", g) ∈ fm ∧ e.geometry = geometry_of (some g)) ∨ (e.geometry = .Absent ∧ ∀ v, ("geometry", v) ∉ fm))

theorem x4_entry (j : Json α) (e : Entry α) (h : X4File j e) : entry_of j = some e := by
  obtain ⟨fm, props, rfl, n1, hp, n2, hn, h1, h2, h3, h4, h5, h6⟩ := h
  have text : ∀ key t, X4Text props key t → (match member props.toArray key with | some (Json.Str text) => some text | _ => none) = t := by
    rintro key t (⟨x, rfl, hx⟩ | ⟨rfl, hx⟩)
    · rw [(x4_member props n2 key).1 _ hx]
    · rw [(x4_member props n2 key).2 hx]
  have size : (match member props.toArray "file_size" with | some (Json.Number _ (some size)) => size | _ => (0 : ℤ)) = e.file_size := by
    rcases h5 with ⟨v, hv⟩ | ⟨h0, hv⟩
    · rw [(x4_member props n2 _).1 _ hv]
    · rw [(x4_member props n2 _).2 hv, h0]
  have geo : geometry_of (member fm.toArray "geometry") = e.geometry := by
    rcases h6 with ⟨g, hg, h0⟩ | ⟨h0, hv⟩
    · rw [(x4_member fm n1 _).1 _ hg, h0]
    · rw [(x4_member fm n1 _).2 hv, h0]; rfl
  unfold entry_of
  simp only [(x4_member fm n1 _).1 _ hp, (x4_member props n2 _).1 _ hn, Option.bind_eq_bind, Option.bind_some]
  obtain ⟨name, source_id, area_of_use, file_size, version_added, version_removed, geometry⟩ := e
  simp only [Option.some.injEq, Entry.mk.injEq, true_and]
  exact ⟨text _ _ h1, text _ _ h2, size, text _ _ h3, text _ _ h4, geo⟩

/-- The list of the files that a GeoJSON text writes is the list read: the files of its `features`, all of them and in order, each with its name, its size, its source, its area of use, its versions and the area of its geometry,
in whatever order the keys come, with whatever other keys, and however the text is laid out. -/
theorem x4_index (n : ℕ) (deep : n ≤ 127) (b w e : List Char) (members : List (String × Json α)) (features : List (Json α)) (files : List (Entry α)) (h : X4Writes n w (.Object members.toArray))
    (hb : X4Blanks b) (he : X4Blanks e) (small : (b ++ w ++ e).length < Rs.loopFuel) (once : (members.map Prod.fst).Nodup) (hf : ("features", .Array features.toArray) ∈ members) (each : List.Forall₂ X4File features files) :
    Index.parse (α := α) (String.ofList (b ++ w ++ e)) = .ok ⟨files.toArray⟩ := by
  have fl : features.filterMap entry_of = files := by
    clear hf h
    induction each with
    | nil => rfl
    | cons h _ ih => rw [List.filterMap_cons_some (x4_entry _ _ h), ih]
  unfold Index.parse
  rw [x4_parse n deep b w e _ h hb he small]
  simp only [Except.mapError, except_bind_ok, (x4_member members once _).1 _ hf]
  rw [List.filterMap_toArray, fl]
  rfl

end ProjModel.X4Json

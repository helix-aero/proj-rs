import ProjProofs.Reals
import ProjModel.Gen.bin.serve

/-! # The texts `proj-rs serve` reads and writes -/

namespace ProjModel

open Gen.bin.serve

private theorem u4_text_loop {β σ : Type} (f : β → σ → Id (ForInStep σ)) (g : σ → β → σ) (h : ∀ a s, f a s = ForInStep.yield (g s a)) (l : Array β) (s : σ) :
    forIn (m := Id) l s f = l.toList.foldl g s := by
  simp only [← Array.forIn_toList]
  induction l.toList generalizing s with
  | nil => rfl
  | cons a l ih => simp only [List.forIn_cons, bind, h, List.foldl_cons]; exact ih _

private theorem u4_text_join {β : Type} (t : β → String) : ∀ (l : List β) (s : String), l.foldl (fun s c => s ++ t c) s = s ++ String.join (l.map t) := by
  intro l
  induction l with
  | nil => intro s; apply String.toList_inj.mp; simp
  | cons c l ih => intro s; rw [List.foldl_cons, ih]; apply String.toList_inj.mp; simp

variable {α : Type} [Num α]

/-! ## JSON strings -/

/-- How `js` writes one character. -/
def u4_escape (c : Char) : String :=
  if c = '"' then "\\\"" else if c = '\\' then "\\\\" else if c = '\n' then "\\n" else if c = '\r' then "\\r" else if c = '\t' then "\\t"
  else if c.toNat < 32 then "\\u" ++ Rs.padLeft 4 '0' (String.ofList (Nat.toDigits 16 c.toNat)) else String.singleton c

/-- The value of a hexadecimal digit in lower case. -/
def u4_hex (c : Char) : ℕ := if c.toNat < 58 then c.toNat - 48 else c.toNat - 87

/-- A reader of JSON strings, from the character after the first quote: the text, when the closing quote is the last character. -/
def u4_unescape : List Char → Option (List Char)
  | ['"'] => some []
  | '\\' :: 'u' :: a :: b :: c :: d :: l => (u4_unescape l).map (Char.ofNat (4096 * u4_hex a + 256 * u4_hex b + 16 * u4_hex c + u4_hex d) :: ·)
  | '\\' :: c :: l => (u4_unescape l).map ((if c = 'n' then '\n' else if c = 'r' then '\r' else if c = 't' then '\t' else c) :: ·)
  | c :: l => if c = '"' then none else (u4_unescape l).map (c :: ·)
  | [] => none

private theorem u4_four : ∀ n < 32, (("\\u" ++ Rs.padLeft 4 '0' (String.ofList (Nat.toDigits 16 n))).toList = ['\\', 'u', '0', '0', (if n < 16 then '0' else '1'), (Nat.digitChar (n % 16))]) ∧
    4096 * u4_hex '0' + 256 * u4_hex '0' + 16 * u4_hex (if n < 16 then '0' else '1') + u4_hex (Nat.digitChar (n % 16)) = n := by decide

private theorem u4_escape_back (c : Char) (l : List Char) : u4_unescape ((u4_escape c).toList ++ l) = (u4_unescape l).map (c :: ·) := by
  unfold u4_escape
  split
  · next h => subst h; rfl
  split
  · next h => subst h; rfl
  split
  · next h => subst h; rfl
  split
  · next h => subst h; rfl
  split
  · next h => subst h; rfl
  split
  · next h =>
    obtain ⟨h1, h2⟩ := u4_four _ h
    rw [h1]
    simp only [List.cons_append, List.nil_append]
    rw [u4_unescape, h2, Char.ofNat_toNat]
  · next h1 h2 _ _ _ _ =>
    simp only [String.toList_singleton, List.cons_append, List.nil_append]
    rw [u4_unescape.eq_def]
    split
    · next e => cases e; exact absurd rfl h1
    · next e => cases e; exact absurd rfl h2
    · next e => cases e; exact absurd rfl h2
    · next e => cases e; rw [ite_eq_right h1]
    · next e => cases e

/-- `js` writes a JSON string: each character escaped where it must be, between quotes. A JSON reader gives the text back, and no control character is left in it. -/
theorem u4_serve_js (text : String) :
    js (α := α) text = "\"" ++ String.join (text.toList.map u4_escape) ++ "\"" ∧
    u4_unescape ((js (α := α) text).toList.drop 1) = some text.toList ∧ ∀ c ∈ (js (α := α) text).toList, 32 ≤ c.toNat := by
  have eq : js (α := α) text = "\"" ++ String.join (text.toList.map u4_escape) ++ "\"" := by
    unfold js
    simp only [Id.run, pure, bind]
    rw [u4_text_loop _ (fun (s : String) c => s ++ u4_escape c), u4_text_join]
    · apply String.toList_inj.mp; simp [Rs.chars]
    · intro c s
      unfold u4_escape
      split
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · next h1 h2 h3 h4 h5 =>
        have h1 : ¬ c = '"' := h1
        have h2 : ¬ c = '\\' := h2
        have h3 : ¬ c = '\n' := h3
        have h4 : ¬ c = '\r' := h4
        have h5 : ¬ c = '\t' := h5
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
        have e : (Rs.cp c < 32) ↔ c.toNat < 32 := by unfold Rs.cp; omega
        by_cases k : c.toNat < 32
        · rw [ite_eq_left (e.mpr k), ite_eq_left k]; rfl
        · rw [ite_eq_right (fun q => k (e.mp q)), ite_eq_right k]; congr 1
  refine ⟨eq, ?_, ?_⟩
  · rw [eq]
    have : ∀ l : List Char, u4_unescape ((String.join (l.map u4_escape)).toList ++ ['"']) = some l := by
      intro l
      induction l with
      | nil => rfl
      | cons c l ih => rw [List.map_cons, String.join_cons, String.toList_append, List.append_assoc, u4_escape_back, ih]; rfl
    simpa using this text.toList
  · rw [eq]
    intro c hc
    simp only [String.toList_append, String.toList_join, List.mem_append, List.mem_flatMap, List.mem_map] at hc
    rcases hc with (hc | ⟨l, ⟨x, -, rfl⟩, hc⟩) | hc
    · rw [show c = '"' by simpa using hc]; decide
    · unfold u4_escape at hc
      split at hc
      · simp at hc; rcases hc with rfl | rfl <;> decide
      split at hc
      · simp at hc; rcases hc with rfl | rfl <;> decide
      split at hc
      · simp at hc; rcases hc with rfl | rfl <;> decide
      split at hc
      · simp at hc; rcases hc with rfl | rfl <;> decide
      split at hc
      · simp at hc; rcases hc with rfl | rfl <;> decide
      split at hc
      · next h =>
        have digit : ∀ m < 16, 32 ≤ (Nat.digitChar m).toNat := by decide
        rw [(u4_four _ h).1] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · split <;> decide
        · exact digit _ (Nat.mod_lt _ (by omega))
      · next h => rw [show c = x by simpa using hc]; omega
    · rw [show c = '"' by simpa using hc]; decide

/-! ## Header values -/

/-- The bytes a header value keeps: letters, digits and `-_.~`. -/
def u4_plain (b : Int) : Bool := Rs.isAlnum b || b == 45 || b == 95 || b == 46 || b == 126

theorem u4_serve_header_value (text : String) : header_value (α := α) text =
    String.join ((Rs.bytes text).toList.map fun b => if u4_plain b = true then String.singleton (Char.ofNat b.toNat)
      else "%" ++ Rs.padLeft 2 '0' (String.ofList ((Nat.toDigits 16 b.toNat).map Char.toUpper))) ∧
    ∀ c ∈ (header_value (α := α) text).toList, c = '%' ∨ u4_plain c.toNat = true := by
  have eq : header_value (α := α) text = String.join ((Rs.bytes text).toList.map fun b => if u4_plain b = true then String.singleton (Char.ofNat b.toNat)
      else "%" ++ Rs.padLeft 2 '0' (String.ofList ((Nat.toDigits 16 b.toNat).map Char.toUpper))) := by
    unfold header_value
    simp only [Id.run, pure, bind]
    rw [u4_text_loop _ (fun (s : String) b => s ++ if u4_plain b = true then String.singleton (Char.ofNat b.toNat)
      else "%" ++ Rs.padLeft 2 '0' (String.ofList ((Nat.toDigits 16 b.toNat).map Char.toUpper))), u4_text_join]
    · apply String.toList_inj.mp; simp
    · intro b s
      have h : (Rs.isAlnum b = true ∨ (#[(45 : Int), 95, 46, 126].contains b) = true) ↔ u4_plain b = true := by
        simp [u4_plain]; tauto
      by_cases k : u4_plain b = true
      · rw [ite_eq_left (h.mpr k), ite_eq_left k]; congr 1
      · rw [ite_eq_right (fun q => k (h.mp q)), ite_eq_right k]
  refine ⟨eq, ?_⟩
  rw [eq]
  have byte : ∀ b ∈ (Rs.bytes text).toList, ∃ n : ℕ, n < 256 ∧ b = n := by
    intro b hb
    simp only [Rs.bytes, Array.toList_map, List.mem_map] at hb
    obtain ⟨x, -, rfl⟩ := hb
    exact ⟨x.toNat, x.toNat_lt, rfl⟩
  have each : ∀ n < 256, ∀ c ∈ (if u4_plain ((n : ℕ) : Int) = true then String.singleton (Char.ofNat ((n : ℕ) : Int).toNat)
      else "%" ++ Rs.padLeft 2 '0' (String.ofList ((Nat.toDigits 16 ((n : ℕ) : Int).toNat).map Char.toUpper))).toList, c = '%' ∨ u4_plain c.toNat = true := by
    have digit : ∀ m < 16, u4_plain ((Nat.digitChar m).toUpper).toNat = true := by decide
    have all : ∀ n < 256, ∀ c ∈ (Nat.toDigits 16 n).map Char.toUpper, u4_plain c.toNat = true := by
      intro n hn c hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      rw [Nat.toDigits_eq_ite (by omega)] at hx
      split at hx
      · next q => rw [List.mem_singleton.mp hx]; exact digit _ q
      · rcases List.mem_append.mp hx with hx | hx
        · rw [Nat.toDigits_eq_ite (by omega), ite_eq_left (by omega)] at hx
          rw [List.mem_singleton.mp hx]; exact digit _ (by omega)
        · rw [List.mem_singleton.mp hx]; exact digit _ (Nat.mod_lt _ (by omega))
    have keep : ∀ a < 16, ∀ b < 16, (Char.ofNat (16 * a + b)).toNat = 16 * a + b := by decide
    intro n hn c hc
    have h1 := all n hn
    have h2 := keep (n / 16) (by omega) (n % 16) (by omega)
    rw [Nat.div_add_mod] at h2
    split at hc
    · next k =>
      have : c = Char.ofNat n := by simpa using hc
      rw [this, h2]; exact .inr k
    · rw [String.toList_append, List.mem_append] at hc
      rcases hc with hc | hc
      · exact .inl (by simpa using hc)
      · simp only [Rs.padLeft, String.toList_append, String.toList_ofList, List.mem_append] at hc
        rcases hc with hc | hc
        · rw [List.eq_of_mem_replicate hc]; exact .inr (by decide)
        · exact .inr (h1 c hc)
  intro c hc
  rw [String.toList_join, List.mem_flatMap] at hc
  obtain ⟨l, hl, hc⟩ := hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
  obtain ⟨n, hn, rfl⟩ := byte b hb
  exact each n hn c hc

/-! ## The query -/

/-- The byte two characters write in base 16; a sign is no digit. -/
def u4_byte (a b : Int) : Option Int := ((Rs.fromUtf8 #[a, b]).toOption.filter fun h => !(Rs.startsWith h (Rs.pChar '+'))).bind fun h => (Rs.parseRadix 0 (2 ^ 8 - 1) h 16).toOption

/-- What `percent_decode` makes of its bytes: `%` and two characters that give a byte are this byte, `+` is a space, another byte is itself. -/
def u4_unpercent : List Int → List Int
  | [] => []
  | 37 :: a :: b :: l => match u4_byte a b with
    | some v => v :: u4_unpercent l
    | none => 37 :: u4_unpercent (a :: b :: l)
  | c :: l => (if c = 43 then 32 else c) :: u4_unpercent l

private theorem u4_unpercent_other (c : Int) (l : List Int) (h : c ≠ 37 ∨ l.length < 2) :
    u4_unpercent (c :: l) = (if c = 43 then 32 else c) :: u4_unpercent l := by
  rw [u4_unpercent.eq_def]
  split
  · next e => cases e
  · next e => cases e; rcases h with h | h; exact absurd rfl h; simp at h
  · next e => cases e; rfl

private def u4_text_run {σ : Type} (f : σ → ForInStep σ) : ℕ → σ → σ
  | 0, s => s
  | n + 1, s => match f s with
    | .done t => t
    | .yield t => u4_text_run f n t

private theorem u4_text_range {σ : Type} (f : σ → ForInStep σ) (n : ℕ) (s : σ) :
    (forIn (m := Id) [0:n] s fun _ s => f s) = u4_text_run f n s := by
  have list : ∀ (l : List ℕ) (s : σ), (forIn (m := Id) l s fun _ s => f s) = u4_text_run f l.length s := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons a l ih =>
      intro s
      simp only [List.forIn_cons, bind, List.length_cons, u4_text_run]
      cases h : f s with
      | done t => rfl
      | yield t => exact ih t
  rw [Std.Legacy.Range.forIn_eq_forIn_range', list]
  simp [Std.Legacy.Range.size]

/-- The bytes of a query value are read once, from the left. The text is what the bytes write in UTF-8. -/
theorem u4_serve_percent_decode (text : String) (small : (Rs.bytes text).size ≤ 1000000) :
    percent_decode (α := α) text = Rs.fromUtf8Lossy (u4_unpercent (Rs.bytes text).toList).toArray := by
  unfold percent_decode
  simp only [Id.run, pure, bind]
  generalize Rs.bytes text = bytes at *
  rw [u4_text_range]
  generalize hF : u4_text_run _ Rs.loopFuel _ = r
  suffices h : r.1.toList = u4_unpercent bytes.toList by rw [← h]
  rw [← hF]
  have go : ∀ (F : Array Int × Int → ForInStep (Array Int × Int)),
      (∀ (out : Array Int) (p : ℕ), bytes.size ≤ p → ∃ t, F (out, (p : Int)) = .done t ∧ t.1 = out) →
      (∀ (out : Array Int) (p : ℕ), p < bytes.size → ∃ v q, F (out, (p : Int)) = .yield (out.push v, ((q : ℕ) : Int)) ∧ p < q ∧ q ≤ bytes.size ∧
        u4_unpercent (bytes.toList.drop p) = v :: u4_unpercent (bytes.toList.drop q)) →
      ∀ (n p : ℕ) (out : Array Int), p ≤ bytes.size → bytes.size ≤ p + n → (u4_text_run F n (out, (p : Int))).1.toList = out.toList ++ u4_unpercent (bytes.toList.drop p) := by
    intro F f1 f2 n
    induction n with
    | zero =>
      intro p out h1 h2
      rw [List.drop_eq_nil_of_le (by simpa using h2)]; simp [u4_text_run, u4_unpercent]
    | succ n ih =>
      intro p out h1 h2
      rcases Nat.lt_or_ge p bytes.size with q | q
      · obtain ⟨v, k, a, b1, b2, c⟩ := f2 out p q
        have e : u4_text_run F (n + 1) (out, (p : Int)) = u4_text_run F n (out.push v, (k : Int)) := by simp only [u4_text_run, a]
        rw [e, ih k _ b2 (by omega), c]; simp
      · obtain ⟨t, a, b⟩ := f1 out p q
        have e : u4_text_run F (n + 1) (out, (p : Int)) = t := by simp only [u4_text_run, a]
        rw [e, b, List.drop_eq_nil_of_le (by simpa using q)]; simp [u4_unpercent]
  refine (go _ ?_ ?_ Rs.loopFuel 0 #[] (by omega) (by unfold Rs.loopFuel; omega)).trans (by simp)
  · intro out p h
    have : ¬ ((p : Int) < Int.ofNat bytes.size) := by simp; omega
    simp only [this, not_false_eq_true, ite_true]
    exact ⟨_, rfl, rfl⟩
  · intro out p h
    have h0 : ¬ ¬ ((p : Int) < Int.ofNat bytes.size) := by simp; omega
    have d0 : bytes.toList.drop p = bytes[p] :: bytes.toList.drop (p + 1) := by rw [List.drop_eq_getElem_cons (by simpa using h)]; simp
    have i0 : Rs.idx bytes (p : Int) = bytes[p] := by simp [Rs.idx, h]
    simp only [h0, ite_false, i0]
    by_cases k : bytes[p] = 37 ∧ p + 2 < bytes.size
    · obtain ⟨k1, k2⟩ := k
      have d1 : bytes.toList.drop (p + 1) = bytes[p + 1] :: bytes[p + 2] :: bytes.toList.drop (p + 3) := by
        rw [List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]; simp
      have sl : Rs.slice bytes ((p : Int) + 1) ((p : Int) + 3) = #[bytes[p + 1], bytes[p + 2]] := by
        apply Array.ext
        · simp [Rs.slice]; omega
        · intro j h1 h2
          have : j = 0 ∨ j = 1 := by simp at h2; omega
          rcases this with rfl | rfl <;> simp [Rs.slice, Array.getElem_extract]
      have c2 : ((p : Int) + 2 < Int.ofNat bytes.size) := by simp; omega
      have hx : (((if (decide (bytes[p] = 37) && decide ((p : Int) + 2 < Int.ofNat bytes.size)) = true then some (Rs.fromUtf8 (Rs.slice bytes ((p : Int) + 1) ((p : Int) + 3))).toOption else none).join.filter (fun h => !(Rs.startsWith h (Rs.pChar '+')))).bind
          fun h => (Rs.parseRadix 0 (2 ^ 8 - 1) h 16).toOption) = u4_byte bytes[p + 1] bytes[p + 2] := by
        rw [sl]; simp only [k1, c2, decide_true, Bool.and_self, ite_true]; rfl
      simp only [hx]
      rw [d0, k1, d1, u4_unpercent]
      cases hb : u4_byte bytes[p + 1] bytes[p + 2] with
      | some v => exact ⟨v, p + 3, by simp only [Nat.cast_add]; rfl, by omega, by omega, rfl⟩
      | none => exact ⟨37, p + 1, by simp only [Nat.cast_add]; rfl, by omega, by omega, by rw [d1]⟩
    · have hx : (((if (decide (bytes[p] = 37) && decide ((p : Int) + 2 < Int.ofNat bytes.size)) = true then some (Rs.fromUtf8 (Rs.slice bytes ((p : Int) + 1) ((p : Int) + 3))).toOption else none).join.filter (fun h => !(Rs.startsWith h (Rs.pChar '+')))).bind
          fun h => (Rs.parseRadix 0 (2 ^ 8 - 1) h 16).toOption) = none := by
        have : (decide (bytes[p] = 37) && decide ((p : Int) + 2 < Int.ofNat bytes.size)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          by_cases e : bytes[p] = 37
          · exact .inr (by simp; omega)
          · exact .inl e
        rw [this]; rfl
      simp only [hx]
      rw [d0, u4_unpercent_other _ _ (by
        by_cases e : bytes[p] = 37
        · exact .inr (by simp; omega)
        · exact .inl e)]
      by_cases e : bytes[p] = 43
      · rw [ite_eq_left e, e]; exact ⟨32, p + 1, rfl, by omega, by omega, rfl⟩
      · rw [ite_eq_right e]
        refine ⟨bytes[p], p + 1, ?_, by omega, by omega, rfl⟩
        split
        · next q => cases q
        · next q => exact absurd (congrArg Prod.fst q) e
        · next q => cases q; rfl

/-- `%+5` is not a byte: the three characters stay, `+` for a space; `%2B` is the sign. -/
theorem u4_serve_percent_sign : u4_byte 43 53 = none ∧ u4_unpercent [37, 43, 53] = [37, 32, 53] ∧ u4_unpercent [37, 50, 66] = [43] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

private theorem u4_put_get (m : Array (String × String)) (k v q : String) : Rs.mapGet (Rs.mapPut none m k v) q = if q = k then some v else Rs.mapGet m q := by
  have had : ∀ l : List (String × String), l.any (·.1 == k) = true → ((l.map fun e => if e.1 == k then (e.1, v) else e).find? (·.1 == q)).map (·.2) =
      if q = k then some v else (l.find? (·.1 == q)).map (·.2) := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons e l ih =>
      intro h
      obtain ⟨a, b⟩ := e
      by_cases h1 : a = k <;> by_cases h2 : a = q
      · subst h1; subst h2; simp
      · subst h1
        have h2' : ¬ q = a := fun z => h2 z.symm
        by_cases more : l.any (·.1 == a) = true
        · have := ih more; simp [h2, h2'] at this ⊢; exact this
        · have same : l.map (fun e => if e.1 == a then (e.1, v) else e) = l := by
            conv_rhs => rw [← List.map_id l]
            apply List.map_congr_left
            intro e he
            have : ¬ (e.1 == a) = true := fun z => more (List.any_eq_true.mpr ⟨e, he, z⟩)
            simp [this]
          rw [List.map_cons, same]; simp [h2, h2']
      · subst h2; simp [h1]
      · have more : l.any (·.1 == k) = true := by simpa [h1] using h
        have := ih more; simp [h1, h2] at this ⊢; exact this
  unfold Rs.mapPut Rs.mapHas Rs.mapGet
  simp only [← Array.any_toList, ← Array.find?_toList]
  split
  · next h => rw [Array.toList_map]; exact had _ h
  · next h =>
    simp only [Array.toList_push, List.find?_append]
    by_cases e : q = k
    · subst e
      have : m.toList.find? (·.1 == q) = none := by
        rw [List.find?_eq_none]; intro x hx z; exact h (List.any_eq_true.mpr ⟨x, hx, z⟩)
      simp [this]
    · have : ¬ k = q := fun z => e z.symm
      simp [e, this]

/-- The parameters of a query. Between two `&` a parameter is `key=value`, or a key alone with an empty value; one without a key is left out. Key and value are decoded.
A key that comes twice has its last value. -/
theorem u4_serve_parse_query (query k : String) :
    let parts := ((Rs.split query (Rs.pChar '&')).toList.map fun s => (Rs.splitOnce s (Rs.pChar '=')).getD (s, "")).filter fun p => !p.1.isEmpty
    Rs.mapGet (parse_query (α := α) query) k = ((parts.map fun p => (percent_decode (α := α) p.1, percent_decode (α := α) p.2)).reverse.find? fun p => p.1 == k).map (·.2) := by
  intro parts
  have go : ∀ (l : List (String × String)) (m : Array (String × String)), Rs.mapGet (l.foldl (fun m x => Rs.mapPut none m x.1 x.2) m) k =
      ((l.reverse.find? fun p => p.1 == k).map (·.2)).or (Rs.mapGet m k) := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons x l ih =>
      intro m
      rw [List.foldl_cons, ih, u4_put_get, List.reverse_cons, List.find?_append]
      cases l.reverse.find? (fun p => p.1 == k) with
      | some y => simp
      | none => by_cases e : k = x.1
                · simp [e]
                · have : ¬ x.1 = k := fun z => e z.symm
                  simp [e, this]
  unfold parse_query
  rw [← Array.foldl_toList, go]
  simp only [Array.toList_map, Array.toList_filter, parts]
  simp [Rs.mapGet]

/-! ## Numbers -/

/-- A finite number is written as it reads back, another one as `null`; a count beyond 32 bits is the greatest of 32 bits; milliseconds are written as a number; a word of the search is in lower case. -/
theorem u4_serve_numbers (v : α) (n : Int) (p : Array (String × String)) (b : Gen.api.crs.BBox α) :
    num v = (if Num.isFinite v = true then Num.disp v else "null") ∧ millis (α := α) n = num (Num.ofInt n / (1000.0 : α) * 1.0e3) ∧
    ((0 ≤ n ∧ n ≤ 2 ^ 32 - 1 → num_f64 (α := α) n = Num.ofInt n) ∧ (¬ (0 ≤ n ∧ n ≤ 2 ^ 32 - 1) → num_f64 (α := α) n = Num.ofInt (2 ^ 32 - 1))) ∧
    words_of (α := α) p = Rs.words (((Rs.mapGet p "q").map Rs.lower).getD "") ∧
    bbox_json (none : Option (Gen.api.crs.BBox α)) = "null" ∧ bbox_json (some b) = "[" ++ num b.west ++ "," ++ num b.south ++ "," ++ num b.east ++ "," ++ num b.north ++ "]" := by
  refine ⟨rfl, rfl, ⟨fun h => ?_, fun h => ?_⟩, ?_, rfl, rfl⟩
  · unfold num_f64; rw [ite_eq_left h]; rfl
  · unfold num_f64; rw [ite_eq_right h]; rfl
  · unfold words_of; simp

/-- A box is read exactly when its four sides are numbers. -/
theorem u4_serve_bbox_param (p : Array (String × String)) (b : Gen.api.crs.BBox α) :
    let f := fun k => (Rs.mapGet p k).bind fun v => (Rs.parseF v : Except Unit α).toOption
    bbox_param p = some b ↔ ∃ w s e n, f "west" = some w ∧ f "south" = some s ∧ f "east" = some e ∧ f "north" = some n ∧ b = Gen.api.crs.BBox.new w s e n := by
  intro f
  unfold bbox_param
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, f]
  constructor
  · rintro ⟨w, h1, s, h2, e, h3, n, h4, h5⟩; exact ⟨w, s, e, n, h1, h2, h3, h4, h5.symm⟩
  · rintro ⟨w, s, e, n, h1, h2, h3, h4, h5⟩; exact ⟨w, h1, s, h2, e, h3, n, h4, h5.symm⟩

/-- A number as a person types it: the trimmed text, else the same with `.` for each `,`. It is finite. -/
theorem u4_serve_number (text : String) : number (α := α) text = ((Rs.parseF (Rs.trim text) : Except Unit α).toOption.or
      (Rs.parseF (Rs.replace (Rs.trim text) (Rs.pChar ',') ".") : Except Unit α).toOption).filter (fun v => Num.isFinite v) ∧
    ∀ v : α, number text = some v → Num.isFinite v = true := by
  refine ⟨rfl, fun v h => ?_⟩
  unfold number at h
  rw [Option.filter_eq_some_iff] at h
  exact h.2

/-- A coordinate that reads as a number is this number. Any other one that is taken was read to its last byte by `dmstor`, gives a finite angle, and is written in degrees. -/
theorem u4_serve_angle (text : String) (v : α) :
    (number text = some v → angle text = some v) ∧
    (angle text = some v → number text = some v ∨ (number (α := α) text = none ∧ ∃ (s : String) (r : α), Gen.dms.dmstor_with_end (Rs.bytes s) = (r, Rs.slen s) ∧ Num.isFinite r = true ∧ v = Rs.toDegrees r)) := by
  constructor
  · intro h
    unfold angle Id.run
    split
    · next w hw => rw [h] at hw; cases hw; exact rfl
    · next q => exact absurd h (q v)
  · intro h
    unfold angle Id.run at h
    split at h
    · next w hw => cases h; exact .inl hw
    · next hn =>
      have hn : number (α := α) text = none := by
        cases k : number (α := α) text with
        | none => rfl
        | some w => exact absurd k (hn w)
      refine .inr ⟨hn, ?_⟩
      have fin : ∀ s : String, (if (decide ((Gen.dms.dmstor_with_end (α := α) (Rs.bytes s)).2 = Rs.slen s) && Num.isFinite (Gen.dms.dmstor_with_end (α := α) (Rs.bytes s)).1) = true
          then some (Rs.toDegrees (Gen.dms.dmstor_with_end (α := α) (Rs.bytes s)).1) else none) = some v → ∃ (s : String) (r : α), Gen.dms.dmstor_with_end (Rs.bytes s) = (r, Rs.slen s) ∧ Num.isFinite r = true ∧ v = Rs.toDegrees r := by
        intro s h
        split at h
        · next k =>
          rw [Bool.and_eq_true, decide_eq_true_eq] at k
          cases h
          exact ⟨s, _, Prod.ext rfl k.1, k.2, rfl⟩
        · cases h
      extract_lets s jp1 jp2 at h
      clear_value s
      have f1 : ∀ s, jp1 () s = some v → ∃ (s : String) (r : α), Gen.dms.dmstor_with_end (Rs.bytes s) = (r, Rs.slen s) ∧ Num.isFinite r = true ∧ v = Rs.toDegrees r :=
        fun s h => by
          unfold jp1 at h
          by_cases g : has_unsigned_group (α := α) s = true
          · replace h := (ite_eq_left g).symm.trans h
            cases h
          · replace h := (ite_eq_right g).symm.trans h
            exact fin (Rs.replace s (Rs.pChar ' ') "") h
      clear_value jp1
      have f2 : ∀ s, jp2 () s = some v → ∃ (s : String) (r : α), Gen.dms.dmstor_with_end (Rs.bytes s) = (r, Rs.slen s) ∧ Num.isFinite r = true ∧ v = Rs.toDegrees r := by
        intro s h
        unfold jp2 at h
        generalize hB : Rs.contains s (Rs.pAny _) = B at h
        clear hB
        cases B
        · replace h := (ite_eq_left (by decide : ¬ (false = true))).symm.trans h
          have f3 : ∀ (g m : String), (let parts := Rs.words g
              if parts.isEmpty = true ∨ Int.ofNat parts.size > 3 then pure none
              else jp1 () (Rs.join ((parts.zip #["d", "'", "\""]).map fun x => x.1 ++ x.2) "" ++ m) : Id (Option α)) = some v → ∃ (s : String) (r : α), Gen.dms.dmstor_with_end (Rs.bytes s) = (r, Rs.slen s) ∧ Num.isFinite r = true ∧ v = Rs.toDegrees r := by
            intro g m h
            extract_lets parts at h
            clear_value parts
            by_cases d : parts.isEmpty = true ∨ Int.ofNat parts.size > 3
            · replace h := (ite_eq_left d).symm.trans h
              cases h
            · replace h := (ite_eq_right d).symm.trans h
              exact f1 _ h
          cases hb : (Rs.chars s).back? with
          | none => simp only [hb] at h; exact f3 _ _ h
          | some c =>
            simp only [hb] at h
            generalize Rs.contains (HEMISPHERES (α := α)) _ = B at h
            cases B
            · exact f3 _ _ h
            · exact f3 _ _ h
        · replace h := (ite_eq_right (by decide : ¬ ¬ (true = true))).symm.trans h
          exact f1 _ h
      split at h
      · exact f2 _ h
      · exact f2 _ h

/-- The undulation is rounded to the centimetre. -/
theorem u4_serve_undulation (z : ℝ) : |undulation z - z| ≤ 0.005 ∧ ∃ k : ℤ, undulation z = k / 100 := by
  have e : undulation z = Real'.round (z * 100) / 100 := by
    unfold undulation
    show (Real'.round (z * (100.0 : ℝ)) / (100.0 : ℝ) : ℝ) = _
    norm_num
  rw [e]
  unfold Real'.round
  split
  · refine ⟨?_, _, rfl⟩
    have h1 := Int.floor_le (z * 100 + 1 / 2)
    have h2 := Int.lt_floor_add_one (z * 100 + 1 / 2)
    rw [abs_le]; constructor <;> linarith
  · refine ⟨?_, _, rfl⟩
    have h1 := Int.le_ceil (z * 100 - 1 / 2)
    have h2 := Int.ceil_lt_add_one (z * 100 - 1 / 2)
    rw [abs_le]; constructor <;> linarith

/-! ## Boxes -/

/-- Whether a longitude is in a box; a box whose west side is east of its east side crosses the antimeridian. -/
def u4_lon_in (b : Gen.api.crs.BBox ℝ) (lon : ℝ) : Prop :=
  if b.west ≤ b.east then b.west ≤ lon ∧ lon ≤ b.east else (b.west ≤ lon ∧ lon ≤ 180) ∨ (-180 ≤ lon ∧ lon ≤ b.east)

/-- The longitudes of a box: one interval, or two when it crosses the antimeridian, from its west side to 180 and from -180 to its east side. -/
theorem u4_serve_spans (b : Gen.api.crs.BBox α) :
    (b.west ≤ b.east → spans b = #[(b.west, b.east)]) ∧ (¬ b.west ≤ b.east → spans b = #[(b.west, 180.0), (-180.0, b.east)]) :=
  ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

/-- Two boxes meet exactly when they have a point in common, across the antimeridian too. The sides are those of a box: south below north, longitudes between -180 and 180. -/
theorem u4_serve_intersects (a b : Gen.api.crs.BBox ℝ) (ha : a.south ≤ a.north) (hb : b.south ≤ b.north) (a1 : a.west ≤ 180) (a2 : -180 ≤ a.east) (b1 : b.west ≤ 180) (b2 : -180 ≤ b.east) :
    intersects a b = true ↔ ∃ lon lat, (u4_lon_in a lon ∧ a.south ≤ lat ∧ lat ≤ a.north) ∧ (u4_lon_in b lon ∧ b.south ≤ lat ∧ lat ≤ b.north) := by
  have cut : ∀ w1 e1 w2 e2 : ℝ, w1 ≤ e1 → w2 ≤ e2 → ((w1 ≤ e2 ∧ w2 ≤ e1) ↔ ∃ x, (w1 ≤ x ∧ x ≤ e1) ∧ (w2 ≤ x ∧ x ≤ e2)) := by
    intro w1 e1 w2 e2 h1 h2
    constructor
    · rintro ⟨k1, k2⟩; exact ⟨max w1 w2, ⟨le_max_left _ _, max_le h1 k2⟩, le_max_right _ _, max_le k1 h2⟩
    · rintro ⟨x, k1, k2⟩; exact ⟨by linarith, by linarith⟩
  have sp : ∀ (b : Gen.api.crs.BBox ℝ), b.west ≤ 180 → -180 ≤ b.east → (∀ lon, u4_lon_in b lon ↔ ∃ s ∈ spans b, s.1 ≤ lon ∧ lon ≤ s.2) ∧ ∀ s ∈ spans b, s.1 ≤ s.2 := by
    intro b h1 h2
    unfold spans u4_lon_in
    by_cases k : b.west ≤ b.east
    · have k' : @LE.le ℝ Num.toLE b.west b.east := k
      simp only [k, ite_true]; simp; exact k
    · have k' : ¬ @LE.le ℝ Num.toLE b.west b.east := k
      simp only [k, k', ite_false]
      have e1 : (180.0 : ℝ) = 180 := by norm_num
      have e2 : (-180.0 : ℝ) = -180 := by norm_num
      constructor
      · intro lon; simp [e1, e2]
      · intro s hs; simp at hs; rcases hs with rfl | rfl <;> simp <;> linarith
  obtain ⟨sa, sa'⟩ := sp a a1 a2
  obtain ⟨sb, sb'⟩ := sp b b1 b2
  have lat : (a.south ≤ b.north ∧ b.south ≤ a.north) ↔ _ := cut a.south a.north b.south b.north ha hb
  have eq : intersects a b = true ↔ (a.south ≤ b.north ∧ b.south ≤ a.north) ∧ ∃ s ∈ spans a, ∃ t ∈ spans b, s.1 ≤ t.2 ∧ t.1 ≤ s.2 := by
    unfold intersects
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, Array.any_eq_true']
    simp only [Array.any_eq_true', Bool.and_eq_true, decide_eq_true_eq]
  rw [eq, lat]
  constructor
  · rintro ⟨⟨y, y1, y2⟩, s, hs, t, ht, k⟩
    obtain ⟨x, x1, x2⟩ := (cut s.1 s.2 t.1 t.2 (sa' s hs) (sb' t ht)).mp k
    exact ⟨x, y, ⟨(sa x).mpr ⟨s, hs, x1⟩, y1⟩, (sb x).mpr ⟨t, ht, x2⟩, y2⟩
  · rintro ⟨x, y, ⟨x1, y1⟩, x2, y2⟩
    obtain ⟨s, hs, k1⟩ := (sa x).mp x1
    obtain ⟨t, ht, k2⟩ := (sb x).mp x2
    exact ⟨⟨y, y1, y2⟩, s, hs, t, ht, (cut s.1 s.2 t.1 t.2 (sa' s hs) (sb' t ht)).mpr ⟨x, k1, k2⟩⟩

/-- The kinds the default list shows, and the name of each kind; two kinds with one name are both `other`. -/
theorem u4_serve_kinds (k q : Gen.api.catalog.CatalogKind) :
    (is_horizontal (α := α) k = true ↔ k ∈ [.Geographic2D, .Geographic3D, .Projected, .DerivedProjected, .Geocentric, .Compound]) ∧
    (kind_name (α := α) k = kind_name (α := α) q → k = q ∨ kind_name (α := α) k = "other") := by
  cases k <;> cases q <;> simp [is_horizontal, kind_name]

/-! ## The points of a batch -/

/-- The first three fields of a line, between tabs when it has one, else between blanks; a field that is not there is `none`. -/
theorem u4_serve_fields3 (line : String) : let parts := if Rs.contains line (Rs.pChar '\t') = true then Rs.split line (Rs.pChar '\t') else Rs.words line
    fields3 (α := α) line = #[parts[0]?, parts[1]?, parts[2]?] := by
  have go : ∀ parts : Array String, (forIn (m := Id) (Rs.rangeI 0 (Rs.imin (Int.ofNat (Array.replicate (Int.toNat 3) (none : Option String)).size) (Int.ofNat parts.size))) (Array.replicate (Int.toNat 3) (none : Option String))
      fun k out => ForInStep.yield (Rs.setIdx out k (some (Rs.idx parts k)))) = #[parts[0]?, parts[1]?, parts[2]?] := by
    intro parts
    rw [u4_text_loop _ (fun out k => Rs.setIdx out k (some (Rs.idx parts k))) (fun _ _ => rfl)]
    rcases parts with ⟨l⟩
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · rw [show Rs.imin (Int.ofNat (Array.replicate (Int.toNat 3) (none : Option String)).size) (Int.ofNat (Array.size ⟨([] : List String)⟩)) = 0 from rfl, show (Rs.rangeI 0 0).toList = [] by simp [Rs.rangeI], show Array.replicate (Int.toNat 3) (none : Option String) = #[none, none, none] from rfl]
      simp
    · rw [show Rs.imin (Int.ofNat (Array.replicate (Int.toNat 3) (none : Option String)).size) (Int.ofNat (Array.size ⟨[a]⟩)) = 1 from rfl, show (Rs.rangeI 0 1).toList = [0] by simp [Rs.rangeI, List.range_succ], show Array.replicate (Int.toNat 3) (none : Option String) = #[none, none, none] from rfl]
      simp [Rs.setIdx, Rs.idx]
    · rw [show Rs.imin (Int.ofNat (Array.replicate (Int.toNat 3) (none : Option String)).size) (Int.ofNat (Array.size ⟨[a, b]⟩)) = 2 from rfl, show (Rs.rangeI 0 2).toList = [0, 1] by simp [Rs.rangeI, List.range_succ], show Array.replicate (Int.toNat 3) (none : Option String) = #[none, none, none] from rfl]
      simp [Rs.setIdx, Rs.idx]
    · have : Rs.imin (Int.ofNat (Array.replicate (Int.toNat 3) (none : Option String)).size) (Int.ofNat (Array.size ⟨a :: b :: c :: l⟩)) = 3 := by simp [Rs.imin]; omega
      rw [this, show (Rs.rangeI 0 3).toList = [0, 1, 2] by simp [Rs.rangeI, List.range_succ], show Array.replicate (Int.toNat 3) (none : Option String) = #[none, none, none] from rfl]
      simp [Rs.setIdx, Rs.idx]
  intro parts
  unfold fields3
  simp only [Id.run, pure, bind]
  by_cases h : Rs.contains line (Rs.pChar '\t') = true
  · simp only [h, ite_true, parts]; exact go _
  · simp only [h, ite_false, parts]; exact go _

/-- The point of one line of a batch: two coordinates, a height (0 when it does not read), and the epoch of the request. -/
def u4_batch_point (epoch : Option α) (line : String) : Option (Gen.api.point.Point α) :=
  let f := fields3 (α := α) line
  match (Rs.idx f 0).bind (angle (α := α)), (Rs.idx f 1).bind (angle (α := α)) with
  | some x, some y =>
    let p := Gen.api.point.Point.xyz x y (((Rs.idx f 2).bind (number (α := α))).getD 0.0)
    some (match epoch with | some t => { p with t := t } | none => p)
  | _, _ => none

private def u4_batch_error (k : Int) : String := "{\"line\":" ++ toString (k + 1) ++ ",\"error\":\"not a point\"}"

private def u4_batch_step (epoch : Option α) (s : Array String × Array (Gen.api.point.Point α) × Array Bool) (x : Int × String) :
    Array String × Array (Gen.api.point.Point α) × Array Bool :=
  match u4_batch_point epoch x.2 with
  | some p => (s.1, s.2.1.push p, s.2.2.push true)
  | none => (if Int.ofNat s.1.size < 50 then s.1.push (u4_batch_error x.1) else s.1, s.2.1, s.2.2.push false)

private theorem u4_batch_fold (epoch : Option α) : ∀ (l : List String) (n : ℕ) (s : Array String × Array (Gen.api.point.Point α) × Array Bool), s.1.size ≤ 50 →
    let r := ((l.zipIdx n).map fun x => ((x.2 : Int), x.1)).foldl (u4_batch_step epoch) s
    r.2.1.toList = s.2.1.toList ++ l.filterMap (u4_batch_point epoch) ∧ r.2.2.toList = s.2.2.toList ++ l.map (fun x => (u4_batch_point epoch x).isSome) ∧
    r.1.toList = s.1.toList ++ (((l.zipIdx n).filter fun x => (u4_batch_point epoch x.1).isNone).map fun x => u4_batch_error x.2).take (50 - s.1.size) := by
  intro l
  induction l with
  | nil => intro n s h; simp
  | cons a l ih =>
    intro n s h r
    simp only [r, List.zipIdx_cons, List.map_cons, List.foldl_cons]
    cases k : u4_batch_point epoch a with
    | some p =>
      have e : u4_batch_step epoch s ((n : Int), a) = (s.1, s.2.1.push p, s.2.2.push true) := by simp only [u4_batch_step, k]
      rw [e]
      obtain ⟨h1, h2, h3⟩ := ih (n + 1) (s.1, s.2.1.push p, s.2.2.push true) h
      refine ⟨by rw [h1]; simp [k], by rw [h2]; simp [k], by rw [h3]; simp [k]⟩
    | none =>
      by_cases q : s.1.size < 50
      · have e : u4_batch_step epoch s ((n : Int), a) = (s.1.push (u4_batch_error n), s.2.1, s.2.2.push false) := by
          simp only [u4_batch_step, k, Int.ofNat_eq_natCast, show ((s.1.size : Int) < 50) by omega, ite_true]
        rw [e]
        obtain ⟨h1, h2, h3⟩ := ih (n + 1) (s.1.push (u4_batch_error n), s.2.1, s.2.2.push false) (by simp; omega)
        refine ⟨by rw [h1]; simp [k], by rw [h2]; simp [k], ?_⟩
        rw [h3]
        have m : 50 - s.1.size = (50 - (s.1.size + 1)) + 1 := by omega
        simp only [Array.toList_push, Array.size_push, List.filter_cons, k, Option.isNone_none, ite_true, List.map_cons]
        rw [m, List.take_succ_cons]; simp
      · have e : u4_batch_step epoch s ((n : Int), a) = (s.1, s.2.1, s.2.2.push false) := by
          simp only [u4_batch_step, k, Int.ofNat_eq_natCast, show ¬ ((s.1.size : Int) < 50) by omega, ite_false]
        rw [e]
        obtain ⟨h1, h2, h3⟩ := ih (n + 1) (s.1, s.2.1, s.2.2.push false) h
        have z : 50 - s.1.size = 0 := by omega
        refine ⟨by rw [h1]; simp [k], by rw [h2]; simp [k], by rw [h3]; simp [z]⟩

/-- A batch has one mark per line, in order, that says whether the line held a point; the points are those of the marked lines, in order.
Each other line gives one message with its number, counted from 1, up to 50 messages. -/
theorem u4_serve_parse_batch (body : String) (epoch : Option α) (errors : Array String) (h : errors.size ≤ 50) :
    let r := parse_batch body epoch errors
    let lines := (Rs.lines body).toList
    r.1.1.toList = lines.filterMap (u4_batch_point epoch) ∧ r.1.2.toList = lines.map (fun x => (u4_batch_point epoch x).isSome) ∧
    r.2.toList = errors.toList ++ (((lines.zipIdx 0).filter fun x => (u4_batch_point epoch x.1).isNone).map fun x =>
      "{\"line\":" ++ toString ((x.2 : Int) + 1) ++ ",\"error\":\"not a point\"}").take (50 - errors.size) := by
  intro r lines
  have eq : r = (((((lines.zipIdx 0).map fun x => ((x.2 : Int), x.1)).foldl (u4_batch_step epoch) (errors, #[], #[])).2.1,
      (((lines.zipIdx 0).map fun x => ((x.2 : Int), x.1)).foldl (u4_batch_step epoch) (errors, #[], #[])).2.2),
      (((lines.zipIdx 0).map fun x => ((x.2 : Int), x.1)).foldl (u4_batch_step epoch) (errors, #[], #[])).1) := by
    simp only [r]
    unfold parse_batch
    simp only [Id.run, pure, bind]
    rw [u4_text_loop _ (fun s x => u4_batch_step epoch s x)]
    · have : (Array.mapIdx (fun (k : ℕ) (x : String) => ((k : Int), x)) (Rs.lines body)).toList = (lines.zipIdx 0).map fun x => ((x.2 : Int), x.1) := by
        rw [Array.toList_mapIdx, List.mapIdx_eq_zipIdx_map]
      rw [this]
    · rintro ⟨i, line⟩ s
      simp only [u4_batch_step, u4_batch_point]
      cases (Rs.idx (fields3 (α := α) line) 0).bind (angle (α := α)) <;> cases (Rs.idx (fields3 (α := α) line) 1).bind (angle (α := α)) <;> cases epoch <;> simp only
      all_goals first | rfl | (split <;> rfl)
  rw [eq]
  obtain ⟨h1, h2, h3⟩ := u4_batch_fold epoch lines 0 (errors, #[], #[]) h
  exact ⟨by simpa using h1, by simpa using h2, h3⟩

/-! ## The grids of a PROJ string -/

/-- The grid names of one word of a PROJ string, each with whether an `@` makes it optional: those of `*grids=` and `file=`, split at the commas, empty names left out. -/
def u4_grid_names (word : String) : List (String × Bool) :=
  match Rs.splitOnce (Rs.trimStartMatches word (Rs.pChar '+')) (Rs.pChar '=') with
  | none => []
  | some (key, value) => if Rs.endsWith key (Rs.pStr "grids") = true ∨ key = "file" then
      (((Rs.split value (Rs.pChar ',')).toList.map fun n => (Rs.trimStartMatches n (Rs.pChar '@'), Rs.startsWith n (Rs.pChar '@'))).filter fun x => !x.1.isEmpty) else []

private def u4_keep_first (out : Array (String × Bool)) (x : String × Bool) : Array (String × Bool) := if out.any (fun y => decide (y.1 = x.1)) = true then out else out.push x

private theorem u4_keep_first_spec : ∀ (l : List (String × Bool)) (out : Array (String × Bool)), (out.toList.map (·.1)).Nodup →
    ((l.foldl u4_keep_first out).toList.map (·.1)).Nodup ∧ (∀ x ∈ l.foldl u4_keep_first out, x ∈ out ∨ x ∈ l) ∧ ∀ x, x ∈ out ∨ x ∈ l → ∃ y ∈ l.foldl u4_keep_first out, y.1 = x.1 := by
  intro l
  induction l with
  | nil => intro out h; exact ⟨h, fun x hx => .inl hx, fun x hx => ⟨x, by simpa using hx, rfl⟩⟩
  | cons a l ih =>
    intro out h
    rw [List.foldl_cons]
    by_cases k : out.any (fun y => decide (y.1 = a.1)) = true
    · have e : u4_keep_first out a = out := by simp only [u4_keep_first, k, ite_true]
      rw [e]
      obtain ⟨h1, h2, h3⟩ := ih out h
      refine ⟨h1, fun x hx => (h2 x hx).imp_right (List.mem_cons_of_mem _), fun x hx => ?_⟩
      rcases hx with hx | hx
      · exact h3 x (.inl hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · obtain ⟨y, hy, q⟩ := Array.any_eq_true'.mp k
          obtain ⟨z, hz, t⟩ := h3 y (.inl hy)
          exact ⟨z, hz, t.trans (of_decide_eq_true q)⟩
        · exact h3 x (.inr hx)
    · have e : u4_keep_first out a = out.push a := by simp only [u4_keep_first, k, ite_false]; rfl
      have new : a.1 ∉ out.toList.map (·.1) := by
        intro q
        obtain ⟨y, hy, q⟩ := List.mem_map.mp q
        exact k (Array.any_eq_true'.mpr ⟨y, by simpa using hy, decide_eq_true q⟩)
      rw [e]
      obtain ⟨h1, h2, h3⟩ := ih (out.push a) (by rw [Array.toList_push, List.map_append, List.nodup_append]; exact ⟨h, by simp, by intro x hx y hy; simp at hy; subst hy; rintro rfl; exact new hx⟩)
      refine ⟨h1, fun x hx => ?_, fun x hx => h3 x ?_⟩
      · rcases h2 x hx with q | q
        · rcases Array.mem_push.mp q with q | rfl
          · exact .inl q
          · exact .inr (by simp)
        · exact .inr (List.mem_cons_of_mem _ q)
      · rcases hx with hx | hx
        · exact .inl (Array.mem_push.mpr (.inl hx))
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact .inl (by simp)
          · exact .inr hx

/-- The grids of a PROJ string: every name of a `*grids=` or `file=` parameter once, and no other name. -/
theorem u4_serve_grids_of (proj : String) : let names := (Rs.words proj).toList.flatMap u4_grid_names
    ((grids_of (α := α) proj).toList.map (·.1)).Nodup ∧ (∀ x ∈ grids_of (α := α) proj, x ∈ names) ∧ ∀ x ∈ names, ∃ y ∈ grids_of (α := α) proj, y.1 = x.1 := by
  intro names
  have eq : grids_of (α := α) proj = names.foldl u4_keep_first #[] := by
    unfold grids_of
    simp only [Id.run, pure, bind]
    rw [u4_text_loop _ (fun out word => (u4_grid_names word).foldl u4_keep_first out)]
    · simp only [names, List.foldl_flatMap]
    · intro word out
      unfold u4_grid_names
      cases Rs.splitOnce (Rs.trimStartMatches word (Rs.pChar '+')) (Rs.pChar '=') with
      | none => rfl
      | some kv =>
        obtain ⟨key, value⟩ := kv
        simp only
        by_cases c : Rs.endsWith key (Rs.pStr "grids") = true ∨ key = "file"
        · have c' : ¬ (¬ Rs.endsWith key (Rs.pStr "grids") = true ∧ key ≠ "file") := by tauto
          rw [ite_eq_left c, ite_eq_right c']
          congr 1
          rw [u4_text_loop _ (fun out n => if (!(Rs.trimStartMatches n (Rs.pChar '@')).isEmpty) = true then u4_keep_first out (Rs.trimStartMatches n (Rs.pChar '@'), Rs.startsWith n (Rs.pChar '@')) else out),
            List.foldl_filter, List.foldl_map]
          intro n out
          simp only [u4_keep_first]
          cases (Rs.trimStartMatches n (Rs.pChar '@')).isEmpty <;> cases out.any (fun a => decide (a.1 = Rs.trimStartMatches n (Rs.pChar '@'))) <;> rfl
        · have c' : ¬ Rs.endsWith key (Rs.pStr "grids") = true ∧ key ≠ "file" := by tauto
          rw [ite_eq_right c, ite_eq_left c']; rfl
  rw [eq]
  obtain ⟨h1, h2, h3⟩ := u4_keep_first_spec names #[] (by simp)
  exact ⟨h1, fun x hx => (h2 x hx).resolve_left (by simp), fun x hx => h3 x (.inr hx)⟩

end ProjModel

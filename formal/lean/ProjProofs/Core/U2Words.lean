import ProjProofs.Reals
import ProjModel.Gen.bin.cs2cs

/-! # cs2cs: the words of a definition, and the definitions made of them -/

namespace ProjModel.U2Words

open ProjModel Gen.bin.cs2cs

variable {α : Type} [Num α]

/-! ## Slices at the characters -/

private theorem u2_take_bytes (a b : List Char) : Rs.takeBytes (a ++ b) (Rs.bytesOf a) = some a := by
  induction a with
  | nil => cases b <;> rfl
  | cons c a ih =>
    have hc := Char.utf8Size_pos c
    have e : Rs.bytesOf (c :: a) = c.utf8Size + Rs.bytesOf a := by simp [Rs.bytesOf]
    obtain ⟨n, hn⟩ : ∃ n, Rs.bytesOf (c :: a) = n + 1 := ⟨Rs.bytesOf (c :: a) - 1, by omega⟩
    rw [hn, List.cons_append]
    unfold Rs.takeBytes
    rw [ite_eq_left (by omega)]
    have e2 : n + 1 - c.utf8Size = Rs.bytesOf a := by omega
    change Option.map (c :: ·) (Rs.takeBytes (a ++ b) (n + 1 - c.utf8Size)) = _
    rw [e2, ih]; rfl

private theorem u2_bytes_append (a b : List Char) : Rs.bytesOf (a ++ b) = Rs.bytesOf a + Rs.bytesOf b := by
  simp [Rs.bytesOf]

private theorem u2_cut (a w b : List Char) :
    Rs.sliceStr (String.ofList (a ++ w ++ b)) (Rs.bytesOf a) (Rs.bytesOf (a ++ w)) = String.ofList w := by
  unfold Rs.sliceStr Rs.getStr
  rw [ite_eq_right (by rw [u2_bytes_append]; simp)]
  rw [String.toList_ofList, Int.toNat_natCast, Int.toNat_natCast, u2_take_bytes]
  have := u2_take_bytes a (w ++ b)
  rw [← List.append_assoc] at this
  rw [this]
  simp

private theorem u2_slen (l : List Char) : Rs.slen (String.ofList l) = (Rs.bytesOf l : Int) := by
  unfold Rs.slen
  congr 1
  induction l with
  | nil => rfl
  | cons c l ih =>
    have e : Rs.bytesOf (c :: l) = c.utf8Size + Rs.bytesOf l := by simp [Rs.bytesOf]
    rw [e, ← ih]
    rw [show c :: l = [c] ++ l from rfl, String.ofList_append, String.utf8ByteSize_append]
    congr 1
    simp [String.utf8ByteSize_ofList]

/-! ## Words with quotes -/

/-- The words of a text where a blank inside quotes does not cut: `cur` is the word being read, `q` whether a quote is open. -/
def u2_split (cur : Option (List Char)) (q : Bool) : List Char → List (List Char)
  | [] => cur.toList
  | c :: r =>
    if c = '"' then u2_split (some (cur.getD [] ++ [c])) (!q) r
    else if Rs.isWs c = true ∧ q = false then cur.toList ++ u2_split none q r
    else u2_split (some (cur.getD [] ++ [c])) q r

private def u2_places (k : Int) : List Char → List (Int × Char)
  | [] => []
  | c :: r => (k, c) :: u2_places (k + c.utf8Size) r

private theorem u2_char_indices (s : String) : (Rs.charIndices s).toList = u2_places 0 s.toList := by
  have : ∀ (l : List Char) (a : Array (Int × Char)) (k : Int),
      (l.foldl (fun (a, k) c => (a.push (k, c), k + (c.utf8Size : Int))) (a, k)).1.toList = a.toList ++ u2_places k l := by
    intro l
    induction l with
    | nil => intro a k; simp [u2_places]
    | cons c l ih => intro a k; rw [List.foldl_cons]; simp only; rw [ih]; simp [u2_places]
  exact (this s.toList #[] 0).trans (by simp)

/-- Where a word begins, seen from the characters before the place. -/
private def u2_begun (before : List Char) (start : Option Int) (cur : Option (List Char)) : Prop :=
  match start, cur with
  | none, none => True
  | some i, some w => ∃ a, before = a ++ w ∧ i = Rs.bytesOf a
  | _, _ => False

private abbrev W := Array String × Option Int × Bool

private theorem u2_raw_loop (text : List Char) (f : Int × Char → W → Id (ForInStep W))
    (hf : ∀ index ch s, f (index, ch) s = pure (.yield (
      if ch = '"' then (s.1, s.2.1.orElse fun _ => some index, !s.2.2)
      else if Rs.isWs ch = true ∧ ¬ s.2.2 = true then
        ((match s.2.1 with | some b => s.1.push (Rs.sliceStr (String.ofList text) b index) | none => s.1), none, s.2.2)
      else (s.1, s.2.1.orElse fun _ => some index, s.2.2)))) :
    ∀ (r before : List Char) (words : Array String) (start : Option Int) (q : Bool) (cur : Option (List Char)),
      text = before ++ r → u2_begun before start cur →
      ∃ words' start' q', (forIn (u2_places (Rs.bytesOf before) r) (words, start, q) f : Id W) = pure (words', start', q') ∧
        (words'.toList ++ (match start' with
          | some b => [Rs.sliceStr (String.ofList text) b (Rs.slen (String.ofList text))] | none => [])) =
        words.toList ++ (u2_split cur q r).map String.ofList := by
  intro r
  induction r with
  | nil =>
    intro before words start q cur ht hb
    refine ⟨words, start, q, rfl, ?_⟩
    rw [List.append_nil] at ht
    subst ht
    unfold u2_split
    cases start with
    | none => cases cur with
      | none => rfl
      | some w => exact hb.elim
    | some b => cases cur with
      | none => exact hb.elim
      | some w =>
        obtain ⟨a, rfl, rfl⟩ := hb
        simp only [Option.toList_some, List.map_cons, List.map_nil]
        have := u2_cut a w []
        rw [List.append_nil] at this
        rw [u2_slen, this]
  | cons c r ih =>
    intro before words start q cur ht hb
    have ht' : text = (before ++ [c]) ++ r := by rw [ht]; simp
    have hk : (Rs.bytesOf before : Int) + c.utf8Size = Rs.bytesOf (before ++ [c]) := by
      rw [u2_bytes_append]; simp [Rs.bytesOf]
    have more : u2_begun (before ++ [c]) (start.orElse fun _ => some (Rs.bytesOf before : Int)) (some (cur.getD [] ++ [c])) := by
      cases start with
      | none => cases cur with
        | none => exact ⟨before, rfl, rfl⟩
        | some w => exact hb.elim
      | some b => cases cur with
        | none => exact hb.elim
        | some w =>
          obtain ⟨a, rfl, rfl⟩ := hb
          exact ⟨a, by simp, rfl⟩
    unfold u2_places u2_split
    rw [List.forIn_cons, hf, hk]
    simp only [pure_bind]
    by_cases h1 : c = '"'
    · simp only [h1, ite_true]
      rw [← h1]
      exact ih _ _ _ _ _ ht' more
    · by_cases h2 : Rs.isWs c = true ∧ q = false
      · have h3 : Rs.isWs c = true ∧ ¬ q = true := ⟨h2.1, by simp [h2.2]⟩
        simp only [h1, ite_false, ite_eq_left h2, ite_eq_left h3]
        obtain ⟨w', s', q', e1, e2⟩ := ih (before ++ [c])
          (match (generalizing := false) start with | some b => words.push (Rs.sliceStr (String.ofList text) b (Rs.bytesOf before)) | none => words)
          none q none ht' trivial
        refine ⟨w', s', q', e1, ?_⟩
        rw [e2]
        cases start with
        | none => cases cur with
          | none => rfl
          | some w => exact hb.elim
        | some b => cases cur with
          | none => exact hb.elim
          | some w =>
            obtain ⟨a, rfl, rfl⟩ := hb
            simp only [ht, u2_cut]
            simp
      · have h3 : ¬ (Rs.isWs c = true ∧ ¬ q = true) := by simpa using h2
        simp only [h1, ite_false, ite_eq_right h2, ite_eq_right h3]
        exact ih _ _ _ _ _ ht' more

private theorem u2_raw_use (text : String) (f : Int × Char → W → Id (ForInStep W))
    (hf : ∀ index ch s, f (index, ch) s = pure (.yield (
      if ch = '"' then (s.1, s.2.1.orElse fun _ => some index, !s.2.2)
      else if Rs.isWs ch = true ∧ ¬ s.2.2 = true then
        ((match s.2.1 with | some b => s.1.push (Rs.sliceStr text b index) | none => s.1), none, s.2.2)
      else (s.1, s.2.1.orElse fun _ => some index, s.2.2)))) (k : W → Id (Array String))
    (hk : ∀ w s q, k (w, s, q) = pure (match s with | some b => w.push (Rs.sliceStr text b (Rs.slen text)) | none => w)) :
    ((forIn (u2_places 0 text.toList) (#[], none, false) f : Id W) >>= k).run.toList =
      (u2_split none false text.toList).map String.ofList := by
  obtain ⟨w, s, q, e1, e2⟩ := u2_raw_loop text.toList f (by simpa only [String.ofList_toList] using hf) text.toList [] #[] none
    false none rfl trivial
  have e0 : ((Rs.bytesOf [] : ℕ) : Int) = 0 := rfl
  rw [e0] at e1
  rw [e1, pure_bind, hk]
  rw [String.ofList_toList] at e2
  cases s with
  | none => exact (List.append_nil _).symm.trans e2
  | some b => exact Array.toList_push.trans e2

theorem u2_raw_words (definition : String) :
    (raw_words (α := α) definition).toList = (u2_split none false definition.toList).map String.ofList := by
  unfold raw_words
  simp only [Id.run]
  rw [← Array.forIn_toList, u2_char_indices]
  refine u2_raw_use definition _ ?_ _ ?_
  · rintro index ch ⟨w, st, q⟩
    simp only
    by_cases h1 : ch = '"'
    · simp only [h1, ite_true]
    · by_cases h2 : Rs.isWs ch = true ∧ ¬ q = true
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
        cases st <;> rfl
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
  · intro w s q
    cases s <;> rfl

/-- The characters of a text without the blanks outside quotes. -/
def u2_kept (q : Bool) : List Char → List Char
  | [] => []
  | c :: r => if c = '"' then c :: u2_kept (!q) r else if Rs.isWs c = true ∧ q = false then u2_kept q r else c :: u2_kept q r

private theorem u2_split_flat (l : List Char) : ∀ cur q, (u2_split cur q l).flatten = cur.getD [] ++ u2_kept q l ∧
    ((∀ w, cur = some w → w ≠ []) → ∀ w ∈ u2_split cur q l, w ≠ []) := by
  induction l with
  | nil => intro cur q; cases cur <;> simp [u2_split, u2_kept]
  | cons c l ih =>
    intro cur q
    unfold u2_split u2_kept
    split_ifs with h1 h2
    · refine ⟨by rw [(ih _ _).1]; simp, fun _ => (ih _ _).2 (by rintro w ⟨⟩; simp)⟩
    · refine ⟨by rw [List.flatten_append, (ih _ _).1]; cases cur <;> simp, fun h w hw => ?_⟩
      rcases List.mem_append.mp hw with hw | hw
      · exact h w (by simpa using hw)
      · exact (ih _ _).2 (by simp) w hw
    · refine ⟨by rw [(ih _ _).1]; simp, fun _ => (ih _ _).2 (by rintro w ⟨⟩; simp)⟩

theorem u2_raw_words_lose_nothing (definition : String) :
    ((raw_words (α := α) definition).toList.map String.toList).flatten = u2_kept false definition.toList ∧
      ∀ w ∈ raw_words (α := α) definition, w ≠ "" := by
  have h := u2_split_flat definition.toList none false
  constructor
  · rw [u2_raw_words, List.map_map]
    have : (String.toList ∘ String.ofList) = id := by funext l; simp
    rw [this, List.map_id, h.1]; rfl
  · intro w hw
    have hw' : w ∈ (raw_words (α := α) definition).toList := by simpa using hw
    rw [u2_raw_words] at hw'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw'
    have := h.2 (by simp) l hl
    intro e
    exact this (by simpa using congrArg String.toList e)

/-! ## Definitions rewritten word by word -/

/-- A word without its leading plus signs. -/
def u2_word (word : String) : String := Rs.trimStartMatches word (Rs.pChar '+')

/-- What `strip_datum` keeps of a word. -/
def u2_no_datum (α : Type) [Num α] (word : String) : Option String :=
  let bare := u2_word word
  if Rs.startsWith bare (Rs.pStr "towgs84=") = true ∨ bare = "towgs84" ∨ Rs.startsWith bare (Rs.pStr "nadgrids=") = true ∨
      bare = "nadgrids" then none
  else match Rs.stripPrefix bare (Rs.pStr "datum=") with
    | some name => (datum_ellipsoid (α := α) name).map fun ellps => "+ellps=" ++ ellps
    | none => some word

private theorem u2_push_loop {β γ : Type} (g : β → Option γ) (f : β → Array γ → Id (ForInStep (Array γ)))
    (hf : ∀ x s, f x s = pure (.yield (match g x with | some y => s.push y | none => s))) (l : List β) :
    ∀ s : Array γ, (forIn l s f : Id (Array γ)) = pure (s ++ (l.filterMap g).toArray) := by
  induction l with
  | nil => intro s; simp
  | cons a l ih =>
    intro s
    rw [List.forIn_cons, hf, pure_bind]
    change forIn l _ f = _
    rw [ih, List.filterMap_cons]
    cases g a <;> simp

theorem u2_strip_datum (definition : String) :
    strip_datum (α := α) definition =
      " ".intercalate ((raw_words (α := α) definition).toList.filterMap (u2_no_datum α)) := by
  unfold strip_datum
  simp only [Id.run]
  rw [← Array.forIn_toList]
  erw [u2_push_loop (u2_no_datum α)]
  · simp [Rs.join]; rfl
  · intro x s
    unfold u2_no_datum u2_word
    simp only [or_assoc]
    split_ifs with h
    · rfl
    · cases Rs.stripPrefix (Rs.trimStartMatches x (Rs.pChar '+')) (Rs.pStr "datum=") with
      | none => rfl
      | some name => simp only; cases datum_ellipsoid (α := α) name <;> rfl

/-- What `synthesize_longlat` adds for a word. -/
def u2_geographic_key (α : Type) [Num α] (word : String) : Option String :=
  if keep_geographic_key (α := α) ((Rs.split (u2_word word) (Rs.pChar '='))[0]?.getD "") = true then
    some (" " ++ if Rs.startsWith word (Rs.pChar '+') = true then word else "+" ++ u2_word word)
  else none

theorem u2_synthesize_longlat (definition : String) :
    synthesize_longlat (α := α) definition =
      "+proj=longlat" ++ String.join ((Rs.words definition).toList.filterMap (u2_geographic_key α)) := by
  have loop : ∀ (f : String → String → Id (ForInStep String)), (∀ x s, f x s = pure (.yield (s ++ (u2_geographic_key α x).getD ""))) →
      ∀ (l : List String) (s : String), (forIn l s f : Id String) = pure (s ++ String.join (l.filterMap (u2_geographic_key α))) := by
    intro f hf l
    induction l with
    | nil => intro s; simp
    | cons a l ih =>
      intro s
      rw [List.forIn_cons, hf, pure_bind]
      change forIn l _ f = _
      rw [ih, List.filterMap_cons]
      cases u2_geographic_key α a <;> simp [String.append_assoc]
  unfold synthesize_longlat
  simp only [Id.run]
  rw [← Array.forIn_toList]
  erw [loop]
  · rfl
  · intro x s
    unfold u2_geographic_key u2_word
    have e : ∀ a : Array String, Rs.getO a 0 = a[0]? := fun _ => rfl
    have p1 : ∀ s : String, s.push ' ' = s ++ " " := fun s => by rw [String.push_eq_append]; rfl
    have p2 : ∀ s : String, s.push '+' = s ++ "+" := fun s => by rw [String.push_eq_append]; rfl
    simp only [e, p1, p2]
    split_ifs <;> simp only [Option.getD_some, Option.getD_none, String.append_assoc, String.append_empty]

end ProjModel.U2Words

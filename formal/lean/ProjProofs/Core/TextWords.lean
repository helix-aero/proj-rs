import ProjProofs.Reals
import ProjModel.Gen.proj_words

/-! # The words of a PROJ string: `split`, `unquote`, and the quoting they undo -/

namespace ProjModel.TextE2

open ProjModel

variable {α : Type} [Num α]

theorem getO_head {β : Type} (l : List β) : Rs.getO l.toArray 0 = l.head? := by
  cases l <;> rfl

theorem slice_tail {β : Type} (l : List β) :
    Rs.slice l.toArray 1 (Int.ofNat l.toArray.size) = l.tail.toArray := by
  cases l with
  | nil => rfl
  | cons a r =>
    apply Array.toList_inj.mp
    simp [Rs.slice, List.extract_eq_take_drop]

/-- `split` as a recursion on the characters left to read. -/
def splitSpec (ws : Array String) (cur : String) (q : Bool) : List Char → Array String
  | [] => if ¬ (cur.isEmpty = true) then ws.push cur else ws
  | c :: r =>
    if q = true then
      if c = '"' then
        if r.head? = some '"' then splitSpec ws ((cur.push c).push '"') true r.tail
        else splitSpec ws (cur.push c) false r
      else splitSpec ws (cur.push c) true r
    else if c = '=' ∧ r.head? = some '"' then splitSpec ws ((cur.push '=').push '"') true r.tail
    else if Rs.isWs c = true then
      if ¬ (cur.isEmpty = true) then splitSpec (ws.push cur) "" false r else splitSpec ws cur false r
    else splitSpec ws (cur.push c) false r
  termination_by l => l.length
  decreasing_by all_goals (simp_wf <;> omega)

private abbrev SplitState := Array String × String × Bool × Array Char

private def splitStep (s : SplitState) : Id (ForInStep SplitState) :=
  match Rs.getO s.2.2.2 0 with
  | some ch =>
    let rest := Rs.slice s.2.2.2 1 (Int.ofNat s.2.2.2.size)
    let rest2 := Rs.slice rest 1 (Int.ofNat rest.size)
    if s.2.2.1 = true then
      if ch = '"' then
        if Rs.getO rest 0 = some '"' then pure (.yield (s.1, (s.2.1.push ch).push '"', s.2.2.1, rest2))
        else pure (.yield (s.1, s.2.1.push ch, false, rest))
      else pure (.yield (s.1, s.2.1.push ch, s.2.2.1, rest))
    else if ch = '=' ∧ Rs.getO rest 0 = some '"' then
      pure (.yield (s.1, (s.2.1.push '=').push '"', true, rest2))
    else if Rs.isWs ch = true then
      if ¬ s.2.1.isEmpty = true then pure (.yield (s.1.push s.2.1, default, s.2.2.1, rest))
      else pure (.yield (s.1, s.2.1, s.2.2.1, rest))
    else pure (.yield (s.1, s.2.1.push ch, s.2.2.1, rest))
  | _ => pure (.done (s.1, s.2.1, s.2.2.1, Rs.slice s.2.2.2 1 (Int.ofNat s.2.2.2.size)))

private theorem split_run (l : List ℕ) (cs : List Char) (h : cs.length < l.length) (ws : Array String) (cur : String)
    (q : Bool) :
    (do
      let s ← forIn l ((ws, cur, q, cs.toArray) : SplitState) fun _ s => splitStep s
      if ¬ s.2.1.isEmpty = true then pure (s.1.push s.2.1) else pure s.1 : Id (Array String)).run =
    splitSpec ws cur q cs := by
  induction l generalizing cs ws cur q with
  | nil => simp at h
  | cons i l ih =>
    rw [List.forIn_cons]
    simp only [List.length_cons] at h
    cases cs with
    | nil =>
      simp only [splitStep, getO_head, List.head?_nil, pure_bind]
      rw [splitSpec]
      split <;> rfl
    | cons c r =>
      rw [List.length_cons] at h
      have h1 : r.length < l.length := by omega
      have h2 : r.tail.length < l.length := by
        rw [List.length_tail]; omega
      conv_lhs => enter [1, 1, 1]; unfold splitStep
      simp only [getO_head, slice_tail, List.head?_cons, List.tail_cons]
      rw [splitSpec]
      cases q <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split_ifs <;> simp only [pure_bind] <;> first
        | exact ih _ h1 _ _ _
        | exact ih _ h2 _ _ _

/-- The translated `split` is that recursion, for a text of fewer than `loopFuel` characters. -/
theorem split_eq (text : String) (h : text.toList.length < Rs.loopFuel) :
    Gen.proj_words.split (α := α) text = splitSpec #[] "" false text.toList := by
  have hlen : text.toList.length < (List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1)).length := by
    rw [List.length_range']; omega
  rw [← split_run _ _ hlen #[] "" false]
  unfold Gen.proj_words.split
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rfl

/-! ## `unquote` -/

/-- A value as a quoted PROJ value writes it: each quote doubled. -/
def esc : List Char → List Char
  | [] => []
  | c :: r => if c = '"' then '"' :: '"' :: esc r else c :: esc r

/-- The loop of `unquote`, on the characters after the opening quote. -/
def unquoteSpec (out : String) : List Char → String
  | [] => out
  | c :: r =>
    if c = '"' then
      if r.head? = some '"' then unquoteSpec (out.push '"') r.tail else out
    else unquoteSpec (out.push c) r
  termination_by l => l.length
  decreasing_by all_goals (simp_wf <;> omega)

private abbrev UState := String × Array Char

private def unquoteStep (s : UState) : Id (ForInStep UState) :=
  match Rs.getO s.2 0 with
  | some ch =>
    let rest := Rs.slice s.2 1 (Int.ofNat s.2.size)
    let rest2 := Rs.slice rest 1 (Int.ofNat rest.size)
    if ch = '"' then
      if Rs.getO rest 0 = some '"' then pure (.yield (s.1.push ch, rest2))
      else pure (.done (s.1, rest))
    else pure (.yield (s.1.push ch, rest))
  | _ => pure (.done (s.1, Rs.slice s.2 1 (Int.ofNat s.2.size)))

private theorem unquote_run (l : List ℕ) (cs : List Char) (h : cs.length < l.length) (out : String) :
    (do
      let s ← forIn l ((out, cs.toArray) : UState) fun _ s => unquoteStep s
      pure s.1 : Id String).run = unquoteSpec out cs := by
  induction l generalizing cs out with
  | nil => simp at h
  | cons i l ih =>
    rw [List.forIn_cons]
    simp only [List.length_cons] at h
    cases cs with
    | nil =>
      simp only [unquoteStep, getO_head, List.head?_nil, pure_bind]
      rw [unquoteSpec]; rfl
    | cons c r =>
      rw [List.length_cons] at h
      have h1 : r.length < l.length := by omega
      have h2 : r.tail.length < l.length := by rw [List.length_tail]; omega
      conv_lhs => enter [1, 1, 1]; unfold unquoteStep
      simp only [getO_head, slice_tail, List.head?_cons, List.tail_cons]
      rw [unquoteSpec]
      split_ifs with hq hh <;> simp only [pure_bind]
      · subst hq; exact ih _ h2 _
      · rfl
      · exact ih _ h1 _

/-- Inside the quotes, an escaped value and the closing quote give the value back. -/
theorem unquoteSpec_esc (v : List Char) (out : String) :
    unquoteSpec out (esc v ++ ['"']) = String.ofList (out.toList ++ v) := by
  induction v generalizing out with
  | nil => simp [esc, unquoteSpec]
  | cons c r ih =>
    by_cases h : c = '"'
    · subst h
      simp only [esc, if_true, List.cons_append]
      rw [unquoteSpec]
      simp only [if_true, List.head?_cons, List.tail_cons]
      rw [ih]; simp
    · simp only [esc, if_neg h, List.cons_append]
      rw [unquoteSpec, if_neg h, ih]; simp

theorem slen_ofList (l : List Char) : Rs.slen (String.ofList l) = (Rs.bytesOf l : Int) := by
  have : (String.ofList l).utf8ByteSize = Rs.bytesOf l := by
    induction l with
    | nil => rfl
    | cons c r ih =>
      rw [show String.ofList (c :: r) = String.singleton c ++ String.ofList r by
        rw [show c :: r = [c] ++ r from rfl, String.ofList_append, ← String.singleton_eq_ofList]]
      rw [String.utf8ByteSize_append, ih, String.utf8ByteSize_singleton]
      simp [Rs.bytesOf]
  unfold Rs.slen; exact_mod_cast this

theorem takeBytes_append (a b : List Char) : Rs.takeBytes (a ++ b) (Rs.bytesOf a) = some a := by
  induction a with
  | nil => simp [Rs.bytesOf, Rs.takeBytes]
  | cons c r ih =>
    have hc : 0 < c.utf8Size := c.utf8Size_pos
    have hb : Rs.bytesOf (c :: r) = c.utf8Size + Rs.bytesOf r := by simp [Rs.bytesOf]
    obtain ⟨n, hn⟩ : ∃ n, c.utf8Size + Rs.bytesOf r = n + 1 := ⟨c.utf8Size + Rs.bytesOf r - 1, by omega⟩
    rw [hb, hn, List.cons_append, Rs.takeBytes, ← hn, if_pos (by omega), Nat.add_sub_cancel_left, ih]
    · rfl
    · omega

theorem sliceStr_mid (a b c : List Char) :
    Rs.sliceStr (String.ofList (a ++ b ++ c)) (Rs.bytesOf a) (Rs.bytesOf a + Rs.bytesOf b) = String.ofList b := by
  unfold Rs.sliceStr Rs.getStr
  rw [if_neg (by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega)]
  have h1 : ((Rs.bytesOf a : Int) + Rs.bytesOf b).toNat = Rs.bytesOf (a ++ b) := by
    unfold Rs.bytesOf; rw [List.map_append, List.sum_append]; omega
  have h2 : Rs.takeBytes (a ++ b ++ c) (Rs.bytesOf (a ++ b)) = some (a ++ b) := takeBytes_append _ _
  have h3 : Rs.takeBytes (a ++ b ++ c) (Rs.bytesOf a) = some a := by
    rw [List.append_assoc]; exact takeBytes_append _ _
  rw [List.append_assoc] at h2 h3
  rw [String.toList_ofList, h1, Int.toNat_natCast, List.append_assoc a b c, h2, h3]
  simp

theorem locate_eqQuote (key t : List Char) (h : '=' ∉ key) (k : Nat) :
    Rs.locate (Rs.pStr "=\"") (key ++ '=' :: '"' :: t) k = some (k + key.length, 2) := by
  induction key generalizing k with
  | nil =>
    rw [Rs.locate.eq_def]
    have : Rs.pStr "=\"" ('=' :: '"' :: t) = some 2 := by
      unfold Rs.pStr
      rw [if_pos (by simp [List.isPrefixOf])]; rfl
    simp [this]
  | cons c r ih =>
    simp only [List.mem_cons, not_or] at h
    have : Rs.pStr "=\"" (c :: (r ++ '=' :: '"' :: t)) = none := by
      unfold Rs.pStr
      rw [if_neg (by simp [List.isPrefixOf, h.1])]
    rw [List.cons_append, Rs.locate.eq_def]
    simp only [this]
    rw [ih h.2]; simp; omega

theorem endsWith_quote (l : List Char) : Rs.endsWith (String.ofList (l ++ ['"'])) (Rs.pChar '"') = true := by
  unfold Rs.endsWith
  rw [List.any_eq_true]
  refine ⟨l.length, ?_, ?_⟩
  · rw [List.mem_range, String.length_ofList, List.length_append]; simp
  · rw [String.toList_ofList, String.length_ofList, List.drop_left' rfl, List.length_append]
    simp [Rs.pChar, Rs.pFn]

/-- `key="v"` with every quote of `v` doubled reads back as `key=v`. -/
theorem unquote_quoted (key v : List Char) (hk : key ≠ []) (he : '=' ∉ key)
    (hlen : (esc v).length + 1 < Rs.loopFuel) :
    Gen.proj_words.unquote (α := α) (String.ofList (key ++ '=' :: '"' :: (esc v ++ ['"'])))
      = String.ofList (key ++ '=' :: v) := by
  have hfind : Rs.find (String.ofList (key ++ '=' :: '"' :: (esc v ++ ['"']))) (Rs.pStr "=\"")
      = some (Rs.bytesOf key : Int) := by
    unfold Rs.find
    rw [String.toList_ofList, locate_eqQuote key _ he]
    simp only [Option.map_some, Nat.zero_add, List.take_left' rfl]
  have hpos : Rs.bytesOf key ≠ 0 := by
    cases key with
    | nil => exact absurd rfl hk
    | cons c r => have := c.utf8Size_pos; simp [Rs.bytesOf]; omega
  have hend : Rs.endsWith (String.ofList (key ++ '=' :: '"' :: (esc v ++ ['"']))) (Rs.pChar '"') = true := by
    have := endsWith_quote (key ++ '=' :: '"' :: esc v)
    simpa only [List.append_assoc, List.cons_append] using this
  have e1 : Rs.bytesOf (key ++ ['=']) = Rs.bytesOf key + 1 := by
    have h : Char.utf8Size '=' = 1 := by decide
    simp [Rs.bytesOf, h]
  have e2 : Rs.bytesOf (key ++ ['=', '"']) = Rs.bytesOf key + 2 := by
    have h : Char.utf8Size '=' = 1 := by decide
    have h' : Char.utf8Size '"' = 1 := by decide
    simp [Rs.bytesOf, h, h']
  have s1 : Rs.sliceStr (String.ofList (key ++ '=' :: '"' :: (esc v ++ ['"']))) 0 ((Rs.bytesOf key : Int) + 1)
      = String.ofList (key ++ ['=']) := by
    have := sliceStr_mid [] (key ++ ['=']) ('"' :: (esc v ++ ['"']))
    rw [e1] at this
    simpa [Rs.bytesOf] using this
  have s2 : Rs.sliceStr (String.ofList (key ++ '=' :: '"' :: (esc v ++ ['"']))) ((Rs.bytesOf key : Int) + 2)
      (Rs.slen (String.ofList (key ++ '=' :: '"' :: (esc v ++ ['"']))))
      = String.ofList (esc v ++ ['"']) := by
    have := sliceStr_mid (key ++ ['=', '"']) (esc v ++ ['"']) []
    rw [e2, List.append_nil] at this
    have hs : Rs.slen (String.ofList (key ++ '=' :: '"' :: (esc v ++ ['"'])))
        = ((Rs.bytesOf key + 2 : ℕ) : Int) + Rs.bytesOf (esc v ++ ['"']) := by
      rw [slen_ofList, ← e2]
      unfold Rs.bytesOf
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
      push_cast; ring
    rw [hs]
    simpa using this
  have hlen' : (esc v ++ ['"']).length < (List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1)).length := by
    rw [List.length_range', List.length_append]; simp; omega
  have run := unquote_run _ _ hlen' (String.ofList (key ++ ['=']))
  rw [unquoteSpec_esc] at run
  rw [show String.ofList (key ++ '=' :: v) = String.ofList ((String.ofList (key ++ ['='])).toList ++ v) by simp, ← run]
  unfold Gen.proj_words.unquote
  simp only [hfind, hend]
  rw [if_neg (by simp [hpos])]
  simp only [s1, s2, String.empty_append, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [show Rs.chars (String.ofList (esc v ++ ['"'])) = (esc v ++ ['"']).toArray by simp [Rs.chars]]
  rfl

/-! ## `split` -/

theorem splitSpec_plain (w rest : List Char) (hw : ∀ c ∈ w, Rs.isWs c = false ∧ c ≠ '"')
    (hr : rest.head? ≠ some '"') (ws : Array String) (cur : String) :
    splitSpec ws cur false (w ++ rest) = splitSpec ws (String.ofList (cur.toList ++ w)) false rest := by
  induction w generalizing cur with
  | nil => simp
  | cons c r ih =>
    have hc := hw c (by simp)
    have hn : (r ++ rest).head? ≠ some '"' := by
      cases r with
      | nil => exact hr
      | cons d t => simpa using (hw d (by simp)).2
    rw [List.cons_append, splitSpec, if_neg (by simp), if_neg (fun h => hn h.2), if_neg (by simp [hc.1]),
      ih (fun d hd => hw d (by simp [hd]))]
    simp

theorem splitSpec_quoted (v rest : List Char) (hr : rest.head? ≠ some '"') (ws : Array String) (cur : String) :
    splitSpec ws cur true (esc v ++ '"' :: rest) = splitSpec ws (String.ofList (cur.toList ++ esc v ++ ['"'])) false rest := by
  induction v generalizing cur with
  | nil =>
    simp only [esc, List.nil_append]
    rw [splitSpec, if_pos rfl, if_pos rfl, if_neg hr]
    exact congrArg (fun s => splitSpec ws s false rest) (String.toList_inj.mp (by simp))
  | cons c r ih =>
    by_cases h : c = '"'
    · subst h
      simp only [esc, if_true, List.cons_append]
      rw [splitSpec]
      simp only [if_true, List.head?_cons, List.tail_cons]
      rw [ih]; simp
    · simp only [esc, if_neg h, List.cons_append]
      rw [splitSpec, if_pos rfl, if_neg h, ih]; simp

/-- A quoted value is one word whatever it holds, blanks and quotes included, and `unquote` gives it back. -/
theorem split_unquote_quoted (key v : List Char) (hk : key ≠ []) (he : '=' ∉ key)
    (hw : ∀ c ∈ key, Rs.isWs c = false ∧ c ≠ '"') (hlen : key.length + (esc v).length + 3 < Rs.loopFuel) :
    (Gen.proj_words.split (α := α) (String.ofList (key ++ '=' :: '"' :: (esc v ++ ['"'])))).map
        (Gen.proj_words.unquote (α := α))
      = #[String.ofList (key ++ '=' :: v)] := by
  have hsplit : Gen.proj_words.split (α := α) (String.ofList (key ++ '=' :: '"' :: (esc v ++ ['"'])))
      = #[String.ofList (key ++ '=' :: '"' :: (esc v ++ ['"']))] := by
    rw [split_eq _ (by rw [String.toList_ofList]; simp; omega), String.toList_ofList,
      splitSpec_plain key _ hw (by simp), splitSpec, if_neg (by simp), if_pos (by simp), List.tail_cons,
      splitSpec_quoted v [] (by simp), splitSpec]
    rw [if_pos (by rw [String.isEmpty_iff, ← String.toList_inj]; simp)]
    rw [show (#[] : Array String).push = fun x => #[x] from rfl]
    simp only [Array.push, List.concat_eq_append, List.nil_append, Array.mk.injEq, List.cons.injEq, and_true]
    apply String.toList_inj.mp
    simp
  rw [hsplit]
  simp only [List.map_toArray, List.map_cons, List.map_nil]
  rw [unquote_quoted key v hk he (by omega)]

end ProjModel.TextE2

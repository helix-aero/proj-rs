import ProjProofs.LemmasC
import ProjModel.Gen.engine.s04
import ProjModel.Gen.crs_text
import ProjModel.Gen.network_download.s03
import ProjModel.Gen.projsync

/-! # Words: the parts of a pipeline, unknown keys, escapes of JSON; when a file is fetched again -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.R5Words

open LotC

variable {α : Type} [Num α]

/-- Words put after a text with one space between two of them, an empty text taking no space. -/
def r5_glue (text : String) (words : List String) : String :=
  words.foldl (fun t w => (if t.isEmpty = true then t else t.push ' ') ++ w) text

/-- A word that ends a step: `step`, with any number of `+` before it. -/
def r5_is_step (w : String) : Bool := decide (Rs.trimStartMatches w (Rs.pChar '+') = "step")

private def r5_one (w : String) (parts : Array String) : Array String :=
  if Rs.trimStartMatches w (Rs.pChar '+') = "step" then parts.push ""
  else
    let k := Int.ofNat parts.size - 1
    let parts := if ¬ ((Rs.idx parts k).isEmpty = true) then Rs.setIdx parts k ((Rs.idx parts k).push ' ') else parts
    Rs.setIdx parts k ((Rs.idx parts k) ++ w)

private theorem r5_last (init : Array String) (a : String) : Rs.idx (init.push a) (Int.ofNat (init.push a).size - 1) = a := by
  have e : (Int.ofNat (init.push a).size - 1).toNat = init.size := by simp
  rw [idx_eq _ _ (by rw [e]; simp)]
  simp [e]

private theorem r5_set_last (init : Array String) (a b : String) : Rs.setIdx (init.push a) (Int.ofNat (init.push a).size - 1) b = init.push b := by
  have e : (Int.ofNat (init.push a).size - 1).toNat = init.size := by simp
  unfold Rs.setIdx
  rw [e]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.size_push, Array.size_setIfInBounds] at h1 h2
    by_cases h : i = init.size
    · subst h; simp
    · have : i < init.size := by omega
      rw [Array.getElem_setIfInBounds_ne (by simp; omega) (Ne.symm h), Array.getElem_push_lt this, Array.getElem_push_lt this]

private theorem r5_one_push (w : String) (init : Array String) (a : String) (h : r5_is_step w = false) :
    r5_one w (init.push a) = init.push (r5_glue a [w]) := by
  unfold r5_is_step at h
  have h := of_decide_eq_false h
  unfold r5_one r5_glue
  simp only [h, ite_false, List.foldl_cons, List.foldl_nil]
  rw [r5_last]
  by_cases c : a.isEmpty = true
  · simp only [c, not_true_eq_false, ite_false, ite_true]
    rw [r5_last, r5_set_last]
  · simp only [c, not_false_eq_true, ite_true, Bool.false_eq_true, ite_false]
    rw [r5_set_last]
    have e : Int.ofNat (init.push a).size - 1 = Int.ofNat (init.push (a.push ' ')).size - 1 := by simp
    rw [e, r5_last, r5_set_last]

private theorem r5_fold (l : List String) (init : Array String) (a : String) (h : List String) (t : List (List String))
    (e : l.splitOnP r5_is_step = h :: t) :
    (l.foldl (fun p w => r5_one w p) (init.push a)).toList = init.toList ++ r5_glue a h :: t.map (r5_glue "") := by
  induction l generalizing init a h t with
  | nil => cases e; simp [r5_glue]
  | cons w l ih =>
    rw [List.foldl_cons]
    rw [List.splitOnP_cons_eq_ite_modifyHead] at e
    cases hs : l.splitOnP r5_is_step with
    | nil => exact absurd hs (List.splitOnP_ne_nil _ _)
    | cons h' t' =>
      rw [hs] at e
      by_cases k : r5_is_step w = true
      · rw [ite_eq_left k] at e
        cases e
        have e : r5_one w (init.push a) = (init.push a).push "" := by
          unfold r5_one
          rw [ite_eq_left (of_decide_eq_true k)]
        rw [e, ih _ _ _ _ hs]
        simp [r5_glue]
      · rw [ite_eq_right k] at e
        cases e
        rw [r5_one_push w init a (by simpa using k), ih _ _ _ _ hs]
        rfl

/-- The parts of a pipeline are the runs of words between the words `step`, in order and with their words in order, one space between two of them; a run without a word is
left out, and nothing else. -/
theorem r5_split_pipeline (d : String) : (Gen.engine.split_pipeline (α := α) d).toList =
    (((Gen.proj_words.split (α := α) (Gen.proj_words.shrink (α := α) d)).toList.splitOnP r5_is_step).map (r5_glue "")).filter (fun part => !part.isEmpty) := by
  unfold Gen.engine.split_pipeline
  generalize Gen.proj_words.split (α := α) (Gen.proj_words.shrink (α := α) d) = l
  obtain ⟨l⟩ := l
  dsimp only
  cases hs : l.splitOnP r5_is_step with
  | nil => exact absurd hs (List.splitOnP_ne_nil _ _)
  | cons h t =>
    have k := r5_fold l #[] "" h t hs
    have body : (fun (w : String) (parts : Array String) => (pure (ForInStep.yield (r5_one w parts)) : Id (ForInStep (Array String)))) =
        (fun token parts => do
          if (Rs.trimStartMatches token (Rs.pChar '+')) = "step" then
            pure (ForInStep.yield (parts.push ""))
          else
            let t'2 := Int.ofNat parts.size - 1
            let t'5 := t'2
            if ¬ ((Rs.idx parts t'5).isEmpty = true) then
              let parts := Rs.setIdx parts t'5 ((Rs.idx parts t'5).push ' ')
              pure (ForInStep.yield (Rs.setIdx parts t'5 ((Rs.idx parts t'5) ++ token)))
            else pure (ForInStep.yield (Rs.setIdx parts t'5 ((Rs.idx parts t'5) ++ token)))) := by
      funext w parts
      unfold r5_one
      dsimp only
      split_ifs <;> rfl
    have loop : (forIn l (#[""] : Array String) (fun w parts => (pure (ForInStep.yield (r5_one w parts)) : Id (ForInStep (Array String)))) : Id (Array String)) =
        l.foldl (fun p w => r5_one w p) #[""] := by
      rw [List.forIn_pure_yield_eq_foldl]; rfl
    rw [body] at loop
    simp only [Id.run, List.forIn_toArray]
    erw [loop]
    show (Array.filter _ _).toList = _
    rw [Array.toList_filter]
    have k' : (l.foldl (fun p w => r5_one w p) #[""]).toList = List.map (r5_glue "") (h :: t) := by simpa using k
    rw [k']

private theorem r5_until {β ε : Type} (l : List β) (ok : β → Bool) (e : β → ε) (body : β → Unit → Except ε (ForInStep Unit))
    (hb : ∀ b, body b () = if ok b = true then .ok (.yield ()) else .error (e b)) :
    (forIn l () body : Except ε Unit) = match l.find? (fun b => !ok b) with | none => .ok () | some b => .error (e b) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.forIn_cons, hb]
    cases h : ok b with
    | true => simp only [List.find?_cons, h, ite_true, Bool.not_true]; exact ih
    | false => simp only [List.find?_cons, h, Bool.not_false, Bool.false_eq_true, ite_false]; rfl

/-- The keys of a definition are refused exactly when one of them is neither a general key, nor one of the operation, nor one of the projection that `ob_tran` turns; the
refusal names the first such key of the definition. -/
theorem r5_check_keys (name : String) (p : Gen.engine.Params) (own : Array String) (h : Gen.engine.own_keys (α := α) name = some own) :
    let turned := if name = "ob_tran" then ((Gen.engine.Params.text (α := α) p "o_proj").bind (Gen.engine.own_keys (α := α))).getD #[] else #[]
    let known := fun key => (Gen.engine.GLOBAL_KEYS (α := α)).contains key || own.contains key || turned.contains key
    Gen.engine.check_keys (α := α) name p = match (Gen.engine.Params.keys (α := α) p).toList.find? (fun key => !known key) with
      | none => .ok () | some key => .error (.UnknownParameter key) := by
  intro turned known
  unfold Gen.engine.check_keys
  rw [h]
  dsimp only
  have k := r5_until (Gen.engine.Params.keys (α := α) p).toList known (fun key => Gen.engine.CreateError.UnknownParameter key)
  rw [← Array.forIn_toList]
  rw [k]
  · cases (Gen.engine.Params.keys (α := α) p).toList.find? (fun key => !known key) <;> rfl
  · intro b
    have e : known b = true ↔ (((Gen.engine.GLOBAL_KEYS (α := α)).contains b = true ∨ own.contains b = true) ∨ turned.contains b = true) := by
      simp only [known, Bool.or_eq_true]
    by_cases q : known b = true
    · rw [ite_eq_left q, ite_eq_left (e.1 q)]; rfl
    · rw [ite_eq_right q, ite_eq_right (fun r => q (e.2 r))]; rfl

private theorem r5_radix (a b c d : Char) (x y z w : Int) (ha : Rs.toDigit a 16 = some x) (hb : Rs.toDigit b 16 = some y) (hc : Rs.toDigit c 16 = some z)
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

/-- Four hexadecimal digits after `\u` are read as the number they write, and the four are passed. -/
theorem r5_hex4 (p : Gen.crs_text.JsonParser) (a b c d : Char) (x y z w : Int) (h0 : 0 ≤ p.index) (hs : p.index + 4 ≤ Int.ofNat p.bytes.size)
    (hx : (Rs.slice p.bytes p.index (p.index + 4)).all (fun x => Rs.isHex x) = true)
    (ht : Rs.fromUtf8 (Rs.slice p.bytes p.index (p.index + 4)) = .ok (String.ofList [a, b, c, d]))
    (ha : Rs.toDigit a 16 = some x) (hb : Rs.toDigit b 16 = some y) (hc : Rs.toDigit c 16 = some z) (hd : Rs.toDigit d 16 = some w) :
    p.hex4 (α := α) = .ok (4096 * x + 256 * y + 16 * z + w, { p with index := p.index + 4 }) := by
  have rd := r5_radix a b c d x y z w ha hb hc hd
  unfold Gen.crs_text.JsonParser.hex4
  dsimp only
  rw [ite_eq_left ⟨by omega, hs⟩]
  simp only [Option.filter, hx, ite_true, Rs.okOr, except_bind_ok, ht, Except.mapError, rd]
  rfl

private theorem r5_char (n : Int) (h0 : 0 ≤ n) (h1 : n < 55296 ∨ 57344 ≤ n) (h2 : n < 1114112) : Rs.charOf n = some (Char.ofNat n.toNat) := by
  unfold Rs.charOf
  rw [ite_eq_left ⟨h0, by unfold Nat.isValidChar; omega⟩]

/-- Two escapes that make a pair, a high half then a low half, are read as one character beyond 65535, the one Unicode gives them, and never refused; an escape that is no half of
a pair is the character with this number. -/
theorem r5_surrogates (p q r : Gen.crs_text.JsonParser) (hi lo : Int) (h : p.hex4 (α := α) = .ok (hi, q)) :
    ((hi < 55296 ∨ 57344 ≤ hi) → 0 ≤ hi → hi < 65536 → p.unicode_escape (α := α) = .ok (Char.ofNat hi.toNat, q)) ∧
    (55296 ≤ hi → hi < 56320 → q.index + 2 ≤ Int.ofNat q.bytes.size → Rs.slice q.bytes q.index (q.index + 2) = #[92, 117] →
      Gen.crs_text.JsonParser.hex4 (α := α) { q with index := q.index + 2 } = .ok (lo, r) → 56320 ≤ lo → lo < 57344 →
      p.unicode_escape (α := α) = .ok (Char.ofNat (65536 + (hi - 55296) * 1024 + (lo - 56320)).toNat, r)) := by
  constructor
  · intro h1 h2 h3
    unfold Gen.crs_text.JsonParser.unicode_escape
    simp only [h, except_bind_ok]
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega), r5_char hi h2 h1 (by omega)]
    rfl
  · intro h1 h2 h3 h4 h5 h6 h7
    unfold Gen.crs_text.JsonParser.unicode_escape
    simp only [h, except_bind_ok]
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega), ite_eq_left (show q.index ≤ q.index + 2 ∧ _ from ⟨by omega, h3⟩), h4,
      ite_eq_right (by simp), h5, except_bind_ok]
    dsimp only
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
    have e : (65536 : Int) + Rs.shl (hi - 55296) 10 + (lo - 56320) = 65536 + (hi - 55296) * 1024 + (lo - 56320) := by
      unfold Rs.shl; norm_num
    rw [e, r5_char _ (by omega) (by omega) (by omega)]
    rfl

/-- In the list of the files of projsync: four hexadecimal digits after `\u` are read as the number they write, and the four are passed. -/
theorem r5_sync_hex4 (p : Gen.projsync.Reader) (a b c d : Char) (x y z w : Int) (h0 : 0 ≤ p.position) (hs : p.position + 4 ≤ Int.ofNat p.bytes.size)
    (hx : (Rs.slice p.bytes p.position (p.position + 4)).all (fun x => Rs.isHex x) = true)
    (ht : Rs.fromUtf8 (Rs.slice p.bytes p.position (p.position + 4)) = .ok (String.ofList [a, b, c, d]))
    (ha : Rs.toDigit a 16 = some x) (hb : Rs.toDigit b 16 = some y) (hc : Rs.toDigit c 16 = some z) (hd : Rs.toDigit d 16 = some w) :
    p.hex4 (α := α) = .ok (4096 * x + 256 * y + 16 * z + w, { p with position := p.position + 4 }) := by
  have rd := r5_radix a b c d x y z w ha hb hc hd
  unfold Gen.projsync.Reader.hex4
  dsimp only
  rw [ite_eq_left ⟨by omega, hs⟩]
  simp only [Option.filter, hx, ite_true, Rs.okOr, except_bind_ok, ht, Except.mapError, rd]
  rfl

/-- In the list of the files of projsync: two escapes that make a pair, a high half then a low half, are read as one character beyond 65535, the one Unicode gives them, and never refused; an escape that is no half of
a pair is the character with this number. -/
theorem r5_sync_surrogates (p q r : Gen.projsync.Reader) (hi lo : Int) (h : p.hex4 (α := α) = .ok (hi, q)) :
    ((hi < 55296 ∨ 57344 ≤ hi) → 0 ≤ hi → hi < 65536 → p.unicode_escape (α := α) = .ok (Char.ofNat hi.toNat, q)) ∧
    (55296 ≤ hi → hi < 56320 → q.position + 2 ≤ Int.ofNat q.bytes.size → Rs.slice q.bytes q.position (q.position + 2) = #[92, 117] →
      Gen.projsync.Reader.hex4 (α := α) { q with position := q.position + 2 } = .ok (lo, r) → 56320 ≤ lo → lo < 57344 →
      p.unicode_escape (α := α) = .ok (Char.ofNat (65536 + (hi - 55296) * 1024 + (lo - 56320)).toNat, r)) := by
  constructor
  · intro h1 h2 h3
    unfold Gen.projsync.Reader.unicode_escape
    simp only [h, except_bind_ok]
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega), r5_char hi h2 h1 (by omega)]
    rfl
  · intro h1 h2 h3 h4 h5 h6 h7
    unfold Gen.projsync.Reader.unicode_escape
    simp only [h, except_bind_ok]
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega), ite_eq_left (show q.position ≤ q.position + 2 ∧ _ from ⟨by omega, h3⟩), h4,
      ite_eq_right (by simp), h5, except_bind_ok]
    dsimp only
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
    have e : (65536 : Int) + Rs.shl (hi - 55296) 10 + (lo - 56320) = 65536 + (hi - 55296) * 1024 + (lo - 56320) := by
      unfold Rs.shl; norm_num
    rw [e, r5_char _ (by omega) (by omega) (by omega)]
    rfl

/-- A file is said not to need a download only when its address names no file, or when the file is in the directory of the user; so a grid that is not there is always asked for. -/
theorem r5_download_not_needed (ctx : Gen.network.GridContext α) (name : String) (ttl : Gen.proj.TtlSetting)
    (h : Gen.network_download.is_download_needed (α := α) ctx name ttl = .ok false) :
    ctx.enabled = true ∧ (Gen.network.cache_file_name (α := α) (Gen.network.build_url (α := α) ctx name) = none ∨
      ∃ file dir, Gen.network.cache_file_name (α := α) (Gen.network.build_url (α := α) ctx name) = some file ∧ ctx.writable_directory (α := α) = some dir ∧
        Gen.network.is_file_with (α := α) (ctx.file_api' (α := α)) (Rs.pathJoin dir file) = true) := by
  unfold Gen.network_download.is_download_needed at h
  cases he : ctx.enabled with
  | false => rw [he] at h; cases h
  | true =>
    refine ⟨rfl, ?_⟩
    rw [he, ite_eq_right (by decide)] at h
    dsimp only at h
    cases hf : Gen.network.cache_file_name (α := α) (Gen.network.build_url (α := α) ctx name) with
    | none => exact .inl rfl
    | some file =>
      right
      rw [hf] at h
      dsimp only at h
      cases hd : ctx.writable_directory (α := α) with
      | none => rw [hd] at h; cases h
      | some dir =>
        rw [hd] at h
        dsimp only at h
        refine ⟨file, dir, rfl, rfl, ?_⟩
        by_contra c
        rw [ite_eq_left c] at h
        cases h

end ProjModel.R5Words

import ProjProofs.Reals
import ProjModel.Gen.proj_words

/-! # `shrink`: what it does to the blanks, the `+` and the quoted values of a PROJ string -/

namespace ProjModel.TextE2S
open ProjModel
variable {α : Type} [Num α]
theorem getO_head {β : Type} (l : List β) : Rs.getO l.toArray 0 = l.head? := by cases l <;> rfl
theorem slice_tail {β : Type} (l : List β) : Rs.slice l.toArray 1 (Int.ofNat l.toArray.size) = l.tail.toArray := by
  cases l with
  | nil => rfl
  | cons a r => apply Array.toList_inj.mp; simp [Rs.slice, List.extract_eq_take_drop]
/-- The first pass: `+` at the start of a word, blanks and `;`, quoted values. -/
def pass1 (col : String) (blank q : Bool) : List Char → String
  | [] => col
  | c :: r =>
    if q = true then
      if c = '"' ∧ r.head? = some '"' then pass1 ((col.push c).push c) blank true r.tail
      else if c = '"' then pass1 (col.push c) blank false r
      else pass1 (col.push c) blank true r
    else
      let ch := if c = '+' ∧ (col.isEmpty = true ∨ blank = true) then ' ' else c
      if ch = '"' ∧ Rs.endsWith col (Rs.pChar '=') = true then pass1 (col.push ch) false true r
      else if Rs.isWs ch = true ∨ ch = ';' then
        if ¬ (blank = true) ∧ ¬ (col.isEmpty = true) then pass1 (col.push ' ') true false r
        else pass1 col true false r
      else pass1 (col.push ch) false false r
  termination_by l => l.length
  decreasing_by all_goals (simp_wf <;> omega)
/-- The second pass, one character: no blank stays around `=` and `,`. -/
def step2 (out : String) (c : Char) : String :=
  if out.isEmpty = true then out.push c
  else if c = '=' ∨ c = ',' then
    if Rs.endsWith out (Rs.pChar ' ') = true then (String.ofList out.toList.dropLast).push c else out.push c
  else if ¬ (c = ' ' ∧ (Rs.endsWith out (Rs.pChar '=') = true ∨ Rs.endsWith out (Rs.pChar ',') = true)) then out.push c
  else out
private abbrev State := String × Bool × Bool × Array Char
private def plain (s : State) (c : Char) (rest : Array Char) : Id (ForInStep State) :=
  if c = '"' ∧ Rs.endsWith s.1 (Rs.pChar '=') = true then pure (.yield (s.1.push c, false, true, rest))
  else if Rs.isWs c = true ∨ c = ';' then
    if ¬ s.2.1 = true ∧ ¬ s.1.isEmpty = true then pure (.yield (s.1.push ' ', true, s.2.2.1, rest))
    else pure (.yield (s.1, true, s.2.2.1, rest))
  else pure (.yield (s.1.push c, false, s.2.2.1, rest))
private def step1 (s : State) : Id (ForInStep State) :=
  match Rs.getO s.2.2.2 0 with
  | some ch =>
    let rest := Rs.slice s.2.2.2 1 (Int.ofNat s.2.2.2.size)
    let rest2 := Rs.slice rest 1 (Int.ofNat rest.size)
    if s.2.2.1 = true then
      if ch = '"' ∧ Rs.getO rest 0 = some '"' then
        pure (.yield ((s.1.push ch).push ch, s.2.1, s.2.2.1, rest2))
      else if ch = '"' then pure (.yield (s.1.push ch, s.2.1, false, rest))
      else pure (.yield (s.1.push ch, s.2.1, s.2.2.1, rest))
    else if ch = '+' ∧ (s.1.isEmpty = true ∨ s.2.1 = true) then plain s ' ' rest
    else plain s ch rest
  | _ => pure (.done (s.1, s.2.1, s.2.2.1, Rs.slice s.2.2.2 1 (Int.ofNat s.2.2.2.size)))
private theorem run1 (l : List ℕ) (cs : List Char) (h : cs.length < l.length) (col : String) (blank q : Bool) :
    (do
      let s ← forIn l ((col, blank, q, cs.toArray) : State) fun _ s => step1 s
      pure s.1 : Id String).run = pass1 col blank q cs := by
  induction l generalizing cs col blank q with
  | nil => simp at h
  | cons i l ih =>
    rw [List.forIn_cons]
    simp only [List.length_cons] at h
    cases cs with
    | nil =>
      simp only [step1, getO_head, List.head?_nil, pure_bind]
      rw [pass1]; rfl
    | cons c r =>
      rw [List.length_cons] at h
      have h1 : r.length < l.length := by omega
      have h2 : r.tail.length < l.length := by rw [List.length_tail]; omega
      conv_lhs => enter [1, 1, 1]; unfold step1
      simp only [getO_head, slice_tail, List.head?_cons, List.tail_cons]
      rw [pass1]
      cases q <;> simp only [Bool.false_eq_true, if_false, if_true, plain] <;> split_ifs <;> simp only [pure_bind] <;> first
        | exact ih _ h1 _ _ _
        | exact ih _ h2 _ _ _
private theorem pass2_loop (l : List Char) (out : String) (f : Char → String → Id (ForInStep String))
    (hf : ∀ c o, f c o = pure (.yield (step2 o c))) : (forIn l out f : Id String) = pure (l.foldl step2 out) := by
  induction l generalizing out with
  | nil => rfl
  | cons c r ih => rw [List.forIn_cons, hf]; simp only [pure_bind]; exact ih _
/-- The translated `shrink` is the two passes and the final trim, for a text under `loopFuel` characters. -/
theorem shrink_eq (text : String) (h : text.toList.length < Rs.loopFuel) :
    Gen.proj_words.shrink (α := α) text
      = Rs.trimEnd ((pass1 "" false false text.toList).toList.foldl step2 "") := by
  have hlen : text.toList.length < (List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1)).length := by
    rw [List.length_range']; omega
  rw [← run1 _ _ hlen "" false false]
  unfold Gen.proj_words.shrink
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [show Rs.chars text = text.toList.toArray from rfl]
  generalize List.range' 0 ((Rs.loopFuel - 0 + 1 - 1) / 1) = l at hlen ⊢
  change Rs.trimEnd (forIn (Rs.chars (Id.run (do
      let s ← forIn l (("", false, false, text.toList.toArray) : State)
        fun _ s => step1 s
      pure s.1))) "" (fun c o =>
        if o.isEmpty = true then pure (ForInStep.yield (o.push c))
        else
          if c = '=' ∨ c = ',' then
            if Rs.endsWith o (Rs.pChar ' ') = true then
              pure (ForInStep.yield ((String.ofList o.toList.dropLast).push c))
            else pure (ForInStep.yield (o.push c))
          else
            if ¬(c = ' ' ∧ (Rs.endsWith o (Rs.pChar '=') = true ∨ Rs.endsWith o (Rs.pChar ',') = true)) then
              pure (ForInStep.yield (o.push c))
            else pure (ForInStep.yield o)) : Id String) = _
  rw [run1 _ _ hlen, ← Array.forIn_toList, pass2_loop]
  · simp [Rs.chars]; rfl
  · intro c o
    unfold step2
    split_ifs <;> rfl
theorem endsWith_char (s : String) (c : Char) : Rs.endsWith s (Rs.pChar c) = true ↔ s.toList.getLast? = some c := by
  unfold Rs.endsWith
  rw [List.any_eq_true, ← String.length_toList]
  generalize s.toList = l
  constructor
  · rintro ⟨k, _, h⟩
    rw [beq_iff_eq] at h
    cases hd : l.drop k with
    | nil => rw [hd] at h; simp [Rs.pChar, Rs.pFn] at h
    | cons a t =>
      rw [hd] at h
      simp only [Rs.pChar, Rs.pFn] at h
      split at h
      · next hac =>
        have hl : l.length - k = 1 := (Option.some.inj h).symm
        have : t = [] := by
          have := congrArg List.length hd
          rw [List.length_drop, List.length_cons, hl] at this
          exact List.length_eq_zero_iff.mp (by omega)
        subst this
        rw [← List.take_append_drop k l, hd, List.getLast?_concat]
        simp_all
      · simp at h
  · intro h
    obtain ⟨i, hi⟩ := List.getLast?_eq_some_iff.mp h
    refine ⟨i.length, ?_, ?_⟩
    · rw [List.mem_range, hi]; simp
    · rw [beq_iff_eq, hi, List.drop_left' rfl]
      simp [Rs.pChar, Rs.pFn]
/-- Two neighbours that the second pass leaves alone. -/
def Apart (a b : Char) : Prop := ¬ (a = ' ' ∧ (b = '=' ∨ b = ',')) ∧ ¬ (b = ' ' ∧ (a = '=' ∨ a = ','))
theorem pass2_id (l : List Char) (out : String) (h : (out.toList ++ l).IsChain Apart) :
    (l.foldl step2 out).toList = out.toList ++ l := by
  induction l generalizing out with
  | nil => simp
  | cons c r ih =>
    have hs : step2 out c = out.push c := by
      unfold step2
      by_cases he : out.isEmpty = true
      · rw [if_pos he]
      rw [if_neg he]
      have hab : ∀ a, out.toList.getLast? = some a → Apart a c := by
        intro a ha
        obtain ⟨i, hi⟩ := List.getLast?_eq_some_iff.mp ha
        rw [hi, List.append_assoc] at h
        exact (List.isChain_cons_cons.mp h.right_of_append).1
      split_ifs with h1 h2 h3
      · exact absurd ⟨rfl, h1⟩ (hab ' ' ((endsWith_char _ _).mp h2)).1
      · rfl
      · rcases h3 with ⟨hc, h4 | h4⟩
        · exact absurd ⟨hc, Or.inl rfl⟩ (hab '=' ((endsWith_char _ _).mp h4)).2
        · exact absurd ⟨hc, Or.inr rfl⟩ (hab ',' ((endsWith_char _ _).mp h4)).2
      · rfl
    rw [List.foldl_cons, hs, ih _ (by simpa using h)]
    simp
/-- A character the first pass copies as it is. -/
def Plain (c : Char) : Prop := Rs.isWs c = false ∧ c ≠ ';' ∧ c ≠ '"'
theorem pass1_plain (w rest : List Char) (hw : ∀ c ∈ w, Plain c) (col : String) (blank : Bool)
    (hp : w.head? ≠ some '+' ∨ (col.isEmpty = false ∧ blank = false)) (hne : w ≠ []) :
    pass1 col blank false (w ++ rest) = pass1 (String.ofList (col.toList ++ w)) false false rest := by
  induction w generalizing col blank with
  | nil => exact absurd rfl hne
  | cons c r ih =>
    have hc := hw c (by simp)
    have hplus : ¬ (c = '+' ∧ (col.isEmpty = true ∨ blank = true)) := by
      rintro ⟨rfl, h⟩
      rcases hp with hp | ⟨h1, h2⟩
      · simp at hp
      · simp [h1, h2] at h
    have hpush : (col.push c).isEmpty = false := by
      rw [Bool.eq_false_iff, Ne, String.isEmpty_iff, ← String.toList_inj]; simp
    rw [List.cons_append, pass1, if_neg (by simp)]
    simp only [if_neg hplus]
    rw [if_neg (fun h => hc.2.2 h.1), if_neg (by simp [hc.1, hc.2.1])]
    by_cases hr : r = []
    · subst hr
      exact congrArg (fun s => pass1 s false false rest) (String.toList_inj.mp (by simp))
    · rw [ih (fun d hd => hw d (by simp [hd])) _ _ (Or.inr ⟨hpush, rfl⟩) hr]
      simp
/-- A word of a PROJ string: not empty, no blank, `;` or quote, no `=` or `,` at its ends, no `+` in front. -/
structure Word (w : List Char) : Prop where
  ne : w ≠ []
  plain : ∀ c ∈ w, Plain c
  plus : w.head? ≠ some '+'
  first : ∀ c, w.head? = some c → c ≠ '=' ∧ c ≠ ','
  last : ∀ c, w.getLast? = some c → c ≠ '=' ∧ c ≠ ','
theorem chain_noSpace (w : List Char) (h : ∀ c ∈ w, c ≠ ' ') : w.IsChain Apart := by
  induction w with
  | nil => exact .nil
  | cons a r ih =>
    refine List.isChain_cons.mpr ⟨fun b hb => ?_, ih fun c hc => h c (by simp [hc])⟩
    have hb' : b ∈ r := List.mem_of_head? hb
    exact ⟨fun x => h a (by simp) x.1, fun x => h b (by simp [hb']) x.1⟩
theorem Word.noSpace {w : List Char} (h : Word w) : ∀ c ∈ w, c ≠ ' ' := by
  intro c hc he; have := (h.plain c hc).1; subst he
  exact absurd this (by decide)
private theorem joined_chain (ws : List (List Char)) (hws : ∀ w ∈ ws, Word w) (w0 : List Char) (h0 : Word w0) :
    (w0 ++ ws.flatMap (fun w => ' ' :: w)).IsChain Apart ∧
      ∀ c, (w0 ++ ws.flatMap (fun w => ' ' :: w)).getLast? = some c → Rs.isWs c = false := by
  induction ws generalizing w0 with
  | nil =>
    simp only [List.flatMap_nil, List.append_nil]
    exact ⟨chain_noSpace _ h0.noSpace, fun c hc => (h0.plain c (List.mem_of_getLast? hc)).1⟩
  | cons w r ih =>
    have hw := hws w (by simp)
    obtain ⟨hc, hl⟩ := ih (fun x hx => hws x (by simp [hx])) w hw
    simp only [List.flatMap_cons, List.cons_append]
    constructor
    · refine (chain_noSpace _ h0.noSpace).append (List.isChain_cons.mpr ⟨fun b hb => ?_, hc⟩) fun a ha b hb => ?_
      · have hb' : w.head? = some b := by
          cases hwc : w with
          | nil => exact absurd hwc hw.ne
          | cons x t => rw [hwc] at hb; simpa using hb
        have hbs : b ≠ ' ' := hw.noSpace b (List.mem_of_head? hb')
        refine ⟨fun x => ?_, fun x => hbs x.1⟩
        rcases x.2 with h | h
        · exact (hw.first b hb').1 h
        · exact (hw.first b hb').2 h
      · have hbs : b = ' ' := by simpa using hb.symm
        refine ⟨fun x => h0.noSpace a (List.mem_of_getLast? ha) x.1, fun x => ?_⟩
        rcases x.2 with h | h
        · exact (h0.last a ha).1 h
        · exact (h0.last a ha).2 h
    · intro c hcl
      apply hl c; have hne : w ++ r.flatMap (fun w => ' ' :: w) ≠ [] := by simp [hw.ne]
      rwa [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_of_ne_nil hne] at hcl
theorem trimEnd_id (l : List Char) (h : ∀ c, l.getLast? = some c → Rs.isWs c = false) :
    Rs.trimEnd (String.ofList l) = String.ofList l := by
  unfold Rs.trimEnd Rs.dropWs
  rw [String.toList_ofList]
  cases hr : l.reverse with
  | nil => simp_all
  | cons a t =>
    have ha : l.getLast? = some a := by rw [List.getLast?_eq_head?_reverse, hr]; rfl
    rw [List.dropWhile_cons_of_neg (by simp [h a ha]), ← hr, List.reverse_reverse]
private theorem pass1_words (ws : List (List Char)) (hws : ∀ w ∈ ws, Word w) (col : String) (hc : col.isEmpty = false) :
    pass1 col false false (ws.flatMap (fun w => ' ' :: '+' :: w)) =
      String.ofList (col.toList ++ ws.flatMap (fun w => ' ' :: w)) := by
  induction ws generalizing col with
  | nil => simp [pass1]
  | cons w r ih =>
    have hw := hws w (by simp)
    have hsp : Rs.isWs ' ' = true := by decide
    have e1 : ∀ t, pass1 col false false (' ' :: t) = pass1 (col.push ' ') true false t := by
      intro t; rw [pass1]
      simp [hsp, hc]
    have e2 : ∀ t, pass1 (col.push ' ') true false ('+' :: t) = pass1 (col.push ' ') true false t := by
      intro t; rw [pass1]
      simp [hsp]
    simp only [List.flatMap_cons, List.cons_append]
    rw [e1, e2, pass1_plain w _ hw.plain _ _ (Or.inl hw.plus) hw.ne,
      ih (fun x hx => hws x (by simp [hx]))]
    · simp
    · rw [Bool.eq_false_iff, Ne, String.isEmpty_iff, ← String.toList_inj]; simp [hw.ne]
/-- `+a +b +c` shrinks to `a b c`: each `+` in front of a word goes, one blank stays between words. -/
theorem shrink_words (w0 : List Char) (ws : List (List Char)) (h0 : Word w0) (hws : ∀ w ∈ ws, Word w)
    (hlen : ('+' :: w0 ++ ws.flatMap (fun w => ' ' :: '+' :: w)).length < Rs.loopFuel) :
    Gen.proj_words.shrink (α := α) (String.ofList ('+' :: w0 ++ ws.flatMap (fun w => ' ' :: '+' :: w)))
      = String.ofList (w0 ++ ws.flatMap (fun w => ' ' :: w)) := by
  rw [shrink_eq _ (by rwa [String.toList_ofList]), String.toList_ofList]
  have hsp : Rs.isWs ' ' = true := by decide
  have e1 : ∀ t, pass1 "" false false ('+' :: t) = pass1 "" true false t := by
    intro t; rw [pass1]
    simp [hsp]
  have e0 : pass1 "" true false (w0 ++ ws.flatMap (fun w => ' ' :: '+' :: w))
      = pass1 (String.ofList w0) false false (ws.flatMap (fun w => ' ' :: '+' :: w)) := by
    rw [pass1_plain w0 _ h0.plain _ _ (Or.inl h0.plus) h0.ne]
    simp
  have hne : (String.ofList w0).isEmpty = false := by rw [Bool.eq_false_iff, Ne, String.isEmpty_iff, ← String.toList_inj]; simp [h0.ne]
  rw [List.cons_append, e1, e0, pass1_words ws hws _ hne, String.toList_ofList]
  obtain ⟨hc, hl⟩ := joined_chain ws hws w0 h0
  have h2 := pass2_id (w0 ++ ws.flatMap (fun w => ' ' :: w)) "" (by simpa using hc)
  simp only [String.toList_empty, List.nil_append] at h2
  rw [String.toList_ofList, ← String.ofList_toList (s := List.foldl step2 "" _), h2]
  exact trimEnd_id _ hl
/-- A quoted value comes out of `shrink` as it went in, blanks included, if it holds no `=` and no `,`. -/
theorem shrink_quoted (key v : List Char) (hk : key ≠ []) (hp : ∀ c ∈ key, Plain c) (h0 : key.head? ≠ some '+')
    (hv : '=' ∉ v ∧ ',' ∉ v) (hlen : (key ++ '=' :: '"' :: (v ++ ['"'])).length < Rs.loopFuel)
    (hq : '"' ∉ v) :
    Gen.proj_words.shrink (α := α) (String.ofList (key ++ '=' :: '"' :: (v ++ ['"'])))
      = String.ofList (key ++ '=' :: '"' :: (v ++ ['"'])) := by
  have inside : ∀ (w : List Char) (col : String), '"' ∉ w →
      pass1 col false true (w ++ ['"']) = String.ofList (col.toList ++ w ++ ['"']) := by
    intro w
    induction w with
    | nil =>
      intro col _; simp [pass1]
      exact String.toList_inj.mp (by simp)
    | cons c r ih =>
      intro col h
      simp only [List.mem_cons, not_or] at h
      rw [List.cons_append, pass1, if_pos rfl, if_neg (fun x => h.1 x.1.symm), if_neg (Ne.symm h.1), ih _ h.2]
      simp
  have open_ : ∀ col : String, pass1 col false false ('=' :: '"' :: (v ++ ['"']))
      = String.ofList (col.toList ++ '=' :: '"' :: (v ++ ['"'])) := by
    intro col; have he : Rs.endsWith (col.push '=') (Rs.pChar '=') = true := (endsWith_char _ _).mpr (by simp)
    have s1 : Rs.isWs '=' = false := by decide
    rw [pass1]
    simp only [Bool.false_eq_true, false_or, if_false, show ('=' = '+') = False by simp, false_and,
      show ('=' = '"') = False by simp, s1, show ('=' = ';') = False by simp, or_self]
    rw [pass1]
    simp only [Bool.false_eq_true, false_or, if_false, show ('"' = '+') = False by simp, false_and, he, true_and, if_true]
    rw [inside v _ hq]; simp
  rw [shrink_eq _ (by rwa [String.toList_ofList]), String.toList_ofList, pass1_plain key _ hp _ _ (Or.inl h0) hk, open_]
  simp only [String.toList_ofList, String.toList_empty, List.nil_append]
  have hc : (key ++ '=' :: '"' :: (v ++ ['"'])).IsChain Apart := by
    have h1 : key.IsChain Apart :=
      chain_noSpace key fun c hc he => by subst he; exact absurd (hp _ hc).1 (by decide)
    have h2 : ('"' :: (v ++ ['"'])).IsChain Apart := by
      refine List.Pairwise.isChain (List.pairwise_of_forall_mem_list fun a ha b hb => ?_)
      have m : ∀ x ∈ '"' :: (v ++ ['"']), x ≠ '=' ∧ x ≠ ',' := by
        intro x hx
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx | rfl
        · decide
        · exact ⟨fun e => hv.1 (e ▸ hx), fun e => hv.2 (e ▸ hx)⟩
        · decide
      exact ⟨fun x => x.2.elim (m b hb).1 (m b hb).2, fun x => x.2.elim (m a ha).1 (m a ha).2⟩
    refine h1.append (List.isChain_cons_cons.mpr ⟨by unfold Apart; decide, h2⟩) fun a ha b hb => ?_
    have hb' : b = '=' := by simpa using hb.symm
    subst hb'
    have ha' : a ≠ ' ' := fun he => by
      subst he; exact absurd (hp _ (List.mem_of_getLast? ha)).1 (by decide)
    exact ⟨fun x => ha' x.1, fun x => absurd x.1 (by decide)⟩
  have h2 := pass2_id (key ++ '=' :: '"' :: (v ++ ['"'])) "" (by simpa using hc)
  simp only [String.toList_empty, List.nil_append] at h2
  rw [← String.ofList_toList (s := List.foldl step2 "" _), h2]
  refine trimEnd_id _ fun c hc => ?_
  have : c = '"' := by
    rw [show key ++ '=' :: '"' :: (v ++ ['"']) = (key ++ '=' :: '"' :: v) ++ ['"'] by simp, List.getLast?_concat] at hc
    exact (Option.some.inj hc).symm
  subst this; decide

end ProjModel.TextE2S

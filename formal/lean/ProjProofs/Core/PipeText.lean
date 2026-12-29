import ProjProofs.LemmasA
import ProjModel.Gen.iso19111.pipeline.s00

/-! # `iso19111::pipeline`: the text `render` writes on one line, and what `parse` reads back from it -/

set_option linter.unusedSimpArgs false

namespace ProjProofs.PipeText
open ProjModel ProjModel.Gen.iso19111.pipeline

theorem forIn_inv {β γ : Type} (I : γ → Prop) (f : β → γ → Id (ForInStep γ)) (g : β → γ → γ) (l : List β)
    (h : ∀ x ∈ l, ∀ s, I s → f x s = pure (.yield (g x s)) ∧ I (g x s)) (s : γ) (hs : I s) :
    forIn l s f = pure (l.foldl (fun s x => g x s) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp) s hs
    rw [List.forIn_cons, ha.1]
    exact ih (fun x hx => h x (by simp [hx])) _ ha.2

theorem forIn_app {β γ : Type} (I : γ → Prop) (f : β → γ → Id (ForInStep γ)) (key : γ → String) (add : β → List Char)
    (mk : γ → String → γ) (l : List β) (hk : ∀ s t, key (mk s t) = t) (hmk : ∀ s t u, mk (mk s t) u = mk s u)
    (hid : ∀ s, mk s (key s) = s) (hI : ∀ s t, I s → (key s).toList <+: t.toList → I (mk s t))
    (h : ∀ x ∈ l, ∀ s, I s → f x s = pure (.yield (mk s (String.ofList ((key s).toList ++ add x))))) (s : γ) (hs : I s) :
    forIn l s f = pure (mk s (String.ofList ((key s).toList ++ l.flatMap add))) := by
  induction l generalizing s with
  | nil => simp [hid]
  | cons a l ih =>
    rw [List.forIn_cons, h a (by simp) s hs]
    have hs' : I (mk s (String.ofList ((key s).toList ++ add a))) := hI _ _ hs (by simp)
    refine (ih (fun x hx => h x (by simp [hx])) _ hs').trans ?_
    simp [hk, hmk]

/-- `key` or `key=value`, a parameter as a token without its `+`. -/
def tok (p : Param) : String := if p.value = "" then p.key else p.key ++ "=" ++ p.value

/-- The tokens of one step after `+step`. -/
def bare (s : Step) : List String := (if s.inverted then ["inv"] else []) ++ ("proj=" ++ s.name) :: s.params.toList.map tok

def spaced (ts : List String) : List Char := ts.flatMap fun t => ' ' :: '+' :: t.toList

theorem isEmpty_false {s : String} (h : s.toList ≠ []) : s.isEmpty = false := by
  rw [Bool.eq_false_iff]; intro he
  rw [String.isEmpty_iff] at he
  exact h (by rw [he]; rfl)

theorem ne_toList {s : String} (h : s ≠ "") : s.toList ≠ [] := by
  intro hc; apply h; exact String.toList_inj.mp (by rw [hc]; rfl)

theorem kv_eq (p : Param) :
    (if p.value.isEmpty = false then ("+" ++ p.key).push '=' ++ p.value else "+" ++ p.key).toList = '+' :: (tok p).toList := by
  unfold tok
  by_cases h : p.value = ""
  · simp [h]
  · simp [isEmpty_false (ne_toList h), h]

/-- One step added to a one-line text: `head` is what precedes it. -/
def stepText (head : String) (s : Step) : List Char :=
  if head = "" then '+' :: ("proj=" ++ s.name).toList ++ spaced (s.params.toList.map tok)
  else head.toList ++ " +step".toList ++ spaced (bare s)

theorem params_loop (ps : List Param) (r line : String) (hl : line.toList ≠ []) :
    (forIn ps (r, line) fun param __s =>
        if param.value.isEmpty = false then
          if __s.2.isEmpty = false then
            (pure (ForInStep.yield (__s.1, __s.2.push ' ' ++ (("+" ++ param.key).push '=' ++ param.value))) : Id _)
          else pure (ForInStep.yield (__s.1, __s.2 ++ (("+" ++ param.key).push '=' ++ param.value)))
        else
          if __s.2.isEmpty = false then pure (ForInStep.yield (__s.1, __s.2.push ' ' ++ ("+" ++ param.key)))
          else pure (ForInStep.yield (__s.1, __s.2 ++ ("+" ++ param.key)))) =
      pure (r, String.ofList (line.toList ++ spaced (ps.map tok))) := by
  have h := forIn_app (β := Param) (γ := String × String) (fun s => s.2.toList ≠ []) (fun param __s =>
        if param.value.isEmpty = false then
          if __s.2.isEmpty = false then
            (pure (ForInStep.yield (__s.1, __s.2.push ' ' ++ (("+" ++ param.key).push '=' ++ param.value))) : Id _)
          else pure (ForInStep.yield (__s.1, __s.2 ++ (("+" ++ param.key).push '=' ++ param.value)))
        else
          if __s.2.isEmpty = false then pure (ForInStep.yield (__s.1, __s.2.push ' ' ++ ("+" ++ param.key)))
          else pure (ForInStep.yield (__s.1, __s.2 ++ ("+" ++ param.key))))
    (fun s => s.2) (fun p => ' ' :: '+' :: (tok p).toList) (fun s t => (s.1, t)) ps (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ => rfl) (fun s t hs hp h0 => hs (List.prefix_nil.mp (h0 ▸ hp))) (by
      intro p _ s hs
      have he : s.2.isEmpty = false := isEmpty_false hs
      have hk := kv_eq p
      by_cases hv : p.value.isEmpty = false
      · simp only [hv, he, if_true] at hk ⊢
        congr 3; apply String.toList_inj.mp
        simp [hk, String.toList_append, String.toList_push]
      · have hv' : p.value.isEmpty = true := by simpa using hv
        simp [hv', he] at hk ⊢
        congr 3; apply String.toList_inj.mp
        simp [hk, String.toList_append, String.toList_push]) (r, line) hl
  rw [h]
  simp [spaced, List.flatMap_map]

def stepOut (s : Step) (r : String) : String :=
  String.ofList (if r = "" then (if s.inverted then " +inv ".toList else []) ++ stepText "" s else stepText r s)

theorem render_body (steps : Array Step) (hn : ∀ s ∈ steps, s.name ≠ "") :
    PipelineFormatter.render (α := ℝ) ({ (default : PipelineFormatter) with steps := steps }) .Single =
      (let many := decide (Int.ofNat steps.size > 1 ∨ (Option.map (needs_pipeline (α := ℝ)) (Rs.getO steps 0)).getD false = true)
       let head := if many then "+proj=pipeline" else ""
       let out := steps.toList.foldl (fun r s => stepOut s r) head
       if out = "" then "+proj=noop" else out) := by
  unfold PipelineFormatter.render
  have hg : (default : PipelineFormatter).globals = #[] := rfl
  simp only [Id.run, hg, Array.isEmpty_empty, not_true_eq_false, or_false, ← Array.forIn_toList]
  simp only [Bool.false_eq_true, ↓reduceIte, false_and, if_false, List.forIn_nil, pure_bind, ite_self,
    Bool.not_eq_true, String.empty_append]
  rw [forIn_inv (fun _ => True) _ stepOut steps.toList ?h "+proj=pipeline" trivial,
    forIn_inv (fun _ => True) _ stepOut steps.toList ?h2 "" trivial]
  case' h | h2 =>
    intro step hs r _
    refine ⟨?_, trivial⟩
    have hname : step.name.isEmpty = false := isEmpty_false (ne_toList (hn step (by simpa using hs)))
    have hr0 : "".isEmpty = true := rfl
    have hstep : " +step".isEmpty = false := rfl
    have happ : ∀ a b : String, b.toList ≠ [] → (a ++ b).isEmpty = false := fun a b h =>
      isEmpty_false (by simp [String.toList_append, h])
    have hpush : ∀ (a : String) (c : Char), (a.push c).isEmpty = false := fun a c =>
      isEmpty_false (by simp [String.toList_push])
    have hname' : step.name.toList ≠ [] := ne_toList (hn step (by simpa using hs))
    have h1 : ∀ b : String, (b ++ " +inv").isEmpty = false := fun b => happ b _ (by decide)
    by_cases hr : r = ""
    · subst hr
      cases hi : step.inverted <;>
      · simp only [hr0, hstep, hname, h1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        rw [params_loop _ _ _ (by simp [String.toList_append, String.toList_push])]
        simp only [pure_bind]
        congr 2; apply String.toList_inj.mp
        simp [stepOut, stepText, hi, String.toList_append, String.toList_push, spaced, bare]
    · have hr' : r.isEmpty = false := isEmpty_false (ne_toList hr)
      cases hi : step.inverted <;>
      · simp only [hr', hstep, hname, h1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        rw [params_loop _ _ _ (by simp [String.toList_append, String.toList_push])]
        simp only [pure_bind]
        congr 2; apply String.toList_inj.mp
        simp [stepOut, stepText, hr, hi, String.toList_append, String.toList_push, spaced, bare, tok]
  by_cases hm : Int.ofNat steps.size > 1 ∨ (Option.map (needs_pipeline (α := ℝ)) (Rs.getO steps 0)).getD false = true
  all_goals
    simp only [hm, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind, String.isEmpty_iff]
    split <;> simp_all <;> rfl

/-- **One line, several steps**: `+proj=pipeline`, then ` +step` and the tokens of each step, in order. -/
theorem render_pipeline (steps : Array Step) (hn : ∀ s ∈ steps, s.name ≠ "")
    (hm : Int.ofNat steps.size > 1 ∨ (Option.map (needs_pipeline (α := ℝ)) (Rs.getO steps 0)).getD false = true) :
    PipelineFormatter.render (α := ℝ) ({ (default : PipelineFormatter) with steps := steps }) .Single =
      String.ofList ("+proj=pipeline".toList ++ spaced (steps.toList.flatMap fun s => "step" :: bare s)) := by
  have hne : ∀ l : List Char, "+proj=pipeline".toList ++ l ≠ [] := fun l h => by
    have := (List.append_eq_nil_iff.mp h).1; exact absurd this (by decide)
  have hof : ∀ l : List Char, String.ofList ("+proj=pipeline".toList ++ l) ≠ "" := fun l h =>
    hne l (by simpa using congrArg String.toList h)
  have hf : ∀ (l : List Step) (acc : List Char),
      l.foldl (fun r s => stepOut s r) (String.ofList ("+proj=pipeline".toList ++ acc)) =
        String.ofList ("+proj=pipeline".toList ++ (acc ++ spaced (l.flatMap fun s => "step" :: bare s))) := by
    intro l
    induction l with
    | nil => simp [spaced]
    | cons s l ih =>
      intro acc
      have h1 : stepOut s (String.ofList ("+proj=pipeline".toList ++ acc)) =
          String.ofList ("+proj=pipeline".toList ++ (acc ++ " +step".toList ++ spaced (bare s))) := by
        unfold stepOut stepText
        simp only [if_neg (hof acc), String.toList_ofList, List.append_assoc]
      rw [List.foldl_cons, h1, ih]
      simp [spaced, List.append_assoc]
  rw [render_body steps hn]
  simp only [hm, decide_true, ↓reduceIte]
  have h0 : "+proj=pipeline" = String.ofList ("+proj=pipeline".toList ++ []) := by simp
  conv_lhs => rw [h0, hf]
  rw [if_neg (hof _), List.nil_append]

/-- **One step that needs no pipeline**: the step alone. -/
theorem render_single (s : Step) (hn : s.name ≠ "") (hm : needs_pipeline (α := ℝ) s = false) :
    PipelineFormatter.render (α := ℝ) ({ (default : PipelineFormatter) with steps := #[s] }) .Single =
      String.ofList (('+' :: ("proj=" ++ s.name).toList) ++ spaced (s.params.toList.map tok)) := by
  have hi : s.inverted = false := by
    unfold needs_pipeline at hm; exact (Bool.or_eq_false_iff.mp hm).1
  rw [render_body #[s] (by simpa using hn)]
  have hmany : ¬(Int.ofNat #[s].size > 1 ∨ (Option.map (needs_pipeline (α := ℝ)) (Rs.getO #[s] 0)).getD false = true) := by
    have : Rs.getO #[s] 0 = some s := rfl
    simp [this, hm]
  simp only [hmany, decide_false, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil]
  have h1 : stepOut s "" = String.ofList (('+' :: ("proj=" ++ s.name).toList) ++ spaced (s.params.toList.map tok)) := by
    unfold stepOut stepText
    simp [hi]
  rw [h1, if_neg]
  intro h
  simpa using congrArg String.toList h

/-! ## Words -/

def NoWs (t : List Char) : Prop := ∀ c ∈ t, Rs.isWs c = false

theorem locate_none (a : List Char) (h : NoWs a) (k : ℕ) : Rs.locate (Rs.pFn Rs.isWs) a k = none := by
  induction a generalizing k with
  | nil => rfl
  | cons c a ih =>
    have hc := h c (by simp)
    rw [Rs.locate]
    simp only [Rs.pFn, hc, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun d hd => h d (by simp [hd])) _

theorem locate_space (a rest : List Char) (h : NoWs a) (k : ℕ) :
    Rs.locate (Rs.pFn Rs.isWs) (a ++ ' ' :: rest) k = some (k + a.length, 1) := by
  induction a generalizing k with
  | nil =>
    have : Rs.isWs ' ' = true := by decide
    rw [List.nil_append, Rs.locate]
    simp [Rs.pFn, this]
  | cons c a ih =>
    have hc := h c (by simp)
    rw [List.cons_append, Rs.locate]
    simp only [Rs.pFn, hc, Bool.false_eq_true, ↓reduceIte]
    rw [ih (fun d hd => h d (by simp [hd]))]
    simp; omega

theorem splitGo_join (ts : List (List Char)) (a : List Char) (ha : NoWs a) (ht : ∀ t ∈ ts, NoWs t) (n : ℕ)
    (hn : ts.length ≤ n) :
    Rs.splitGo (Rs.pFn Rs.isWs) n (a ++ ts.flatMap (' ' :: ·)) = (a :: ts).map String.ofList := by
  induction ts generalizing a n with
  | nil =>
    cases n with
    | zero => simp [Rs.splitGo]
    | succ n => simp [Rs.splitGo, locate_none a ha]
  | cons t ts ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [List.flatMap_cons, List.cons_append, Rs.splitGo, locate_space a _ ha]
      simp only [Nat.zero_add]
      have hd : (a ++ ' ' :: (t ++ ts.flatMap (' ' :: ·))).drop (a.length + 1) = t ++ ts.flatMap (' ' :: ·) := by
        rw [← List.drop_drop]; simp
      rw [hd, ih t (ht t (by simp)) (fun u hu => ht u (by simp [hu])) n (by simpa using hn)]
      simp

theorem length_join (ts : List (List Char)) : ts.length ≤ (ts.flatMap (' ' :: ·)).length := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp; omega

/-- The words of a line of tokens that hold no white space are those tokens without their `+`. -/
theorem words_line (a : String) (ts : List String) (ha : NoWs a.toList) (ht : ∀ t ∈ ts, NoWs t.toList) :
    (Rs.words (String.ofList (('+' :: a.toList) ++ spaced ts))).map (fun w => (Rs.stripPrefix w (Rs.pChar '+')).getD w) =
      (a :: ts).toArray := by
  have hplus : Rs.isWs '+' = false := by decide
  have hcons : ∀ t : String, NoWs t.toList → NoWs ('+' :: t.toList) := fun t h c hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    exacts [hplus, h c hc]
  have hsp : spaced ts = (ts.map fun t => '+' :: t.toList).flatMap (' ' :: ·) := by simp [spaced, List.flatMap_map]
  have hw : Rs.words (String.ofList (('+' :: a.toList) ++ spaced ts)) =
      ((('+' :: a.toList) :: ts.map fun t => '+' :: t.toList).map String.ofList).toArray := by
    unfold Rs.words Rs.split
    rw [String.toList_ofList, hsp, splitGo_join _ _ (hcons a ha)]
    · rw [List.filter_toArray']
      apply congrArg
      rw [List.filter_eq_self]
      intro w hw
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
      have : l ≠ [] := by
        rcases List.mem_cons.mp hl with rfl | hl
        · simp
        · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl; simp
      rw [isEmpty_false (by simpa using this)]; rfl
      simp
    · intro t h
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact hcons u (ht u hu)
    · rw [String.length_ofList, List.length_append]
      exact le_trans (length_join _) (Nat.le_add_left _ _)
  have hs : ∀ t : String, (Rs.stripPrefix ("+" ++ t) (Rs.pChar '+')).getD ("+" ++ t) = t := by
    intro t
    simp [Rs.stripPrefix, Rs.pChar, Rs.pFn, String.toList_append]
  rw [hw]
  simp [Function.comp_def, hs]

/-! ## Reading back -/

/-- A step `parse` can read back: a name, and keys without `=` whose token is not one of the pipeline words. -/
def Ok (s : Step) : Prop := s.name ≠ "" ∧ s.name ≠ "pipeline" ∧ ∀ p ∈ s.params.toList,
  '=' ∉ p.key.toList ∧ tok p ≠ "step" ∧ tok p ≠ "inv" ∧ tok p ≠ "proj=pipeline"

theorem locate_eq (a rest : List Char) (h : '=' ∉ a) (k : ℕ) :
    Rs.locate (Rs.pChar '=') (a ++ '=' :: rest) k = some (k + a.length, 1) ∧ Rs.locate (Rs.pChar '=') a k = none := by
  induction a generalizing k with
  | nil => constructor <;> (try rw [List.nil_append]) <;> rw [Rs.locate] <;> simp [Rs.pChar, Rs.pFn]
  | cons c a ih =>
    have hc : (c == '=') = false := by simpa using fun e : c = '=' => h (by simp [e])
    have ih := ih (fun m => h (by simp [m])) (k + 1)
    constructor
    · rw [List.cons_append, Rs.locate]
      simp only [Rs.pChar, Rs.pFn, hc, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      rw [ih.1]; simp; omega
    · rw [Rs.locate]
      simp only [Rs.pChar, Rs.pFn, hc, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      exact ih.2

theorem split_tok (p : Param) (h : '=' ∉ p.key.toList) : split_param (α := ℝ) (tok p) = p := by
  obtain ⟨k, v⟩ := p
  unfold split_param tok Rs.splitOnce
  by_cases hv : v = ""
  · simp [hv, (locate_eq k.toList [] h 0).2]
  · have ht : (k ++ "=" ++ v).toList = k.toList ++ '=' :: v.toList := by simp [String.toList_append]
    have hd : (k.toList ++ '=' :: v.toList).drop (k.toList.length + 1) = v.toList := by
      rw [← List.drop_drop]; simp
    simp only [if_neg hv, ht, (locate_eq k.toList v.toList h 0).1, Option.map_some, Option.getD_some, Nat.zero_add, hd]
    simp

theorem last_size (d : Array Step) (c : Step) : Int.ofNat (d.push c).size - 1 = (d.size : ℤ) := by simp
theorem last_in (d : Array Step) (c : Step) : 0 ≤ (d.size : ℤ) ∧ (d.size : ℤ) < Int.ofNat (d.push c).size := by simp
theorem last_idx (d : Array Step) (c : Step) : Rs.idx (d.push c) (d.size : ℤ) = c := by simp [Rs.idx]
theorem last_set (d : Array Step) (c v : Step) : Rs.setIdx (d.push c) (d.size : ℤ) v = d.push v := by
  simp [Rs.setIdx, Array.setIfInBounds_def, Array.set_push]
theorem push_last (d : Array Step) (c : Step) (w : String) :
    push_param (α := ℝ) (d.push c) w = d.push { c with params := c.params.push (split_param (α := ℝ) w) } := by
  unfold push_param
  simp only [Id.run, last_size, if_pos (last_in d c), last_idx, last_set]
  rfl

abbrev St := Array Param × Array Step × Bool × Bool

/-- The body of the loop over a pipeline's tokens. -/
noncomputable def act (word : String) (s : St) : St :=
  if word = "proj=pipeline" then (s.1, s.2.1, true, s.2.2.2)
  else if word = "step" then (s.1, s.2.1.push (new_step (α := ℝ) ""), s.2.2.1, s.2.2.2)
  else if word = "inv" then
    if 0 ≤ Int.ofNat s.2.1.size - 1 ∧ Int.ofNat s.2.1.size - 1 < Int.ofNat s.2.1.size then
      (s.1, Rs.setIdx s.2.1 (Int.ofNat s.2.1.size - 1) { Rs.idx s.2.1 (Int.ofNat s.2.1.size - 1) with inverted := true },
        s.2.2.1, s.2.2.2)
    else (s.1, s.2.1, s.2.2.1, true)
  else match (Rs.stripPrefix word (Rs.pStr "proj=")).filter (fun _ => s.2.2.1) with
    | some name =>
      if 0 ≤ Int.ofNat s.2.1.size - 1 ∧ Int.ofNat s.2.1.size - 1 < Int.ofNat s.2.1.size then
        if (Rs.idx s.2.1 (Int.ofNat s.2.1.size - 1)).name.isEmpty = true then
          (s.1, Rs.setIdx s.2.1 (Int.ofNat s.2.1.size - 1) { Rs.idx s.2.1 (Int.ofNat s.2.1.size - 1) with name := name },
            s.2.2.1, s.2.2.2)
        else (s.1, push_param (α := ℝ) s.2.1 word, s.2.2.1, s.2.2.2)
      else (s.1, push_param (α := ℝ) s.2.1 word, s.2.2.1, s.2.2.2)
    | _ =>
      if s.2.1.isEmpty = true then (s.1.push (split_param (α := ℝ) word), s.2.1, s.2.2.1, s.2.2.2)
      else (s.1, push_param (α := ℝ) s.2.1 word, s.2.2.1, s.2.2.2)

theorem strip_proj (n : String) : Rs.stripPrefix ("proj=" ++ n) (Rs.pStr "proj=") = some n := by
  have h : "proj=".toList.isPrefixOf ("proj=" ++ n).toList = true := by simp [String.toList_append]
  simp only [Rs.stripPrefix, Rs.pStr, h, ↓reduceIte, Option.map_some]
  simp [String.toList_append, String.length]

theorem act_params (g : Array Param) (d : Array Step) (ps : List Param) (c : Step) (hc : c.name ≠ "")
    (h : ∀ p ∈ ps, '=' ∉ p.key.toList ∧ tok p ≠ "step" ∧ tok p ≠ "inv" ∧ tok p ≠ "proj=pipeline") :
    (ps.map tok).foldl (fun s w => act w s) (g, d.push c, true, false) =
      (g, d.push { c with params := c.params ++ ps.toArray }, true, false) := by
  induction ps generalizing c with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hk, h1, h2, h3⟩ := h p (by simp)
    have hn : c.name.isEmpty = false := isEmpty_false (ne_toList hc)
    have hne : (d.push c).isEmpty = false := by simp
    have ha : act (tok p) (g, d.push c, true, false) = (g, d.push { c with params := c.params.push p }, true, false) := by
      unfold act
      simp only [if_neg h1, if_neg h2, if_neg h3, push_last, split_tok p hk, last_size, if_pos (last_in d c), last_idx,
        hn, hne, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    rw [List.map_cons, List.foldl_cons, ha, ih { c with params := c.params.push p } hc (fun q hq => h q (by simp [hq]))]
    simp

theorem act_step (g : Array Param) (d : Array Step) (s : Step) (h : Ok s) :
    ("step" :: bare s).foldl (fun s w => act w s) (g, d, true, false) = (g, d.push s, true, false) := by
  obtain ⟨n, i, ps⟩ := s
  obtain ⟨h1, h2, h3⟩ := h
  have hstep : act "step" (g, d, true, false) = (g, d.push ⟨"", false, #[]⟩, true, false) := by
    unfold act; rw [if_neg (by decide), if_pos rfl]; rfl
  have hinv : act "inv" (g, d.push ⟨"", false, #[]⟩, true, false) = (g, d.push ⟨"", true, #[]⟩, true, false) := by
    unfold act
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    simp only [last_size, if_pos (last_in d _), last_idx, last_set]
  have hname : ∀ b : Bool, act ("proj=" ++ n) (g, d.push ⟨"", b, #[]⟩, true, false) =
      (g, d.push ⟨n, b, #[]⟩, true, false) := by
    intro b
    have e : ∀ w : String, w.toList.head? ≠ some 'p' → "proj=" ++ n ≠ w := fun w hw e =>
      hw (e ▸ by simp [String.toList_append])
    have e1 : "proj=" ++ n ≠ "proj=pipeline" := fun e => h2 (by
      have := congrArg String.toList e
      rw [String.toList_append, show "proj=pipeline".toList = "proj=".toList ++ "pipeline".toList by decide] at this
      exact String.toList_inj.mp (List.append_cancel_left this))
    unfold act
    rw [if_neg e1, if_neg (e "step" (by decide)), if_neg (e "inv" (by decide))]
    simp only [strip_proj, Option.filter_some, ↓reduceIte, last_size, if_pos (last_in d _), last_idx, last_set]
    rfl
  have hp := act_params g d ps.toList ⟨n, i, #[]⟩ h1 h3
  cases i
  · simp only [bare, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.foldl_cons, hstep, hname]
    rw [hp]; simp
  · simp only [bare, ↓reduceIte, List.cons_append, List.nil_append, List.foldl_cons, hstep, hinv, hname]
    rw [hp]; simp

theorem act_steps (g : Array Param) (l : List Step) (d : Array Step) (h : ∀ s ∈ l, Ok s) :
    (l.flatMap fun s => "step" :: bare s).foldl (fun s w => act w s) (g, d, true, false) =
      (g, d ++ l.toArray, true, false) := by
  induction l generalizing d with
  | nil => simp
  | cons s l ih =>
    rw [List.flatMap_cons, List.foldl_append, act_step g d s (h s (by simp)), ih _ (fun t ht => h t (by simp [ht]))]
    simp

/-- The tokens of a pipeline read back as its steps, and no global parameter is added. -/
theorem parse_tokens (text : String) (g : Array Param) (steps : List Step) (h : ∀ s ∈ steps, Ok s)
    (hw : (Rs.words text).map (fun token => (Rs.stripPrefix token (Rs.pChar '+')).getD token) =
      ("proj=pipeline" :: steps.flatMap fun s => "step" :: bare s).toArray) :
    parse_proj_string (α := ℝ) text g = (steps.toArray, g) := by
  unfold parse_proj_string
  have hc : ∀ l : List String, ("proj=pipeline" :: l).toArray.contains "proj=pipeline" = true := by simp
  simp only [Id.run, hw, ← Array.forIn_toList, List.toList_toArray, hc, ↓reduceIte]
  rw [forIn_inv (fun _ => True) _ act _ ?body _ trivial]
  case body =>
    intro w _ s _
    refine ⟨?_, trivial⟩
    unfold act
    cases hm : (Rs.stripPrefix w (Rs.pStr "proj=")).filter (fun _ => s.2.2.1) <;> simp only [hm] <;> split_ifs <;> rfl
  have h0 : act "proj=pipeline" (g, #[], false, false) = (g, #[], true, false) := by unfold act; rw [if_pos rfl]
  rw [List.foldl_cons, h0, act_steps g steps #[] h]
  simp
  rfl

/-! ## Write, then read -/

/-- No white space in the name, the keys or the values. -/
def Clean (s : Step) : Prop := NoWs s.name.toList ∧ ∀ p ∈ s.params.toList, NoWs p.key.toList ∧ NoWs p.value.toList

theorem noWs_append (a b : String) (ha : NoWs a.toList) (hb : NoWs b.toList) : NoWs (a ++ b).toList := fun c hc => by
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

theorem noWs_bare (s : Step) (h : Clean s) : ∀ t ∈ bare s, NoWs t.toList := by
  have lit : ∀ t : String, t.toList.all (fun c => !Rs.isWs c) = true → NoWs t.toList := fun t ht c hc => by
    simpa using List.all_eq_true.mp ht c hc
  intro t ht
  unfold bare at ht
  rcases List.mem_append.mp ht with ht | ht
  · split at ht
    · rw [List.mem_singleton.mp ht]; exact lit _ (by decide)
    · exact absurd ht List.not_mem_nil
  rcases List.mem_cons.mp ht with rfl | ht
  · exact noWs_append _ _ (lit _ (by decide)) h.1
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  have := h.2 p hp
  unfold tok
  split
  · exact this.1
  · exact noWs_append _ _ (noWs_append _ _ this.1 (lit _ (by decide))) this.2

/-- **Round trip, pipeline**: the one-line text of several steps (or of one that needs a pipeline) is read back as
exactly those steps: names, `+inv` flags, parameters and their order. -/
theorem parse_render_pipeline (steps : Array Step) (h : ∀ s ∈ steps, Ok s ∧ Clean s)
    (hm : Int.ofNat steps.size > 1 ∨ (Option.map (needs_pipeline (α := ℝ)) (Rs.getO steps 0)).getD false = true) :
    Pipeline.parse (α := ℝ)
        (PipelineFormatter.render (α := ℝ) ({ (default : PipelineFormatter) with steps := steps }) .Single) =
      ⟨steps⟩ := by
  rw [render_pipeline steps (fun s hs => (h s hs).1.1) hm]
  have hw := words_line "proj=pipeline" (steps.toList.flatMap fun s => "step" :: bare s)
    (fun c hc => by
      have : "proj=pipeline".toList.all (fun c => !Rs.isWs c) = true := by decide
      simpa using List.all_eq_true.mp this c hc)
    (fun t ht => by
      obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
      rcases List.mem_cons.mp ht with rfl | ht
      · intro c hc
        have : "step".toList.all (fun c => !Rs.isWs c) = true := by decide
        simpa using List.all_eq_true.mp this c hc
      · exact noWs_bare s (h s (by simpa using hs)).2 t ht)
  rw [show ('+' :: "proj=pipeline".toList) = "+proj=pipeline".toList by decide] at hw
  unfold Pipeline.parse
  rw [parse_tokens _ _ steps.toList (fun s hs => (h s (by simpa using hs)).1) hw]
  rfl

/-- **Round trip, one step**: a step that needs no pipeline is read back as that step, provided no parameter is a
`title=`. -/
theorem parse_render_single (s : Step) (h : Ok s) (hc : Clean s) (hm : needs_pipeline (α := ℝ) s = false)
    (ht : ∀ p ∈ s.params.toList, Rs.startsWith (tok p) (Rs.pStr "title=") = false) :
    Pipeline.parse (α := ℝ)
        (PipelineFormatter.render (α := ℝ) ({ (default : PipelineFormatter) with steps := #[s] }) .Single) =
      ⟨#[s]⟩ := by
  rw [render_single s h.1 hm]
  have hi : s.inverted = false := by unfold needs_pipeline at hm; exact (Bool.or_eq_false_iff.mp hm).1
  have hb : bare s = ("proj=" ++ s.name) :: s.params.toList.map tok := by simp [bare, hi]
  have hcl := noWs_bare s hc
  rw [hb] at hcl
  have hw := words_line ("proj=" ++ s.name) (s.params.toList.map tok) (hcl _ (by simp))
    (fun t ht => hcl t (List.mem_cons_of_mem _ ht))
  obtain ⟨n, i, ps⟩ := s
  obtain ⟨h1, h2, h3⟩ := h
  simp only at hi hw ht ⊢
  subst hi
  have key : ∀ (l : List Param) (c : Step), c.name ≠ "" →
      (∀ p ∈ l, ('=' ∉ p.key.toList ∧ tok p ≠ "inv" ∧ tok p ≠ "step") ∧
        Rs.startsWith (tok p) (Rs.pStr "title=") = false) →
      (l.map tok).foldl (fun a w => push_param (α := ℝ) a w) #[c] = #[{ c with params := c.params ++ l.toArray }] := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro c hc h
      have hp : push_param (α := ℝ) #[c] (tok p) = #[{ c with params := c.params.push p }] := by
        have := push_last #[] c (tok p)
        rw [split_tok p (h p (by simp)).1.1] at this
        exact this
      rw [List.map_cons, List.foldl_cons, hp, ih { c with params := c.params.push p } hc (fun q hq => h q (by simp [hq]))]
      simp
  have hp : ("proj=" ++ n) ≠ "proj=pipeline" := fun e => h2 (by
    have := congrArg String.toList e
    rw [String.toList_append, show "proj=pipeline".toList = "proj=".toList ++ "pipeline".toList by decide] at this
    exact String.toList_inj.mp (List.append_cancel_left this))
  have hno : (("proj=" ++ n) :: ps.toList.map tok).toArray.contains "proj=pipeline" = false := by
    rw [Bool.eq_false_iff]
    intro hx
    rw [List.contains_toArray, List.contains_iff_mem] at hx
    rcases List.mem_cons.mp hx with e | e
    · exact hp e.symm
    · obtain ⟨p, hm, e⟩ := List.mem_map.mp e
      exact (h3 p hm).2.2.2 e
  have hany : (("proj=" ++ n) :: ps.toList.map tok).toArray.any (fun w => Rs.startsWith w (Rs.pStr "proj=")) = true := by
    have : Rs.startsWith ("proj=" ++ n) (Rs.pStr "proj=") = true := by
      have := strip_proj n
      unfold Rs.stripPrefix at this; unfold Rs.startsWith
      simpa using congrArg Option.isSome this
    simp [this]
  unfold Pipeline.parse parse_proj_string
  simp only [Id.run, hw, ← Array.forIn_toList, List.toList_toArray, hno, hany, Bool.false_eq_true, ↓reduceIte]
  have h0 : (#[] : Array Step).push (new_step (α := ℝ) "") = #[⟨"", false, #[]⟩] := rfl
  rw [List.forIn_cons]
  simp only [strip_proj, h0]
  have hfirst : Rs.idx (#[⟨"", false, #[]⟩] : Array Step) (Int.ofNat (#[⟨"", false, #[]⟩] : Array Step).size - 1) =
      ⟨"", false, #[]⟩ := rfl
  have hset : Rs.setIdx (#[⟨"", false, #[]⟩] : Array Step) (Int.ofNat (#[⟨"", false, #[]⟩] : Array Step).size - 1)
      ⟨n, false, #[]⟩ = #[⟨n, false, #[]⟩] := rfl
  have hin : (0 : ℤ) ≤ Int.ofNat (#[⟨"", false, #[]⟩] : Array Step).size - 1 ∧
      Int.ofNat (#[⟨"", false, #[]⟩] : Array Step).size - 1 < Int.ofNat (#[⟨"", false, #[]⟩] : Array Step).size := by
    simp
  have he : "".isEmpty = true := rfl
  simp only [hfirst, he, hset, if_pos hin, ↓reduceIte, pure_bind]
  rw [forIn_inv (fun a => ∃ c : Step, c.name ≠ "" ∧ a = #[c]) _ (fun w a => push_param (α := ℝ) a w) _ ?body
    #[⟨n, false, #[]⟩] ⟨⟨n, false, #[]⟩, h1, rfl⟩]
  case body =>
    rintro w hw a ⟨c, hc, rfl⟩
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hw
    have hone : push_param (α := ℝ) #[c] (tok p) = #[{ c with params := c.params.push (split_param (α := ℝ) (tok p)) }] :=
      push_last #[] c (tok p)
    refine ⟨?_, _, ?_, hone⟩
    swap
    · exact hc
    have hn : c.name.isEmpty = false := isEmpty_false (ne_toList hc)
    have hx : (Rs.idx #[c] (Int.ofNat #[c].size - 1)) = c := rfl
    simp only [hx, hn, if_neg (h3 p hm).2.2.1, (h3 p hm).2.1, ht p hm, Bool.false_eq_true, or_false, ↓reduceIte,
      ite_self]
    split <;> rfl
  rw [key ps.toList ⟨n, false, #[]⟩ h1 (fun p hm => ⟨⟨(h3 p hm).1, (h3 p hm).2.2.1, (h3 p hm).2.1⟩, ht p hm⟩)]
  simp
  rfl

end ProjProofs.PipeText

import ProjProofs.LemmasC
import ProjModel.Gen.bin.gie

/-! # `gie`: the options -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.auxLemma false

namespace ProjModel.U3Gie

open LotC

variable {α : Type} [Num α]

/-! ## Texts as lists of characters -/

theorem u3_gie_pChar (c : Char) (l : List Char) : Rs.pChar c l = match l with | d :: _ => if d = c then some 1 else none | [] => none := by
  unfold Rs.pChar
  cases l with
  | nil => rfl
  | cons d r => unfold Rs.pFn; by_cases h : d = c <;> simp [h]

theorem u3_gie_starts_char (s : String) (c : Char) : Rs.startsWith s (Rs.pChar c) = true ↔ s.toList.head? = some c := by
  unfold Rs.startsWith
  rw [u3_gie_pChar]
  cases h : s.toList with
  | nil => simp
  | cons d r => dsimp only; by_cases q : d = c <;> simp [q]

theorem u3_gie_strip_str (s q : String) (t : String) : Rs.stripPrefix s (Rs.pStr q) = some t ↔ s = q ++ t := by
  unfold Rs.stripPrefix Rs.pStr
  constructor
  · intro h
    by_cases g : q.toList.isPrefixOf s.toList = true
    · rw [ite_eq_left g] at h
      have h := Option.some.inj h
      obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 g
      rw [← hr, ← String.length_toList] at h; replace h : String.ofList (List.drop q.toList.length (q.toList ++ r)) = t := h; rw [List.drop_left] at h
      subst h
      apply String.toList_inj.mp; rw [String.toList_append, String.toList_ofList, hr]
    · rw [ite_eq_right g] at h; cases h
  · rintro rfl
    rw [ite_eq_left]
    · rw [Option.map_some, String.toList_append, ← String.length_toList, List.drop_left, String.ofList_toList]
    · rw [String.toList_append]; exact List.isPrefixOf_iff_prefix.2 ⟨_, rfl⟩

theorem u3_gie_locate_none (c : Char) (l : List Char) (h : c ∉ l) (k : Nat) : Rs.locate (Rs.pChar c) l k = none := by
  induction l generalizing k with
  | nil => rw [Rs.locate.eq_def]; dsimp only; rw [u3_gie_pChar]
  | cons d r ih =>
    rw [Rs.locate.eq_def]; dsimp only; rw [u3_gie_pChar]
    have hd : d ≠ c := fun e => h (by simp [e])
    simp only [ite_eq_right hd]
    exact ih (fun e => h (by simp [e])) _

theorem u3_gie_locate_some (c : Char) (a b : List Char) (h : c ∉ a) (k : Nat) : Rs.locate (Rs.pChar c) (a ++ c :: b) k = some (k + a.length, 1) := by
  induction a generalizing k with
  | nil => rw [Rs.locate.eq_def]; dsimp only; rw [u3_gie_pChar]; simp
  | cons d r ih =>
    rw [Rs.locate.eq_def]; dsimp only; rw [u3_gie_pChar]
    have hd : d ≠ c := fun e => h (by simp [e])
    simp only [List.cons_append, ite_eq_right hd]
    rw [ih (fun e => h (by simp [e]))]
    simp only [List.length_cons]
    congr 2; omega

theorem u3_gie_split_once_none (s : String) (c : Char) (h : c ∉ s.toList) : Rs.splitOnce s (Rs.pChar c) = none := by
  unfold Rs.splitOnce; rw [u3_gie_locate_none c _ h]; rfl

theorem u3_gie_split_once (a b : String) (c : Char) (h : c ∉ a.toList) : Rs.splitOnce (a ++ String.singleton c ++ b) (Rs.pChar c) = some (a, b) := by
  have e : (a ++ String.singleton c ++ b).toList = a.toList ++ c :: b.toList := by simp
  unfold Rs.splitOnce
  rw [e, u3_gie_locate_some c _ _ h]
  have d : List.drop (0 + a.toList.length + 1) (a.toList ++ c :: b.toList) = b.toList := by
    rw [show a.toList ++ c :: b.toList = (a.toList ++ [c]) ++ b.toList by simp]
    exact List.drop_left' (by simp)
  simp only [Option.map_some, zero_add] at d ⊢
  rw [d, List.take_left, String.ofList_toList, String.ofList_toList]

theorem u3_gie_takeBytes (a b : List Char) : Rs.takeBytes (a ++ b) (Rs.bytesOf a) = some a := by
  induction a with
  | nil => simp [Rs.bytesOf, Rs.takeBytes]
  | cons c r ih =>
    have hc : 0 < c.utf8Size := c.utf8Size_pos
    have hb : Rs.bytesOf (c :: r) = c.utf8Size + Rs.bytesOf r := by simp [Rs.bytesOf]
    obtain ⟨n, hn⟩ : ∃ n, c.utf8Size + Rs.bytesOf r = n + 1 := ⟨c.utf8Size + Rs.bytesOf r - 1, by omega⟩
    rw [hb, hn, List.cons_append, Rs.takeBytes, ← hn, ite_eq_left (by omega), Nat.add_sub_cancel_left, ih]
    · rfl
    · omega

theorem u3_gie_slen (s : String) : Rs.slen s = Rs.bytesOf s.toList := by
  conv_lhs => rw [← String.ofList_toList (s := s)]
  generalize s.toList = l
  simp only [Rs.slen, Rs.bytesOf]
  congr 1
  induction l with
  | nil => rfl
  | cons c r ih => rw [List.map_cons, List.sum_cons, ← ih, String.ofList_cons]; simp

theorem u3_gie_getStr (s : String) (a b r : List Char) (e : s.toList = a ++ b ++ r) (lo hi : Int) (h1 : lo = Rs.bytesOf a) (h2 : hi = Rs.bytesOf (a ++ b)) :
    Rs.getStr s lo hi = some (String.ofList b) := by
  have le : Rs.bytesOf a ≤ Rs.bytesOf (a ++ b) := by unfold Rs.bytesOf; rw [List.map_append, List.sum_append]; omega
  subst h1 h2
  unfold Rs.getStr
  rw [ite_eq_right (by rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega), Int.toNat_natCast, Int.toNat_natCast, e, u3_gie_takeBytes]
  rw [List.append_assoc, u3_gie_takeBytes]
  simp

/-! ## The options -/

/-- The letters after one dash, read from the first to the last. After `o` the rest of the word is the path of the output, or the next word when nothing is left; the answer tells whether that word is taken. -/
def u3_letters : List Char → Gen.bin.gie.Options → Option String → Except String (Gen.bin.gie.Options × Bool)
  | [], options, _ => .ok (options, false)
  | letter :: rest, options, next =>
    if letter = 'h' then u3_letters rest { options with help := true } next
    else if letter = 'l' then u3_letters rest { options with list := true } next
    else if letter = 'v' then u3_letters rest { options with verbose := options.verbose + 1 } next
    else if letter = 'q' then u3_letters rest { options with quiet := true } next
    else if letter = 'o' then
      if rest = [] then match next with
        | some path => .ok ({ options with output := some path }, true)
        | none => .error "Invalid option \"o\""
      else .ok ({ options with output := some (String.ofList rest) }, false)
    else .error ("Invalid option \"" ++ String.singleton letter ++ "\"")

/-- A long option: its name goes to the first `=`, its value is what follows. Only `output` reads the value, or the next word when there is no `=`. -/
def u3_long (long : List Char) (options : Gen.bin.gie.Options) (next : Option String) : Except String (Gen.bin.gie.Options × Bool) :=
  let name := String.ofList (long.takeWhile (· ≠ '='))
  if name = "help" then .ok ({ options with help := true }, false)
  else if name = "list" then .ok ({ options with list := true }, false)
  else if name = "version" then .ok ({ options with version := true }, false)
  else if name = "verbose" then .ok ({ options with verbose := options.verbose + 1 }, false)
  else if name = "quiet" then .ok ({ options with quiet := true }, false)
  else if name = "output" then
    if '=' ∈ long then .ok ({ options with output := some (String.ofList ((long.dropWhile (· ≠ '=')).drop 1)) }, false)
    else match next with
      | some path => .ok ({ options with output := some path }, true)
      | none => .error "Invalid option \"output\""
  else .error ("Invalid option \"" ++ name ++ "\"")

/-- One word: a file when it is `-`, when it begins with no dash or when `--` came before; else `--`, a long option or letters. -/
def u3_word (options : Gen.bin.gie.Options) (only_files : Bool) (word : String) (next : Option String) : Except String ((Gen.bin.gie.Options × Bool) × Bool) :=
  if only_files = true ∨ word = "-" ∨ word.toList.head? ≠ some '-' then .ok (({ options with files := options.files.push word }, only_files), false)
  else match word.toList with
    | ['-', '-'] => .ok ((options, true), false)
    | '-' :: '-' :: long => (u3_long long options next).map fun r => ((r.1, only_files), r.2)
    | _ :: letters => (u3_letters letters options next).map fun r => ((r.1, only_files), r.2)
    | [] => .ok ((options, only_files), false)

def u3_words : List String → Gen.bin.gie.Options → Bool → Except String Gen.bin.gie.Options
  | [], options, _ => .ok options
  | word :: rest, options, only_files => match u3_word options only_files word rest.head? with
    | .error message => .error message
    | .ok ((options, only_files), false) => u3_words rest options only_files
    | .ok ((options, only_files), true) => u3_words rest.tail options only_files
termination_by words => words.length
decreasing_by all_goals simp

theorem u3_gie_head {β : Type} (l : List β) : Rs.getO l.toArray 0 = l.head? := by unfold Rs.getO; cases l <;> rfl

theorem u3_gie_rest {β : Type} (l : List β) : Rs.slice l.toArray 1 (Int.ofNat l.toArray.size) = l.tail.toArray := by
  unfold Rs.slice; cases l <;> simp

theorem u3_gie_loop (f : ℕ → Gen.bin.gie.Options × Array String × Bool → Except String (ForInStep (Gen.bin.gie.Options × Array String × Bool))) (P : String → Prop)
    (hend : ∀ x s only, f x (s, #[], only) = .ok (.done (s, #[], only)))
    (hstep : ∀ x s only word rest, P word → f x (s, (word :: rest).toArray, only) = match u3_word s only word rest.head? with
      | .error message => .error message
      | .ok ((s, only), taken) => .ok (.yield (s, (if taken = true then rest.tail else rest).toArray, only)))
    (l : List ℕ) (words : List String) (few : words.length < l.length) (hp : ∀ w ∈ words, P w) (s : Gen.bin.gie.Options) (only : Bool) :
    (forIn l (s, words.toArray, only) f >>= fun r => (pure r.1 : Except String _)) = u3_words words s only := by
  induction l generalizing words s only with
  | nil => simp at few
  | cons n l ih =>
    rw [List.forIn_cons]
    cases words with
    | nil => rw [hend, u3_words]; rfl
    | cons word rest =>
      simp only [List.length_cons] at few
      rw [hstep _ _ _ _ _ (hp word (by simp)), u3_words]
      cases u3_word s only word rest.head? with
      | error message => rfl
      | ok r =>
        obtain ⟨⟨s, only⟩, taken⟩ := r
        cases taken with
        | false => exact ih rest (by omega) (fun w h => hp w (by simp [h])) s only
        | true => exact ih rest.tail (by rw [List.length_tail]; omega) (fun w h => hp w (List.mem_cons_of_mem _ (List.mem_of_mem_tail h))) s only

theorem u3_gie_names {β : Type} (x : String) (b0 b1 b2 b3 b4 b5 e : β) : (match x with
      | "help" => b0
      | "list" => b1
      | "version" => b2
      | "verbose" => b3
      | "quiet" => b4
      | "output" => b5
      | _ => e) = if x = "help" then b0 else if x = "list" then b1 else if x = "version" then b2 else if x = "verbose" then b3 else if x = "quiet" then b4 else if x = "output" then b5 else e := by
  by_cases c0 : x = "help"
  · subst c0; rfl
  by_cases c1 : x = "list"
  · subst c1; rfl
  by_cases c2 : x = "version"
  · subst c2; rfl
  by_cases c3 : x = "verbose"
  · subst c3; rfl
  by_cases c4 : x = "quiet"
  · subst c4; rfl
  by_cases c5 : x = "output"
  · subst c5; rfl
  rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5]
  delta u3_gie_names.match_1
  dsimp only
  rw [dite_eq_right c0, dite_eq_right c1, dite_eq_right c2, dite_eq_right c3, dite_eq_right c4, dite_eq_right c5]

theorem u3_gie_flags {β : Type} (x : Char) (b0 b1 b2 b3 b4 : β) (e : Char → β) : (match x with
      | 'h' => b0
      | 'l' => b1
      | 'v' => b2
      | 'q' => b3
      | 'o' => b4
      | other => e other) = if x = 'h' then b0 else if x = 'l' then b1 else if x = 'v' then b2 else if x = 'q' then b3 else if x = 'o' then b4 else e x := by
  by_cases c0 : x = 'h'
  · subst c0; rfl
  by_cases c1 : x = 'l'
  · subst c1; rfl
  by_cases c2 : x = 'v'
  · subst c2; rfl
  by_cases c3 : x = 'q'
  · subst c3; rfl
  by_cases c4 : x = 'o'
  · subst c4; rfl
  rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4]
  delta u3_gie_flags.match_1
  dsimp only
  rw [dite_eq_right c0, dite_eq_right c1, dite_eq_right c2, dite_eq_right c3, dite_eq_right c4]

theorem u3_gie_both {β γ : Type} (g : β → γ) {p : Prop} [Decidable p] {a b : γ} {c d : β} (h1 : p → a = g c) (h2 : ¬p → b = g d) : (if p then a else b) = g (if p then c else d) := by
  split_ifs with h
  · exact h1 h
  · exact h2 h

/-- The end of a word in the loop: the options, the words left, and whether `--` was read. -/
def u3_gie_next (rest : List String) (only : Bool) (r : Except String (Gen.bin.gie.Options × Bool)) : Except String (ForInStep (Gen.bin.gie.Options × Array String × Bool)) := match r with
  | .error message => .error message
  | .ok (s, taken) => .ok (.yield (s, (if taken = true then rest.tail else rest).toArray, only))

theorem u3_gie_letters (rest : List String) (only : Bool) (f : ℕ → Gen.bin.gie.Options × Array String × Array Char → Except String (ForInStep (Gen.bin.gie.Options × Array String × Array Char)))
    (hend : ∀ x s, f x (s, rest.toArray, #[]) = .ok (.done (s, rest.toArray, #[])))
    (hstep : ∀ x s c cs, f x (s, rest.toArray, (c :: cs).toArray) =
      if c = 'h' then .ok (.yield ({ s with help := true }, rest.toArray, cs.toArray))
      else if c = 'l' then .ok (.yield ({ s with list := true }, rest.toArray, cs.toArray))
      else if c = 'v' then .ok (.yield ({ s with verbose := s.verbose + 1 }, rest.toArray, cs.toArray))
      else if c = 'q' then .ok (.yield ({ s with quiet := true }, rest.toArray, cs.toArray))
      else if c = 'o' then
        if cs = [] then match rest.head? with
          | some path => .ok (.done ({ s with output := some path }, rest.tail.toArray, cs.toArray))
          | none => .error "Invalid option \"o\""
        else .ok (.done ({ s with output := some (String.ofList cs) }, rest.toArray, cs.toArray))
      else .error ("Invalid option \"" ++ String.singleton c ++ "\""))
    (l : List ℕ) (cs : List Char) (few : cs.length < l.length) (s : Gen.bin.gie.Options) :
    (forIn l (s, rest.toArray, cs.toArray) f >>= fun r => (pure (.yield (r.1, r.2.1, only)) : Except String _)) = u3_gie_next rest only (u3_letters cs s rest.head?) := by
  induction l generalizing cs s with
  | nil => simp at few
  | cons n l ih =>
    rw [List.forIn_cons]
    cases cs with
    | nil => rw [hend]; rfl
    | cons c cs =>
      simp only [List.length_cons] at few
      rw [hstep]
      unfold u3_letters
      split_ifs with c1 c2 c3 c4 c5 c6
      · exact ih cs (by omega) _
      · exact ih cs (by omega) _
      · exact ih cs (by omega) _
      · exact ih cs (by omega) _
      · cases rest.head? <;> rfl
      · rfl
      · rfl

theorem u3_gie_first (c : Char) (l : List Char) (h : c ∈ l) : ∃ a b, l = a ++ c :: b ∧ c ∉ a := by
  induction l with
  | nil => cases h
  | cons d r ih =>
    by_cases q : c = d
    · exact ⟨[], r, by simp [q], by simp⟩
    · obtain ⟨a, b, e, n⟩ := ih (by simpa [q] using h)
      exact ⟨d :: a, b, by simp [e], by simp [q, n]⟩

theorem u3_gie_cut (long : List Char) : Rs.splitOnce (String.ofList long) (Rs.pChar '=') =
    if '=' ∈ long then some (String.ofList (long.takeWhile (· ≠ '=')), String.ofList ((long.dropWhile (· ≠ '=')).drop 1)) else none := by
  by_cases h : '=' ∈ long
  · obtain ⟨a, b, rfl, ha⟩ := u3_gie_first '=' long h
    rw [ite_eq_left h]
    have e : String.ofList (a ++ '=' :: b) = String.ofList a ++ String.singleton '=' ++ String.ofList b := by apply String.toList_inj.mp; simp
    rw [e, u3_gie_split_once _ _ _ (by rw [String.toList_ofList]; exact ha)]
    have p : ∀ x ∈ a, (decide (x ≠ '=')) = true := fun x hx => by simpa using fun e : x = '=' => ha (e ▸ hx)
    rw [List.takeWhile_append_of_pos p, List.dropWhile_append_of_pos p]
    simp
  · rw [ite_eq_right h, u3_gie_split_once_none _ _ (by rw [String.toList_ofList]; exact h)]

theorem u3_gie_whole (long : List Char) (h : '=' ∉ long) : long.takeWhile (· ≠ '=') = long :=
  List.takeWhile_eq_self_iff.mpr (fun x hx => by simpa using fun e : x = '=' => h (e ▸ hx))

/-- The words of `gie`, for fewer than a million words of fewer than a million characters. -/
theorem u3_parse (args : Array String) (few : args.size < Rs.loopFuel) (short : ∀ w ∈ args, w.length < Rs.loopFuel) :
    Gen.bin.gie.parse (α := α) args = u3_words args.toList { help := false, version := false, list := false, verbose := 0, quiet := false, output := none, files := #[] } false := by
  unfold Gen.bin.gie.parse
  extract_lets o0 iter0 no yes empty
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine u3_gie_loop _ (fun w => w.length < Rs.loopFuel) ?_ ?_ (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step) args.toList (by simpa [Std.Legacy.Range.size] using few) (fun w h => short w (Array.mem_def.mpr h)) _ false
  · intro x s only; rfl
  · intro x s only word rest hw
    dsimp only
    rw [u3_gie_head, u3_gie_rest]
    dsimp only [List.head?_cons, List.tail_cons]
    unfold u3_word
    by_cases c1 : only = true ∨ word = "-" ∨ word.toList.head? ≠ some '-'
    · rw [ite_eq_left c1]
      exact (ite_eq_left (by rw [u3_gie_starts_char, or_assoc]; exact c1)).trans rfl
    rw [ite_eq_right c1]
    refine (ite_eq_right (by rw [u3_gie_starts_char, or_assoc]; exact c1)).trans ?_
    rw [not_or, not_or, not_not] at c1
    obtain ⟨n1, n2, n3⟩ := c1
    have hc : ∃ l, word.toList = '-' :: l := by
      cases q : word.toList with
      | nil => rw [q] at n3; cases n3
      | cons c l => rw [q] at n3; cases n3; exact ⟨l, rfl⟩
    obtain ⟨l, hl⟩ := hc
    have hword : word = String.ofList ('-' :: l) := by rw [← hl, String.ofList_toList]
    have em : ∀ r : Except String (Gen.bin.gie.Options × Bool), u3_gie_next rest only r = (match r.map fun r => ((r.1, only), r.2) with
        | .error message => .error message
        | .ok ((s, only), taken) => .ok (.yield (s, (if taken = true then rest.tail else rest).toArray, only))) := by
      intro r; cases r <;> rfl
    rw [hl]
    by_cases g1 : ∃ long, l = '-' :: long
    · obtain ⟨long, rfl⟩ := g1
      by_cases g2 : long = []
      · subst g2
        exact (ite_eq_left hword).trans rfl
      · refine (ite_eq_right (fun e => g2 (by have := congrArg String.toList e; rw [hl] at this; simpa using this))).trans ?_
        rw [(u3_gie_strip_str word "--" (String.ofList long)).2 (by rw [hword]; apply String.toList_inj.mp; simp)]
        dsimp only
        rw [u3_gie_cut]
        cases long with
        | nil => exact absurd rfl g2
        | cons d long =>
          refine Eq.trans ?_ (em (u3_long (d :: long) s rest.head?))
          generalize d :: long = long
          unfold u3_long
          by_cases q : '=' ∈ long
          · rw [ite_eq_left q, ite_eq_left q]
            dsimp only
            refine (u3_gie_names _ _ _ _ _ _ _ _).trans ?_
            refine u3_gie_both (u3_gie_next rest only) (fun _ => rfl) fun _ => ?_
            refine u3_gie_both (u3_gie_next rest only) (fun _ => rfl) fun _ => ?_
            refine u3_gie_both (u3_gie_next rest only) (fun _ => rfl) fun _ => ?_
            refine u3_gie_both (u3_gie_next rest only) (fun _ => rfl) fun _ => ?_
            refine u3_gie_both (u3_gie_next rest only) (fun _ => rfl) fun _ => ?_
            exact u3_gie_both (u3_gie_next rest only) (fun nm => rfl) fun _ => rfl
          · rw [ite_eq_right q, ite_eq_right q, u3_gie_whole long q]
            dsimp only
            refine (u3_gie_names _ _ _ _ _ _ _ _).trans ?_
            refine u3_gie_both (u3_gie_next rest only) (fun _ => rfl) fun _ => ?_
            refine u3_gie_both (u3_gie_next rest only) (fun _ => rfl) fun _ => ?_
            refine u3_gie_both (u3_gie_next rest only) (fun _ => rfl) fun _ => ?_
            refine u3_gie_both (u3_gie_next rest only) (fun _ => rfl) fun _ => ?_
            refine u3_gie_both (u3_gie_next rest only) (fun _ => rfl) fun _ => ?_
            refine u3_gie_both (u3_gie_next rest only) (fun nm => ?_) fun _ => rfl
            rw [nm, u3_gie_head]
            cases rest with
            | nil => rfl
            | cons a rest => rw [u3_gie_rest]; rfl
    · have hs : Rs.stripPrefix word (Rs.pStr "--") = none := by
        cases q : Rs.stripPrefix word (Rs.pStr "--") with
        | none => rfl
        | some t =>
          have := congrArg String.toList ((u3_gie_strip_str _ _ _).1 q)
          rw [hl] at this
          exact absurd ⟨t.toList, by simpa using this⟩ g1
      refine (ite_eq_right (fun e => g1 ⟨[], by have := congrArg String.toList e; rw [hl] at this; simpa using this⟩)).trans ?_
      rw [hs]
      dsimp only
      have sl : Rs.sliceStr word 1 (Rs.slen word) = String.ofList l := by
        have := u3_gie_getStr word ['-'] l [] (by rw [hl]; simp) 1 (Rs.slen word) (by decide) (by rw [u3_gie_slen, hl]; rfl)
        unfold Rs.sliceStr
        rw [this]; rfl
      rw [sl]
      have ch : Rs.chars (String.ofList l) = l.toArray := by unfold Rs.chars; rw [String.toList_ofList]
      rw [ch, Std.Legacy.Range.forIn_eq_forIn_range']
      refine (u3_gie_letters rest only _ ?_ ?_ (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step) l ?_ s).trans ?_
      · intro x s; rfl
      · intro x s c cs
        dsimp only
        rw [u3_gie_head, u3_gie_rest]
        dsimp only [List.head?_cons, List.tail_cons]
        refine (u3_gie_flags _ _ _ _ _ _ _).trans ?_
        have em2 : (String.ofList cs).isEmpty = true ↔ cs = [] := by
          rw [String.isEmpty_iff, ← String.toList_inj, String.toList_ofList]; rfl
        refine u3_gie_both id (fun _ => rfl) fun _ => ?_
        refine u3_gie_both id (fun _ => rfl) fun _ => ?_
        refine u3_gie_both id (fun _ => rfl) fun _ => ?_
        refine u3_gie_both id (fun _ => rfl) fun _ => ?_
        refine u3_gie_both id (fun _ => ?_) fun _ => rfl
        by_cases g : cs = []
        · rw [ite_eq_left g]
          refine (ite_eq_left (em2.2 g)).trans ?_
          rw [u3_gie_head, u3_gie_rest]
          cases rest.head? <;> rfl
        · rw [ite_eq_right g]
          exact (ite_eq_right (fun h => g (em2.1 h))).trans rfl
      · have := congrArg List.length hl
        rw [String.length_toList, List.length_cons] at this
        simp only [List.length_range']
        have : [0:Rs.loopFuel].size = Rs.loopFuel := by simp [Std.Legacy.Range.size]
        omega
      · cases l with
        | nil => exact absurd hword n2
        | cons d l =>
          have hd : d ≠ '-' := fun e => g1 ⟨l, by rw [e]⟩
          refine (em _).trans ?_
          have : (match '-' :: d :: l with
              | ['-', '-'] => .ok ((s, true), false)
              | '-' :: '-' :: long => (u3_long long s rest.head?).map fun r => ((r.1, only), r.2)
              | _ :: letters => (u3_letters letters s rest.head?).map fun r => ((r.1, only), r.2)
              | [] => .ok ((s, only), false) : Except String ((Gen.bin.gie.Options × Bool) × Bool)) = (u3_letters (d :: l) s rest.head?).map fun r => ((r.1, only), r.2) := by
            split
            · next e => cases e; exact absurd rfl hd
            · next e => cases e; exact absurd rfl hd
            · next e => cases e; rfl
            · next e => cases e
          rw [← this]

end ProjModel.U3Gie

import ProjProofs.LemmasC
import ProjModel.Gen.bin.cs2cs

/-! # `cs2cs`: `-I` is the exchange of the two systems -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.X5Swap

open ProjModel Gen.bin.cs2cs LotC Lean Meta Elab Tactic

variable {α : Type} [Num α]

local elab "x5_head" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | throwError "no equation"
  replaceMainGoal [← g.replaceTargetDefEq (← mkEq (← withReducible (whnfCore l)) (← withReducible (whnfCore r)))]

private theorem x5_ok {A B E : Type} (a : A) (b : B) : Except.map (fun x : A × B => x.1) (Except.mapError (fun e : E × B => e.1) (.ok (a, b))) = .ok a := rfl

private theorem x5_ite {A : Type} {c c' : Prop} [Decidable c] [Decidable c'] {a a' b b' : A} (h : c ↔ c') (ha : a = a') (hb : ¬ c' → b = b') : ite c a b = ite c' a' b' := by
  by_cases q : c'
  · rw [ite_eq_left q, ite_eq_left (h.mpr q), ha]
  · rw [ite_eq_right q, ite_eq_right (fun p => q (h.mp p)), hb q]

/-- The same options with the two systems exchanged and the mark of `-I` turned over. -/
abbrev x5_flip (o : Options α) : Options α := { o with inverse := !o.inverse, source := o.target, target := o.source }

/-- With `-I` turned over and the two systems exchanged, the program goes from the same system to the same system. -/
theorem x5_flip_sides (o : Options α) : (x5_flip o).sides = o.sides := by
  unfold x5_flip Options.sides
  cases o.inverse <;> rfl

private theorem x5_resolve (o : Options α) (c : Catalog α) (err : Gen.outside.Sink) : resolve_pair (x5_flip o) c err = resolve_pair o c err := by
  unfold resolve_pair
  rw [x5_flip_sides]

set_option maxHeartbeats 600000 in
/-- Two commands of the same program whose words are read as the same options, but for `-I` turned over and the two systems exchanged, do the same thing: same exit code, same text
on both outputs, same use of the standard input. -/
theorem x5_command_flip (argv argv' : Array String) (o : Options α) (e : Gen.outside.Sink) (out err : Gen.outside.Sink) (input : Gen.outside.File)
    (prog : program_name (α := α) argv = program_name (α := α) argv')
    (some1 : (Rs.slice argv 1 (Int.ofNat argv.size)).isEmpty = false) (some2 : (Rs.slice argv' 1 (Int.ofNat argv'.size)).isEmpty = false)
    (help1 : (Rs.slice argv 1 (Int.ofNat argv.size)).any (fun arg => decide (arg = "-h") || decide (arg = "--help")) = false)
    (help2 : (Rs.slice argv' 1 (Int.ofNat argv'.size)).any (fun arg => decide (arg = "-h") || decide (arg = "--help")) = false)
    (read1 : parse (α := α) (program_name (α := α) argv) (Rs.slice argv 1 (Int.ofNat argv.size)) (proj_debug_level (α := α) err).2 = .ok (o, e))
    (read2 : parse (α := α) (program_name (α := α) argv') (Rs.slice argv' 1 (Int.ofNat argv'.size)) (proj_debug_level (α := α) err).2 = .ok (x5_flip o, e)) :
    command (α := α) argv out err input = command (α := α) argv' out err input := by
  unfold command
  rw [id_run, id_run]
  x5_head
  rw [ite_eq_right (Bool.eq_false_iff.mp some1), ite_eq_right (Bool.eq_false_iff.mp some2), ite_eq_right (Bool.eq_false_iff.mp help1), ite_eq_right (Bool.eq_false_iff.mp help2)]
  x5_head
  rw [read1, read2, ← prog]
  x5_head
  rw [x5_ok, x5_ok]
  x5_head
  obtain ⟨inv, ec, ri, ro, mo, ba, p3, dw, li, df, ta, et, nf, dl, an, bb, au, ac, ob, se, te, so, ta', fi⟩ := o
  generalize ob.or ((fun (_ : Unit) => default_only_best (α := α)) ()) = best
  have a1 : ∀ an c e, resolve_pair (⟨!inv, ec, ri, ro, mo, ba, p3, dw, li, df, ta, et, nf, dl, an, bb, au, ac, best, se, te, ta', so, fi⟩ : Options α) c e =
      resolve_pair (⟨inv, ec, ri, ro, mo, ba, p3, dw, li, df, ta, et, nf, dl, an, bb, au, ac, best, se, te, so, ta', fi⟩ : Options α) c e :=
    fun an c e => x5_resolve (⟨inv, ec, ri, ro, mo, ba, p3, dw, li, df, ta, et, nf, dl, an, bb, au, ac, best, se, te, so, ta', fi⟩ : Options α) c e
  have a2 : ∀ an, Options.sides (⟨!inv, ec, ri, ro, mo, ba, p3, dw, li, df, ta, et, nf, dl, an, bb, au, ac, best, se, te, ta', so, fi⟩ : Options α) =
      Options.sides (⟨inv, ec, ri, ro, mo, ba, p3, dw, li, df, ta, et, nf, dl, an, bb, au, ac, best, se, te, so, ta', fi⟩ : Options α) :=
    fun an => x5_flip_sides (⟨inv, ec, ri, ro, mo, ba, p3, dw, li, df, ta, et, nf, dl, an, bb, au, ac, best, se, te, so, ta', fi⟩ : Options α)
  have a3 : ∀ an l, style_for (⟨!inv, ec, ri, ro, mo, ba, p3, dw, li, df, ta, et, nf, dl, an, bb, au, ac, best, se, te, ta', so, fi⟩ : Options α) l =
      style_for (⟨inv, ec, ri, ro, mo, ba, p3, dw, li, df, ta, et, nf, dl, an, bb, au, ac, best, se, te, so, ta', fi⟩ : Options α) l := fun an l => rfl
  refine x5_ite Iff.rfl rfl fun _ => ?_
  refine x5_ite Iff.rfl rfl fun _ => ?_
  cases an with
  | none =>
    refine Eq.trans ?_ (Eq.refl _)
    x5_head
    rw [a1]
    generalize resolve_pair (α := α) _ _ _ = r
    rcases r with ⟨q, e3⟩ | ⟨⟨source, target, src, dst⟩, e3⟩
    · rfl
    · simp (config := { zeta := false, zetaHave := false }) only [a2, a3]
      rfl
  | some name =>
    refine Eq.trans ?_ (Eq.refl _)
    x5_head
    cases Catalog.area_bbox (α := α) (Catalog.open' (α := α)) name with
    | error q => rfl
    | ok area =>
      x5_head
      rw [a1]
      generalize resolve_pair (α := α) _ _ _ = r
      rcases r with ⟨q, e3⟩ | ⟨⟨source, target, src, dst⟩, e3⟩
      · rfl
      · simp (config := { zeta := false, zetaHave := false }) only [a2, a3]
        rfl

/-! ## The command line -/

/-- The options before any word is read. -/
private def x5_start (prog : String) : Options α := { inverse := Rs.startsWith prog (Rs.pStr "inv"), echo := false, reverse_in := false, reverse_out := false, monitor := false, allow_ballpark := true, promote_3d := false, dms_wide := false, list := false, dms_fract := (3 : Int), tag := '#', error_text := "*\t*", number_fmt := none, debug_level := none, area_name := none, bbox := none, authority := none, accuracy := none, only_best := none, source_epoch := none, target_epoch := none, source := "", target := "", files := #[] }

/-- The five marks without a value. -/
private def x5_mark (w : String) (o : Options α) : Option (Options α) :=
  if w = "-I" then some { o with inverse := true } else if w = "-E" then some { o with echo := true } else if w = "-r" then some { o with reverse_in := true }
  else if w = "-s" then some { o with reverse_out := true } else if w = "-v" then some { o with monitor := true } else none

private theorem x5_cluster (w : String) (i : Int) (args : Array String) (o o' : Options α) (raw : Option String) (h : x5_mark w o = some o') :
    cluster (α := α) w i args o raw = .ok (.Stay, i, o', raw) := by
  have run : ∀ (c : Char), Rs.chars w = #['-', c] → w ≠ "-" → (c = 'I' ∧ o' = { o with inverse := true } ∨ c = 'E' ∧ o' = { o with echo := true } ∨
      c = 'r' ∧ o' = { o with reverse_in := true } ∨ c = 's' ∧ o' = { o with reverse_out := true } ∨ c = 'v' ∧ o' = { o with monitor := true }) →
      cluster (α := α) w i args o raw = .ok (.Stay, i, o', raw) := by
    intro c chars dash hc
    unfold cluster
    rw [chars]
    dsimp only
    refine while_ok_bind (Rs.loopFuel) _ _ _ _ (fun s => s = (none, i, o, raw, (0 : Int)) ∨ s = (none, i, o', raw, (1 : Int)))
      (fun s => s.1 = none ∧ s.2.1 = i ∧ s.2.2.1 = o' ∧ s.2.2.2.1 = raw) (fun s => (2 - s.2.2.2.2).toNat) (Or.inl rfl) (by show 2 < 1000000; norm_num) ?_ ?_
    · rintro ⟨x, a, b, c, d⟩ ⟨h0, h1, h2, h3⟩
      dsimp only at h0 h1 h2 h3
      subst h0 h1 h2 h3
      rfl
    · rintro k s (rfl | rfl)
      · right
        refine ⟨_, ?_, Or.inr rfl, by simp⟩
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Rs.idx] <;> rfl
      · left
        refine ⟨(none, i, o', raw, (2 : Int)), ?_, rfl, rfl, rfl, rfl⟩
        simp [dash]
        rfl
  unfold x5_mark at h
  split_ifs at h with h1 h2 h3 h4 h5 <;> (try cases h) <;> subst w
  · exact run 'I' (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩)
  · exact run 'E' (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact run 'r' (by decide) (by decide) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact run 's' (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · exact run 'v' (by decide) (by decide) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

/-- What a word does: a mark is noted, the first name is the source, the second the target, the others are files. -/
private def x5_read (o : Options α) (w : String) : Options α :=
  match x5_mark w o with
  | some o' => o'
  | none => if o.source.isEmpty = true then { o with source := w } else if o.target.isEmpty = true then { o with target := w } else { o with files := o.files.push w }

/-- A word of a simple command: one of the five marks, or a name that starts with neither sign. -/
def X5Simple (w : String) : Prop :=
  w ∈ ["-I", "-E", "-r", "-s", "-v"] ∨ Rs.startsWith w (Rs.pChar '-') = false ∧ Rs.startsWith w (Rs.pChar '+') = false

private theorem x5_parse_words (prog : String) (words : List String) (err : Gen.outside.Sink) (hl : words.length < Rs.loopFuel) (h : ∀ w ∈ words, X5Simple w) :
    parse (α := α) prog words.toArray err = .ok (words.foldl x5_read (x5_start prog), err) := by
  have plus : (words.toArray.any fun arg => Rs.startsWith arg (Rs.pChar '+')) = false := by
    rw [List.any_toArray, List.any_eq_false]
    intro w hw
    rcases h w hw with m | m
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl | rfl | rfl <;> decide
    · simp [m.2]
  unfold parse
  rw [plus]
  dsimp only
  refine while_ok_bind (Rs.loopFuel) _ _ _ _ (fun s => ∃ k : ℕ, k ≤ words.length ∧ s = (none, err, (words.take k).foldl x5_read (x5_start prog), false, none, (k : Int)))
    (fun s => s = (none, err, words.foldl x5_read (x5_start prog), false, none, (words.length : Int))) (fun s => words.length - s.2.2.2.2.2.toNat) ⟨0, by omega, rfl⟩ (by simpa using hl) ?_ ?_
  · rintro s rfl; rfl
  · rintro n s ⟨k, hk, rfl⟩
    dsimp only
    by_cases c : k < words.length
    swap
    · left
      have e : k = words.length := by omega
      subst e
      refine ⟨_, ?_, rfl⟩
      rw [ite_eq_left (by simp), List.take_length]
      rfl
    right
    have here : Rs.idx words.toArray (k : Int) = words[k] := by simp [Rs.idx, Array.getD_eq_getD_getElem?, c]
    have next : (words.take (k + 1)).foldl x5_read (x5_start prog) = x5_read ((words.take k).foldl x5_read (x5_start (α := α) prog)) words[k] := by
      rw [List.take_succ_eq_append_getElem c, List.foldl_append]; rfl
    refine ⟨_, ?_, ⟨k + 1, c, by rw [next]⟩, by simp; omega⟩
    rw [ite_eq_right (by simpa using c), here]
    have hw := h _ (List.getElem_mem c)
    generalize words[k] = w at hw
    generalize (words.take k).foldl x5_read (x5_start (α := α) prog) = o
    have long : ∀ v ∈ ["--area", "--bbox", "--authority", "--accuracy", "--no-ballpark", "--only-best", "--only-best=yes", "--only-best=no", "--3d", "--s_epoch", "--t_epoch"], w ≠ v := by
      intro v hv e
      subst e
      rcases hw with m | m
      · revert m hv; decide +revert
      · have : Rs.startsWith w (Rs.pChar '-') = true := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [m.1] at this; cases this
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at long
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := long
    simp only [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, or_self, ite_false]
    rcases hw with m | ⟨m1, m2⟩
    · have dash : Rs.startsWith w (Rs.pChar '-') = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl | rfl <;> decide
      obtain ⟨o', ho⟩ : ∃ o', x5_mark w o = some o' := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      rw [ite_eq_left dash, x5_cluster w k words.toArray o o' none ho]
      unfold x5_read
      rw [ho]
      rfl
    · have no : x5_mark w o = none := by
        have q : ∀ v : String, Rs.startsWith v (Rs.pChar '-') = true → w ≠ v := by rintro v hv rfl; rw [m1] at hv; cases hv
        unfold x5_mark
        simp only [q "-I" (by decide), q "-E" (by decide), q "-r" (by decide), q "-s" (by decide), q "-v" (by decide), ite_false]
      unfold x5_read
      rw [ite_eq_right (by rw [m1]; decide), no]
      dsimp only
      rw [ite_eq_left (by decide)]
      by_cases s1 : o.source.isEmpty = true
      · rw [ite_eq_left s1, ite_eq_left s1]; rfl
      · rw [ite_eq_right s1, ite_eq_right s1]
        by_cases s2 : o.target.isEmpty = true
        · rw [ite_eq_left s2, ite_eq_left s2]; rfl
        · rw [ite_eq_right s2, ite_eq_right s2]; rfl

/-- The names of a command: its words that are not marks. -/
def x5_names (words : List String) : List String := words.filter fun w => decide (w ∉ ["-I", "-E", "-r", "-s", "-v"])

private def x5_name (o : Options α) (w : String) : Options α :=
  if o.source.isEmpty = true then { o with source := w } else if o.target.isEmpty = true then { o with target := w } else { o with files := o.files.push w }

private def x5_with (words : List String) (o : Options α) : Options α :=
  { o with inverse := o.inverse || decide ("-I" ∈ words), echo := o.echo || decide ("-E" ∈ words), reverse_in := o.reverse_in || decide ("-r" ∈ words),
           reverse_out := o.reverse_out || decide ("-s" ∈ words), monitor := o.monitor || decide ("-v" ∈ words) }

omit [Num α] in
private theorem x5_with_name (words : List String) (o : Options α) (w : String) : x5_name (x5_with words o) w = x5_with words (x5_name o w) := by
  unfold x5_name x5_with
  dsimp only
  split_ifs <;> rfl

omit [Num α] in
private theorem x5_with_names (words names : List String) : ∀ o : Options α, names.foldl x5_name (x5_with words o) = x5_with words (names.foldl x5_name o) := by
  induction names with
  | nil => intro o; rfl
  | cons w names ih => intro o; rw [List.foldl_cons, List.foldl_cons, x5_with_name, ih]

omit [Num α] in
private theorem x5_with_with (a : String) (words : List String) (o : Options α) : x5_with words (x5_with [a] o) = x5_with (a :: words) o := by
  unfold x5_with
  simp only [List.mem_cons, List.not_mem_nil, or_false, Bool.or_assoc, Bool.decide_or]

omit [Num α] in
private theorem x5_fold (words : List String) : ∀ o : Options α, words.foldl x5_read o = x5_with words ((x5_names words).foldl x5_name o) := by
  induction words with
  | nil => intro o; simp [x5_with, x5_names]
  | cons w words ih =>
    intro o
    rw [List.foldl_cons, ih]
    by_cases m : w ∈ ["-I", "-E", "-r", "-s", "-v"]
    · have e1 : x5_names (w :: words) = x5_names words := by unfold x5_names; rw [List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact not_not.mpr m)]
      have e2 : x5_read o w = x5_with [w] o := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with rfl | rfl | rfl | rfl | rfl <;> simp [x5_read, x5_mark, x5_with]
      rw [e1, e2, x5_with_names, x5_with_with]
    · have e1 : x5_names (w :: words) = w :: x5_names words := by unfold x5_names; rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq]; exact m)]
      have e2 : x5_read o w = x5_name o w := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at m
        simp [x5_read, x5_mark, x5_name, m]
      rw [e1, e2, List.foldl_cons]
      unfold x5_with
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at m
      simp [Ne.symm m.1, Ne.symm m.2.1, Ne.symm m.2.2.1, Ne.symm m.2.2.2.1, Ne.symm m.2.2.2.2]

omit [Num α] in
private theorem x5_files (files : List String) : ∀ o : Options α, o.source ≠ "" → o.target ≠ "" → files.foldl x5_name o = { o with files := o.files ++ files.toArray } := by
  induction files with
  | nil => intro o _ _; simp
  | cons w files ih =>
    intro o h1 h2
    have e : x5_name o w = { o with files := o.files.push w } := by simp [x5_name, h1, h2]
    rw [List.foldl_cons, e]
    refine (ih ({ o with files := o.files.push w } : Options α) h1 h2).trans ?_
    simp

/-- The marks `-I`, `-E`, `-r`, `-s`, `-v` can stand anywhere, in any order and more than once: each one says what it says, and the names are read as if the marks were not there. -/
theorem x5_marks_anywhere (prog source target : String) (files words : List String) (err : Gen.outside.Sink) (hs : source ≠ "") (ht : target ≠ "")
    (hl : words.length < Rs.loopFuel) (h : ∀ w ∈ words, X5Simple w) (names : x5_names words = source :: target :: files) :
    ∃ o : Options α, parse (α := α) prog words.toArray err = .ok (o, err) ∧ o.source = source ∧ o.target = target ∧ o.files = files.toArray ∧
      (o.inverse = true ↔ Rs.startsWith prog (Rs.pStr "inv") = true ∨ "-I" ∈ words) ∧ (o.echo = true ↔ "-E" ∈ words) ∧ (o.reverse_in = true ↔ "-r" ∈ words) ∧
      (o.reverse_out = true ↔ "-s" ∈ words) ∧ (o.monitor = true ↔ "-v" ∈ words) := by
  refine ⟨_, x5_parse_words prog words err hl h, ?_⟩
  have e : (x5_names words).foldl x5_name (x5_start (α := α) prog) = { x5_start prog with source := source, target := target, files := files.toArray } := by
    rw [names, List.foldl_cons, List.foldl_cons]
    have e1 : x5_name (x5_start (α := α) prog) source = { x5_start prog with source := source } := rfl
    have e2 : x5_name ({ x5_start prog with source := source } : Options α) target = { x5_start prog with source := source, target := target } := by simp [x5_name, x5_start, hs]
    rw [e1, e2, x5_files files _ hs ht]
    simp [x5_start]
  rw [x5_fold, e]
  simp [x5_with, x5_start]

/-- `cs2cs -I A B` is `cs2cs B A`: same exit code, same text on both outputs, same use of the standard input, whatever the files, the marks `-E`, `-r`, `-s`, `-v` and their places.
For a program whose name does not start with `inv`, and names that do not start with a sign. -/
theorem x5_inverse_is_exchange (exe source target : String) (files words words' : List String) (out err : Gen.outside.Sink) (input : Gen.outside.File)
    (hs : source ≠ "") (ht : target ≠ "") (name : Rs.startsWith (program_name (α := α) (exe :: words).toArray) (Rs.pStr "inv") = false)
    (hl : words.length < Rs.loopFuel) (hl' : words'.length < Rs.loopFuel) (h : ∀ w ∈ words, X5Simple w) (h' : ∀ w ∈ words', X5Simple w)
    (names : x5_names words = source :: target :: files) (names' : x5_names words' = target :: source :: files)
    (with_inverse : "-I" ∈ words) (without : "-I" ∉ words') (marks : ∀ m ∈ ["-E", "-r", "-s", "-v"], m ∈ words ↔ m ∈ words') :
    command (α := α) (exe :: words).toArray out err input = command (α := α) (exe :: words').toArray out err input := by
  have slice : ∀ l : List String, Rs.slice (exe :: l).toArray 1 (Int.ofNat (exe :: l).toArray.size) = l.toArray := by
    intro l; simp [Rs.slice]
  have prog : ∀ l l' : List String, program_name (α := α) (exe :: l).toArray = program_name (α := α) (exe :: l').toArray := fun l l' => rfl
  have full : ∀ (l : List String) a b r, x5_names l = a :: b :: r → l.toArray.isEmpty = false := by
    intro l a b r e
    cases l with
    | nil => cases e
    | cons => rfl
  have help : ∀ l : List String, (∀ w ∈ l, X5Simple w) → l.toArray.any (fun arg => decide (arg = "-h") || decide (arg = "--help")) = false := by
    intro l hl
    rw [List.any_toArray, List.any_eq_false]
    intro w hw
    have q := hl w hw
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rintro (rfl | rfl) <;> rcases q with q | q <;> revert q <;> decide
  have fold : ∀ (l : List String) a b, a ≠ "" → b ≠ "" → x5_names l = a :: b :: files →
      l.foldl x5_read (x5_start (α := α) (program_name (α := α) (exe :: words).toArray)) =
        x5_with l { x5_start (program_name (α := α) (exe :: words).toArray) with source := a, target := b, files := files.toArray } := by
    intro l a b ha hb e
    rw [x5_fold, e, List.foldl_cons, List.foldl_cons]
    generalize program_name (α := α) (exe :: words).toArray = prog
    have e1 : x5_name (x5_start (α := α) prog) a = { x5_start prog with source := a } := rfl
    have e2 : x5_name ({ x5_start prog with source := a } : Options α) b = { x5_start prog with source := a, target := b } := by simp [x5_name, x5_start, ha]
    rw [e1, e2, x5_files files _ ha hb]
    simp [x5_start]
  refine x5_command_flip (exe :: words).toArray (exe :: words').toArray _ (proj_debug_level (α := α) err).2 out err input (prog words words')
    (by rw [slice]; exact full _ _ _ _ names) (by rw [slice]; exact full _ _ _ _ names') (by rw [slice]; exact help _ h) (by rw [slice]; exact help _ h')
    (by rw [slice, x5_parse_words _ _ _ hl h, fold words source target hs ht names]) ?_
  rw [slice, x5_parse_words _ _ _ hl' h', prog words' words, fold words' target source ht hs names']
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at marks
  simp [x5_with, x5_start, name, with_inverse, without, marks.1, marks.2.1, marks.2.2.1, marks.2.2.2]

end ProjModel.X5Swap

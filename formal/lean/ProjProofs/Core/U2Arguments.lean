import ProjProofs.Reals
import ProjModel.Gen.bin.cs2cs

/-! # cs2cs: its arguments -/

namespace ProjModel.U2Arguments

open ProjModel Gen.bin.cs2cs Gen.outside

variable {α : Type} [Num α]

/-! ## What each argument does -/

/-- The options before the first argument; a program named `inv...` goes from the target to the source. -/
def u2_start (α : Type) [Num α] (prog : String) : Options α :=
  { inverse := Rs.startsWith prog (Rs.pStr "inv"), echo := false, reverse_in := false, reverse_out := false, monitor := false,
    allow_ballpark := true, promote_3d := false, dms_wide := false, list := false, dms_fract := 3, tag := '#',
    error_text := "*\t*", number_fmt := none, debug_level := none, area_name := none, bbox := none, authority := none,
    accuracy := none, only_best := none, source_epoch := none, target_epoch := none, source := "", target := "", files := #[] }

/-- The options that take the next argument, and what they do with it. -/
def u2_valued (α : Type) [Num α] (arg value : String) (opts : Options α) (err : Sink) :
    Option (Except (AppError × Sink) (Options α × Sink)) :=
  let number := parse_locale_f64 (α := α) value
  if arg = "--area" then some (.ok ({ opts with area_name := some value }, err))
  else if arg = "--bbox" then some (match parse_bbox (α := α) value err with
    | .ok (box, err) => .ok ({ opts with bbox := some box }, err)
    | .error e => .error e)
  else if arg = "--authority" then some (.ok ({ opts with authority := some value }, err))
  else if arg = "--accuracy" then some (match number with
    | .ok x => .ok ({ opts with accuracy := some x }, err)
    | .error m => .error (⟨1, "Invalid value for option --accuracy: " ++ m, true⟩, err))
  else if arg = "--s_epoch" then some (match number with
    | .ok x => .ok ({ opts with source_epoch := some x }, err)
    | .error m => .error (⟨3, "invalid --s_epoch: " ++ m, false⟩, err))
  else if arg = "--t_epoch" then some (match number with
    | .ok x => .ok ({ opts with target_epoch := some x }, err)
    | .error m => .error (⟨3, "invalid --t_epoch: " ++ m, false⟩, err))
  else none

/-- The options that stand alone. -/
def u2_alone (arg : String) (opts : Options α) : Option (Options α) :=
  if arg = "--no-ballpark" then some { opts with allow_ballpark := false }
  else if arg = "--only-best" ∨ arg = "--only-best=yes" then some { opts with only_best := some true }
  else if arg = "--only-best=no" then some { opts with only_best := some false }
  else if arg = "--3d" then some { opts with promote_3d := true }
  else none

/-- A word more of a PROJ string, after a blank unless it is the first. -/
def u2_glue (text word : String) : String := if text = "" then word else text ++ " " ++ word

/-- An argument that is no option. `proj` tells whether an argument starts with a plus sign: without one, the source, the target and
the files come in this order; with one, `+to` goes to the target and the words with a plus sign make the two strings. -/
def u2_word (proj : Bool) (toward : Bool) (arg : String) (opts : Options α) : Bool × Options α :=
  if proj = false then
    (toward, if opts.source = "" then { opts with source := arg } else if opts.target = "" then { opts with target := arg }
      else { opts with files := opts.files.push arg })
  else if arg = "+to" then (true, opts)
  else if Rs.startsWith arg (Rs.pChar '+') = true then
    (toward, if toward = true then { opts with target := u2_glue opts.target arg } else { opts with source := u2_glue opts.source arg })
  else (toward, if toward = false then { opts with source := arg } else if opts.target = "" then { opts with target := arg }
    else { opts with files := opts.files.push arg })

/-- What is known between two arguments: the error output, the options, whether `+to` was seen, the format, the next place. -/
abbrev U2State (α : Type) := Sink × Options α × Bool × Option String × Int

/-- One argument: the state after it, and whether the program stops reading there. -/
def u2_argument (args : Array String) (s : U2State α) : Except (AppError × Sink) (Bool × U2State α) :=
  let (err, opts, toward, fmt, i) := s
  let arg := Rs.idx args i
  match u2_valued α arg (Rs.idx args (i + 1)) opts err with
  | some r =>
    if args[(i + 1).toNat]? = none then .error (⟨1, "missing argument for " ++ arg, false⟩, err)
    else match r with
      | .ok (opts, err) => .ok (false, err, opts, toward, fmt, i + 1 + 1)
      | .error e => .error e
  | none => match u2_alone arg opts with
    | some opts => .ok (false, err, opts, toward, fmt, i + 1)
    | none =>
      if Rs.startsWith arg (Rs.pChar '-') = true then
        match cluster (α := α) arg i args opts fmt with
        | .ok (.Stay, i, opts, fmt) => .ok (false, err, opts, toward, fmt, i + 1)
        | .ok (.List, i, opts, fmt) => .ok (true, err, opts, toward, fmt, i)
        | .error e => .error (e.1, err)
      else
        let r := u2_word (args.any fun arg => Rs.startsWith arg (Rs.pChar '+')) toward arg opts
        .ok (false, err, r.2, r.1, fmt, i + 1)

/-- The format of `-f` or `-d` is read after the last argument. -/
def u2_finish (s : U2State α) : Except (AppError × Sink) (Options α × Sink) :=
  match s.2.2.2.1 with
  | none => .ok (s.2.1, s.1)
  | some text => match parse_num_fmt (α := α) text with
    | some f => .ok ({ s.2.1 with number_fmt := some f }, s.1)
    | none => .error (⟨3, "invalid format string", false⟩, s.1)

/-- The arguments one after the other. -/
def u2_arguments (args : Array String) : ℕ → U2State α → Except (AppError × Sink) (Options α × Sink)
  | 0, s => u2_finish s
  | n + 1, s =>
    if s.2.2.2.2 < Int.ofNat args.size then match u2_argument args s with
      | .error e => .error e
      | .ok (true, s) => .ok (s.2.1, s.1)
      | .ok (false, s) => u2_arguments args n s
    else u2_finish s

/-! ## The loop of the program is that reading -/

private abbrev E (α : Type) := Option (Options α × Sink) × U2State α

private theorem u2_loop (args : Array String) (f : ℕ → E α → Except (AppError × Sink) (ForInStep (E α)))
    (k : E α → Except (AppError × Sink) (Options α × Sink))
    (hf : ∀ a s, f a (none, s) = if ¬ s.2.2.2.2 < Int.ofNat args.size then .ok (.done (none, s))
      else match u2_argument args s with
        | .error e => .error e
        | .ok (true, s) => .ok (.done (some (s.2.1, s.1), s))
        | .ok (false, s) => .ok (.yield (none, s)))
    (hk : ∀ e s, k (e, s) = match e with | some r => .ok r | none => u2_finish s) (l : List ℕ) :
    ∀ s : U2State α, ((forIn l ((none, s) : E α) f : Except (AppError × Sink) (E α)) >>= k) = u2_arguments args l.length s := by
  induction l with
  | nil => intro s; rw [List.forIn_nil]; exact hk none s
  | cons a l ih =>
    intro s
    rw [List.forIn_cons, hf, List.length_cons]
    unfold u2_arguments
    by_cases h : s.2.2.2.2 < Int.ofNat args.size
    · rw [ite_eq_right (not_not.mpr h), ite_eq_left h]
      cases u2_argument args s with
      | error e => rfl
      | ok r =>
        obtain ⟨b, s'⟩ := r
        cases b with
        | true => exact hk _ _
        | false => exact ih s'
    · rw [ite_eq_left h, ite_eq_right h]
      exact hk none s

theorem u2_parse (prog : String) (args : Array String) (err : Sink) :
    parse (α := α) prog args err = u2_arguments args Rs.loopFuel (err, u2_start α prog, false, none, 0) := by
  unfold parse
  dsimp only []
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hl : (List.range' 0 (Std.Legacy.Range.size [0:Rs.loopFuel])).length = Rs.loopFuel := by
    rw [List.length_range']; simp [Std.Legacy.Range.size]
  conv_rhs => rw [← hl]
  refine u2_loop args _ _ ?_ ?_ _ _
  · rintro a ⟨err, opts, toward, fmt, i⟩
    dsimp only []
    by_cases hi : i < Int.ofNat args.size
    swap
    · rw [ite_eq_left hi, ite_eq_left hi]; rfl
    rw [ite_eq_right (not_not.mpr hi), ite_eq_right (not_not.mpr hi)]
    unfold u2_argument
    dsimp only []
    have hn : Rs.getO args (i + 1) = args[(i + 1).toNat]? := rfl
    have hv : ∀ v, args[(i + 1).toNat]? = some v → Rs.idx args (i + 1) = v := by
      intro v h
      unfold Rs.idx
      rw [Array.getD_eq_getD_getElem?, h]; rfl
    rw [hn]
    generalize Rs.idx args i = arg
    generalize hq : args[(i + 1).toNat]? = next at hv
    by_cases ha : arg = "--area"
    · subst ha
      simp only [u2_valued, String.reduceEq, ite_true, ite_false]
      cases next with
      | none => rfl
      | some v => rw [hv v rfl]; rfl
    by_cases hb : arg = "--bbox"
    · subst hb
      simp only [u2_valued, String.reduceEq, ite_true, ite_false]
      cases next with
      | none => cases parse_bbox (α := α) (Rs.idx args (i + 1)) err <;> rfl
      | some v =>
        rw [hv v rfl]
        cases hp : parse_bbox (α := α) v err <;> simp only [Rs.okOr, Except.mapError, bind, Except.bind, hp] <;> rfl
    by_cases hc : arg = "--authority"
    · subst hc
      simp only [u2_valued, String.reduceEq, ite_true, ite_false]
      cases next with
      | none => rfl
      | some v => rw [hv v rfl]; rfl
    by_cases hd : arg = "--accuracy"
    · subst hd
      simp only [u2_valued, String.reduceEq, ite_true, ite_false]
      cases next with
      | none => cases parse_locale_f64 (α := α) (Rs.idx args (i + 1)) <;> rfl
      | some v =>
        rw [hv v rfl]
        cases hp : parse_locale_f64 (α := α) v <;> simp only [Rs.okOr, Except.mapError, bind, Except.bind, hp] <;> rfl
    by_cases he : arg = "--s_epoch"
    · subst he
      simp only [u2_valued, String.reduceEq, ite_true, ite_false, or_self]
      cases next with
      | none => cases parse_locale_f64 (α := α) (Rs.idx args (i + 1)) <;> rfl
      | some v =>
        rw [hv v rfl]
        cases hp : parse_locale_f64 (α := α) v <;> simp only [Rs.okOr, Except.mapError, bind, Except.bind, hp] <;> rfl
    by_cases hf : arg = "--t_epoch"
    · subst hf
      simp only [u2_valued, String.reduceEq, ite_true, ite_false, or_self]
      cases next with
      | none => cases parse_locale_f64 (α := α) (Rs.idx args (i + 1)) <;> rfl
      | some v =>
        rw [hv v rfl]
        cases hp : parse_locale_f64 (α := α) v <;> simp only [Rs.okOr, Except.mapError, bind, Except.bind, hp] <;> rfl
    have h0 : ∀ v, u2_valued α arg v opts err = none := by
      intro v; simp only [u2_valued, ha, hb, hc, hd, he, hf, ite_false]
    simp only [h0, ha, hb, hc, hd, he, hf, ite_false, u2_alone]
    by_cases k1 : arg = "--no-ballpark"
    · simp only [k1, ite_true]; rfl
    by_cases k2 : arg = "--only-best" ∨ arg = "--only-best=yes"
    · simp only [k1, k2, ite_true, ite_false]; rfl
    by_cases k3 : arg = "--only-best=no"
    · simp only [k3, String.reduceEq, or_self, ite_true, ite_false]; rfl
    by_cases k4 : arg = "--3d"
    · simp only [k4, String.reduceEq, or_self, ite_true, ite_false]; rfl
    simp only [k1, k2, k3, k4, ite_false]
    by_cases k5 : Rs.startsWith arg (Rs.pChar '-') = true
    · simp only [k5, ite_true]
      cases cluster (α := α) arg i args opts fmt with
      | error e => rfl
      | ok r =>
        obtain ⟨c, i', opts', fmt'⟩ := r
        cases c <;> rfl
    · simp only [k5, ite_false]
      generalize (args.any fun arg => Rs.startsWith arg (Rs.pChar '+')) = proj
      have em : ∀ s : String, s.isEmpty = true ↔ s = "" := fun s => String.isEmpty_iff
      have pu : ∀ s : String, s.push ' ' = s ++ " " := fun s => by rw [String.push_eq_append]; rfl
      simp only [em, pu, u2_word, u2_glue]
      cases proj
      · simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        by_cases c1 : opts.source = "" <;> by_cases c2 : opts.target = "" <;> simp only [c1, c2, ite_true, ite_false] <;> rfl
      · simp only [not_true_eq_false, ite_false, Bool.true_eq_false]
        by_cases c0 : arg = "+to"
        · simp only [c0, ite_true]; rfl
        · by_cases c3 : Rs.startsWith arg (Rs.pChar '+') = true
          · cases toward <;> by_cases c1 : opts.source = "" <;> by_cases c2 : opts.target = "" <;>
              simp only [c0, c1, c2, c3, ite_true, ite_false, not_true_eq_false, not_false_eq_true, Bool.false_eq_true, String.empty_append] <;> rfl
          · cases toward <;> by_cases c1 : opts.source = "" <;> by_cases c2 : opts.target = "" <;>
              simp only [c0, c1, c2, c3, ite_true, ite_false, not_true_eq_false, not_false_eq_true, Bool.false_eq_true, Bool.true_eq_false] <;> rfl
  · rintro e ⟨err, opts, toward, fmt, i⟩
    cases e with
    | some r => rfl
    | none =>
      cases fmt with
      | none => rfl
      | some text =>
        unfold u2_finish
        dsimp only []
        cases parse_num_fmt (α := α) text <;> rfl

/-! ## Commands without an option -/

/-- The words read one after the other. -/
def u2_words (proj : Bool) (words : List String) (s : Bool × Options α) : Bool × Options α :=
  words.foldl (fun s word => u2_word proj s.1 word s.2) s

private theorem u2_no_option (arg : String) (h : Rs.startsWith arg (Rs.pChar '-') = false) (v : String) (opts : Options α) (err : Sink) :
    u2_valued α arg v opts err = none ∧ u2_alone arg opts = none := by
  have ne : ∀ o : String, Rs.startsWith o (Rs.pChar '-') = true → arg ≠ o := by
    rintro o ho rfl; rw [h] at ho; cases ho
  have a1 := ne "--area" (by decide)
  have a2 := ne "--bbox" (by decide)
  have a3 := ne "--authority" (by decide)
  have a4 := ne "--accuracy" (by decide)
  have a5 := ne "--s_epoch" (by decide)
  have a6 := ne "--t_epoch" (by decide)
  have b1 := ne "--no-ballpark" (by decide)
  have b2 := ne "--only-best" (by decide)
  have b3 := ne "--only-best=yes" (by decide)
  have b4 := ne "--only-best=no" (by decide)
  have b5 := ne "--3d" (by decide)
  simp only [u2_valued, u2_alone, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, or_self, ite_false, and_self]

theorem u2_parse_words (prog : String) (args : Array String) (err : Sink) (hl : args.size ≤ Rs.loopFuel)
    (h : ∀ arg ∈ args, Rs.startsWith arg (Rs.pChar '-') = false) :
    parse (α := α) prog args err =
      .ok ((u2_words (args.any fun arg => Rs.startsWith arg (Rs.pChar '+')) args.toList (false, u2_start α prog)).2, err) := by
  rw [u2_parse]
  generalize hp : (args.any fun arg => Rs.startsWith arg (Rs.pChar '+')) = proj
  have main : ∀ (n i : ℕ) (toward : Bool) (opts : Options α), args.size - i ≤ n →
      u2_arguments args n (err, opts, toward, none, (i : Int)) = .ok ((u2_words proj (args.toList.drop i) (toward, opts)).2, err) := by
    intro n
    induction n with
    | zero =>
      intro i toward opts hn
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      rfl
    | succ n ih =>
      intro i toward opts hn
      unfold u2_arguments
      by_cases hi : i < args.size
      · rw [ite_eq_left (by simpa using hi)]
        have hx : Rs.idx args (i : Int) = args[i] := by simp [Rs.idx, Array.getD_eq_getD_getElem?, hi]
        have hd : args.toList.drop i = args[i] :: args.toList.drop (i + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa using hi)]; simp
        have ho := u2_no_option (α := α) args[i] (h _ (Array.getElem_mem hi)) (Rs.idx args ((i : Int) + 1)) opts err
        have hstep : u2_argument args (err, opts, toward, none, (i : Int)) =
            .ok (false, err, (u2_word proj toward args[i] opts).2, (u2_word proj toward args[i] opts).1, none, ((i + 1 : ℕ) : Int)) := by
          unfold u2_argument
          simp only [hx, ho.1, ho.2, h _ (Array.getElem_mem hi), Bool.false_eq_true, ite_false, hp]
          push_cast; rfl
        rw [hstep]
        simp only
        rw [ih (i + 1) _ _ (by omega), hd]
        rfl
      · rw [ite_eq_right (by simpa using hi), List.drop_eq_nil_of_le (by simpa using hi)]
        rfl
  have := main Rs.loopFuel 0 false (u2_start α prog) (by simpa using hl)
  simpa using this

private theorem u2_plus (l : List String) (h : ∀ w ∈ l, Rs.startsWith w (Rs.pChar '+') = false) :
    (l.toArray.any fun arg => Rs.startsWith arg (Rs.pChar '+')) = false := by
  simpa using h

/-- Names or codes: the first is the source, the second the target, the others are files, in order. -/
theorem u2_parse_names (prog source target : String) (files : List String) (err : Sink) (hs : source ≠ "") (ht : target ≠ "")
    (hl : files.length + 2 ≤ Rs.loopFuel)
    (h : ∀ w ∈ source :: target :: files, Rs.startsWith w (Rs.pChar '-') = false ∧ Rs.startsWith w (Rs.pChar '+') = false) :
    parse (α := α) prog (source :: target :: files).toArray err =
      .ok ({ u2_start α prog with source := source, target := target, files := files.toArray }, err) := by
  rw [u2_parse_words _ _ _ (by simp; omega) (fun w hw => (h w (by simpa using hw)).1), u2_plus _ (fun w hw => (h w hw).2)]
  have rest : ∀ (l : List String) (o : Options α), o.source ≠ "" → o.target ≠ "" →
      (u2_words false l (false, o)).2 = { o with files := o.files ++ l.toArray } := by
    intro l
    induction l with
    | nil => intro o _ _; simp [u2_words]
    | cons w l ih =>
      intro o h1 h2
      have e : u2_words false (w :: l) (false, o) = u2_words false l (false, { o with files := o.files.push w }) := by
        unfold u2_words
        rw [List.foldl_cons]
        simp only [u2_word, h1, h2, ite_true, ite_false]
      rw [e, ih { o with files := o.files.push w } h1 h2]
      simp
  have e : u2_words false (source :: target :: files) (false, u2_start α prog) =
      u2_words false files (false, { u2_start α prog with source := source, target := target }) := by
    unfold u2_words
    rw [List.foldl_cons, List.foldl_cons]
    congr 1
    simp only [u2_word, u2_start, hs, ite_true, ite_false]
  simp only [e]
  rw [rest files _ hs ht]
  simp [u2_start]

/-- Two PROJ strings: the words before `+to` make the source, those after it the target, a blank between two words. -/
theorem u2_parse_proj_strings (prog : String) (source target : List String) (err : Sink)
    (hl : source.length + target.length + 1 ≤ Rs.loopFuel)
    (h : ∀ w ∈ source ++ target, Rs.startsWith w (Rs.pChar '+') = true ∧ w ≠ "+to") :
    parse (α := α) prog (source ++ "+to" :: target).toArray err =
      .ok ({ u2_start α prog with source := source.foldl u2_glue "", target := target.foldl u2_glue "" }, err) := by
  have minus : ∀ w : String, Rs.startsWith w (Rs.pChar '+') = true → Rs.startsWith w (Rs.pChar '-') = false := by
    intro w hw
    unfold Rs.startsWith Rs.pChar Rs.pFn at *
    cases hc : w.toList with
    | nil => rfl
    | cons c t =>
      rw [hc] at hw
      simp only [beq_iff_eq] at hw ⊢
      split_ifs at hw with h1
      · subst h1; rfl
      · cases hw
  have some_plus : ((source ++ "+to" :: target).toArray.any fun arg => Rs.startsWith arg (Rs.pChar '+')) = true := by
    rw [Array.any_eq_true']
    exact ⟨"+to", by simp, by decide⟩
  rw [u2_parse_words _ _ _ (by simp; omega) (fun w hw => ?_), some_plus]
  swap
  · have : w ∈ source ++ "+to" :: target := by simpa using hw
    rcases List.mem_append.mp this with m | m
    · exact minus w (h w (by simp [m])).1
    · rcases List.mem_cons.mp m with rfl | m
      · decide
      · exact minus w (h w (by simp [m])).1
  have first : ∀ (l : List String) (o : Options α), (∀ w ∈ l, Rs.startsWith w (Rs.pChar '+') = true ∧ w ≠ "+to") →
      u2_words true l (false, o) = (false, { o with source := l.foldl u2_glue o.source }) ∧
        u2_words true l (true, o) = (true, { o with target := l.foldl u2_glue o.target }) := by
    intro l
    induction l with
    | nil => intro o _; exact ⟨rfl, rfl⟩
    | cons w l ih =>
      intro o hw
      obtain ⟨h1, h2⟩ := hw w (by simp)
      have hr := fun o => ih o fun v hv => hw v (by simp [hv])
      constructor
      · have e : u2_words true (w :: l) (false, o) = u2_words true l (false, { o with source := u2_glue o.source w }) := by
          unfold u2_words
          rw [List.foldl_cons]
          simp only [u2_word, h1, h2, ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true]
        rw [e, (hr _).1]; rfl
      · have e : u2_words true (w :: l) (true, o) = u2_words true l (true, { o with target := u2_glue o.target w }) := by
          unfold u2_words
          rw [List.foldl_cons]
          simp only [u2_word, h1, h2, ite_true, ite_false, Bool.true_eq_false]
        rw [e, (hr _).2]; rfl
  have split : u2_words true (source ++ "+to" :: target) (false, u2_start α prog) =
      u2_words true target (true, (u2_words true source (false, u2_start α prog)).2) := by
    unfold u2_words
    rw [List.foldl_append, List.foldl_cons]
    congr 1
  simp only [split]
  rw [(first source _ fun w hw => h w (by simp [hw])).1, (first target _ fun w hw => h w (by simp [hw])).2]
  rfl

/-! ## What is refused -/

/-- An option that takes a value, at the end of the command. -/
theorem u2_parse_missing (prog arg : String) (err : Sink)
    (h : arg ∈ ["--area", "--bbox", "--authority", "--accuracy", "--s_epoch", "--t_epoch"]) :
    parse (α := α) prog #[arg] err = .error ({ code := 1, message := "missing argument for " ++ arg, plain := false }, err) := by
  rw [u2_parse]
  change u2_arguments #[arg] (999999 + 1) _ = _
  unfold u2_arguments
  rw [ite_eq_left (by simp)]
  have : u2_argument #[arg] ((err, u2_start α prog, false, none, 0) : U2State α) =
      .error ({ code := 1, message := "missing argument for " ++ arg, plain := false }, err) := by
    unfold u2_argument
    have h0 : Rs.idx #[arg] 0 = arg := rfl
    simp only [h0]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [u2_valued]
  rw [this]

private def u2_code {S β : Type} (c : Int) (x : Except (AppError × S) β) : Prop := ∀ e, x = .error e → e.1.code = c

private theorem u2_code_ok {S β : Type} {c : Int} (b : β) : u2_code c (.ok b : Except (AppError × S) β) := by
  intro e h; cases h

private theorem u2_code_error {S β : Type} {c : Int} (e : AppError × S) (h : e.1.code = c) :
    u2_code c (.error e : Except (AppError × S) β) := by
  intro e' h'; cases h'; exact h

private theorem u2_code_bind {S β γ : Type} {c : Int} (x : Except (AppError × S) β) (k : β → Except (AppError × S) γ)
    (hx : u2_code c x) (hk : ∀ b, u2_code c (k b)) : u2_code c (x >>= k) := by
  cases x with
  | error e => intro e' h; cases h; exact hx e rfl
  | ok b => exact hk b

private theorem u2_code_loop {S σ ι : Type} {c : Int} (f : ι → σ → Except (AppError × S) (ForInStep σ))
    (hf : ∀ a s, u2_code c (f a s)) (l : List ι) : ∀ s, u2_code c (forIn l s f) := by
  induction l with
  | nil => intro s; exact u2_code_ok s
  | cons a l ih =>
    intro s
    rw [List.forIn_cons]
    refine u2_code_bind _ _ (hf a s) fun r => ?_
    cases r with
    | done b => exact u2_code_ok b
    | yield b => exact ih b

private theorem u2_code_missing {S β : Type} {c : Int} (x : Option β) (e : AppError) (g : AppError → AppError × S) (h : (g e).1.code = c) :
    u2_code c (Except.mapError g (Rs.okOr x e)) := by
  cases x with
  | none => exact u2_code_error _ h
  | some b => exact u2_code_ok b

private theorem u2_code_bbox (text : String) (err : Sink) : u2_code 1 (parse_bbox (α := α) text err) := by
  unfold parse_bbox
  dsimp only []
  split_ifs
  · exact u2_code_error _ rfl
  · rw [← Array.forIn_toList]
    refine u2_code_bind _ _ (u2_code_loop _ (fun a s => ?_) _ _) fun b => ?_
    · refine u2_code_bind _ _ ?_ fun _ => u2_code_ok _
      cases parse_locale_f64 (α := α) a.2 with
      | error e => exact u2_code_error _ rfl
      | ok x => exact u2_code_ok _
    · split_ifs <;> exact u2_code_ok _

private theorem u2_code_cluster (arg : String) (i : Int) (args : Array String) (opts : Options α) (fmt : Option String) :
    u2_code 1 (cluster (α := α) arg i args opts fmt) := by
  unfold cluster
  dsimp only []
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine u2_code_bind _ _ (u2_code_loop _ (fun a s => ?_) _ _) fun b => ?_
  · repeat' first
      | exact u2_code_ok _
      | exact u2_code_error _ rfl
      | exact u2_code_missing _ _ _ rfl
      | refine u2_code_bind _ _ ?_ fun _ => ?_
      | split
  · split <;> exact u2_code_ok _

/-- Whatever the command, a refusal of its arguments has the code 1 or 3. -/
theorem u2_parse_codes (prog : String) (args : Array String) (err : Sink) (e : AppError × Sink)
    (h : parse (α := α) prog args err = .error e) : e.1.code = 1 ∨ e.1.code = 3 := by
  rw [u2_parse] at h
  have fin : ∀ s : U2State α, u2_finish s = .error e → e.1.code = 1 ∨ e.1.code = 3 := by
    intro s h
    unfold u2_finish at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact Or.inr rfl
  have one : ∀ s : U2State α, u2_argument args s = .error e → e.1.code = 1 ∨ e.1.code = 3 := by
    rintro ⟨err, opts, toward, fmt, i⟩ h
    unfold u2_argument at h
    simp only at h
    cases hv : u2_valued α (Rs.idx args i) (Rs.idx args (i + 1)) opts err with
    | some r =>
      rw [hv] at h
      simp only at h
      split_ifs at h with hn
      · cases h; exact Or.inl rfl
      · cases r with
        | ok r => cases h
        | error e' =>
          cases h
          unfold u2_valued at hv
          simp only at hv
          split_ifs at hv <;> (try cases hv) <;> (try (simp only [Option.some.injEq] at hv)) <;> (try split at hv) <;> cases hv <;>
            first
              | exact Or.inl rfl
              | exact Or.inr rfl
              | (rename_i hb; exact Or.inl (u2_code_bbox _ _ _ hb))
    | none =>
      rw [hv] at h
      simp only at h
      cases ha : u2_alone (Rs.idx args i) opts with
      | some o => rw [ha] at h; cases h
      | none =>
        rw [ha] at h
        simp only at h
        split_ifs at h
        cases hc : cluster (α := α) (Rs.idx args i) i args opts fmt with
        | error e' => rw [hc] at h; cases h; exact Or.inl (u2_code_cluster _ _ _ _ _ _ hc)
        | ok r =>
          rw [hc] at h
          obtain ⟨c, a, b, d⟩ := r
          cases c <;> cases h
  have all : ∀ (n : ℕ) (s : U2State α), u2_arguments args n s = .error e → e.1.code = 1 ∨ e.1.code = 3 := by
    intro n
    induction n with
    | zero => intro s h; exact fin s h
    | succ n ih =>
      intro s h
      unfold u2_arguments at h
      split_ifs at h
      · cases ha : u2_argument args s with
        | error e' => rw [ha] at h; cases h; exact one s ha
        | ok r =>
          rw [ha] at h
          obtain ⟨b, s'⟩ := r
          cases b
          · exact ih _ h
          · cases h
      · exact fin s h
  exact all _ _ h

end ProjModel.U2Arguments

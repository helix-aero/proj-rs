import ProjProofs.LemmasC
import ProjModel.Gen.bin.projsync

/-! # `projsync`: the messages and the options -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.auxLemma false

namespace ProjModel.U3Projsync

open LotC

variable {α : Type} [Num α]

/-! ## The streams -/

/-- What a stream holds after `more` is written: a closed stream takes nothing. -/
def u3_add (stream : Gen.outside.Sink) (more : Array Int) : Gen.outside.Sink := if stream.open' = true then { stream with bytes := stream.bytes ++ more } else stream

theorem u3_sync_add_add (s : Gen.outside.Sink) (a b : Array Int) : u3_add (u3_add s a) b = u3_add s (a ++ b) := by
  unfold u3_add
  by_cases h : s.open' = true
  · simp [h, Array.append_assoc]
  · simp [h]

theorem u3_sync_add_nil (s : Gen.outside.Sink) : u3_add s #[] = s := by
  unfold u3_add; split_ifs <;> simp

theorem u3_sync_print (s : Gen.outside.Sink) (t : String) : Gen.outside.Sink.print (α := α) s t = u3_add s (Rs.bytes t) := by
  unfold Gen.outside.Sink.print u3_add
  by_cases h : s.open' = true <;> simp [h, id_pure, id_run]

theorem u3_sync_write (s : Gen.outside.Sink) (b : Array Int) : (match Gen.outside.Sink.write_all (α := α) s b with
    | .ok t => t
    | .error _ => s) = u3_add s b := by
  unfold Gen.outside.Sink.write_all u3_add
  by_cases h : s.open' = true
  · simp [h]; rfl
  · simp [h]; rfl

theorem u3_sync_step {β : Type} (s : Gen.outside.Sink) (b : Array Int) (k : Gen.outside.Sink → β) : (match Gen.outside.Sink.write_all (α := α) s b with
    | .ok t => k t
    | .error _ => k s) = k (u3_add s b) := by
  rw [← u3_sync_write (α := α)]
  cases Gen.outside.Sink.write_all (α := α) s b <;> rfl

theorem u3_sync_pChar (c : Char) (l : List Char) : Rs.pChar c l = match l with | d :: _ => if d = c then some 1 else none | [] => none := by
  unfold Rs.pChar
  cases l with
  | nil => rfl
  | cons d r => unfold Rs.pFn; by_cases h : d = c <;> simp [h]

theorem u3_sync_strip_end (s : String) (c : Char) : Rs.stripSuffix s (Rs.pChar c) = if s.toList.getLast? = some c then some (String.ofList s.toList.dropLast) else none := by
  unfold Rs.stripSuffix
  have key : ∀ k, (Rs.pChar c (s.toList.drop k) == some (s.length - k)) = true ↔ k + 1 = s.toList.length ∧ s.toList.getLast? = some c := by
    intro k
    rw [u3_sync_pChar, ← String.length_toList]
    generalize s.toList = l
    constructor
    · intro h
      rw [beq_iff_eq] at h
      cases q : l.drop k with
      | nil => rw [q] at h; cases h
      | cons d r =>
        rw [q] at h
        dsimp only at h
        by_cases g : d = c
        · rw [ite_eq_left g] at h
          have h := Option.some.inj h
          have hl := congrArg List.length q
          rw [List.length_drop, List.length_cons] at hl
          have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hr g
          refine ⟨by omega, ?_⟩
          rw [← List.take_append_drop k l, q]; simp
        · rw [ite_eq_right g] at h; cases h
    · rintro ⟨h1, h2⟩
      have : l ≠ [] := by rintro rfl; cases h2
      have e : l = l.dropLast ++ [c] := by
        rw [List.getLast?_eq_getLast_of_ne_nil this] at h2
        rw [← Option.some.inj h2]; exact (List.dropLast_append_getLast this).symm
      have hk : k = l.dropLast.length := by rw [List.length_dropLast]; omega
      have : l.drop k = [c] := by rw [e, hk]; simp
      rw [this, ← h1]; simp
  by_cases h : s.toList.getLast? = some c
  · rw [ite_eq_left h]
    have hn : s.toList ≠ [] := by intro e; rw [e] at h; cases h
    have hp := List.length_pos_iff.mpr hn
    have : (List.range (s.length + 1)).find? (fun k => Rs.pChar c (s.toList.drop k) == some (s.length - k)) = some (s.toList.length - 1) := by
      rw [List.find?_range_eq_some]
      refine ⟨(key _).2 ⟨by omega, h⟩, by rw [List.mem_range, ← String.length_toList]; omega, ?_⟩
      intro j hj
      have := (key j).not.2 (fun e => by omega)
      simpa using this
    rw [this, Option.map_some, ← List.dropLast_eq_take]
  · rw [ite_eq_right h]
    have : (List.range (s.length + 1)).find? (fun k => Rs.pChar c (s.toList.drop k) == some (s.length - k)) = none := by
      rw [List.find?_eq_none]
      intro k _ e
      exact h ((key k).1 e).2
    rw [this]; rfl


/-- One line more on a stream. -/
def u3_line (stream : Gen.outside.Sink) (text : String) : Gen.outside.Sink := u3_add stream (Rs.bytes (text ++ "\n"))

/-- `say` and `warn` write the text and an end of line; a closed stream is no error. -/
theorem u3_say (text : String) (stream : Gen.outside.Sink) :
    Gen.bin.projsync.say (α := α) text stream = u3_line stream text ∧ Gen.bin.projsync.warn (α := α) text stream = u3_line stream text :=
  ⟨u3_sync_step (α := α) stream _ fun t => t, u3_sync_step (α := α) stream _ fun t => t⟩

/-- A wrong use prints the usage on the error stream, and the code is 1. -/
theorem u3_usage_error (err : Gen.outside.Sink) : Gen.bin.projsync.usage_error (α := α) err = (1, u3_add err (Rs.bytes (Gen.bin.projsync.USAGE (α := α)))) :=
  u3_sync_step (α := α) err _ fun t => ((1 : Int), t)

/-- The word at the place is taken and the place goes one further; with no word there, the usage and the code 1. -/
theorem u3_option_value (args : Array String) (index : Int) (err : Gen.outside.Sink) :
    Gen.bin.projsync.option_value (α := α) args index err = match args[index.toNat]? with
      | some text => .ok (text, index + 1, err)
      | none => .error (1, index, u3_add err (Rs.bytes (Gen.bin.projsync.USAGE (α := α)))) := by
  unfold Gen.bin.projsync.option_value
  dsimp only
  rw [u3_usage_error]
  unfold Rs.getO
  cases args[index.toNat]? <;> rfl

/-- One slash at the end is taken away, one only. -/
theorem u3_trim_trailing_slash (text : String) :
    Gen.bin.projsync.trim_trailing_slash (α := α) text = if text.toList.getLast? = some '/' then String.ofList text.toList.dropLast else text := by
  unfold Gen.bin.projsync.trim_trailing_slash
  rw [u3_sync_strip_end]
  split_ifs <;> rfl

theorem u3_sync_lines {β : Type} (g : β → String) (l : List β) (f : β → Gen.outside.Sink → Id (ForInStep Gen.outside.Sink)) (hf : ∀ x s, f x s = pure (.yield (u3_line s (g x)))) (s : Gen.outside.Sink) :
    Id.run (forIn l s f) = l.foldl (fun s x => u3_line s (g x)) s := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => rw [List.forIn_cons, hf, List.foldl_cons]; exact ih _

/-- A value no file has: the value and the option, then each known value on its line, in order; the code is 1. -/
theorem u3_unknown_value (option value : String) (known : Array String) (err : Gen.outside.Sink) :
    Gen.bin.projsync.unknown_value (α := α) option value known err =
      (1, (("Warning: '" ++ value ++ "' is a unknown value for " ++ option ++ ".") :: "Known values are:" :: known.toList.map ("  " ++ ·)).foldl u3_line err) := by
  unfold Gen.bin.projsync.unknown_value
  simp only [(u3_say _ _).2]
  rw [← Array.forIn_toList, List.foldl_cons, List.foldl_cons, List.foldl_map]
  exact congrArg (fun s => ((1 : Int), s)) (u3_sync_lines _ _ _ (fun _ _ => rfl) _)

/-! ## `--bbox` -/

/-- The first part that is no number. -/
def u3_bad (parts : List String) : Option String := parts.find? fun part => (Rs.parseF (α := α) (Rs.trim part)).toOption.isNone

/-- Why a text is no number. -/
def u3_reason (part : String) : String := if Rs.trim part = "" then "cannot parse float from empty string" else "invalid float literal"

theorem u3_parse_bbox (text : String) (err : Gen.outside.Sink) :
    Gen.bin.projsync.parse_bbox (α := α) text err =
      let parts := (Rs.split text (Rs.pChar ',')).toList
      let refused := fun message => .error (1, u3_add (u3_line err message) (Rs.bytes (Gen.bin.projsync.USAGE (α := α))))
      if parts.length = 4 then match parts.mapM (fun part => (Rs.parseF (α := α) (Rs.trim part)).toOption) with
        | some [west, south, east, north] => .ok (Gen.projsync.Bbox.new west south east north, err)
        | _ => refused ("Invalid value for option --bbox: " ++ text ++ ", " ++ u3_reason (((u3_bad (α := α) parts)).getD ""))
      else refused ("Incorrect number of values for option --bbox: " ++ text) := by
  unfold Gen.bin.projsync.parse_bbox
  simp only [(u3_say _ _).2, u3_usage_error]
  generalize Rs.split text (Rs.pChar ',') = parts
  obtain ⟨parts⟩ := parts
  by_cases c : parts.length = 4
  · rw [ite_eq_left (show (Array.toList ⟨parts⟩).length = 4 from c)]
    refine (ite_eq_right (not_not.mpr (by show (parts.length : Int) = 4; exact_mod_cast c))).trans ?_
    match parts, c with
    | [a, b, c, d], _ =>
      rw [show Rs.imin (Int.ofNat (Array.replicate (Int.toNat 4) (0.0 : α)).size) (Int.ofNat (Array.mk [a, b, c, d]).size) = 4 from rfl, range4, ← Array.forIn_toList]
      simp only [List.forIn_cons, List.forIn_nil]
      rw [show Rs.idx (Array.mk [a, b, c, d]) 0 = a from rfl, show Rs.idx (Array.mk [a, b, c, d]) 1 = b from rfl, show Rs.idx (Array.mk [a, b, c, d]) 2 = c from rfl, show Rs.idx (Array.mk [a, b, c, d]) 3 = d from rfl]
      have re : ∀ part, (if (Rs.trim part).isEmpty = true then "cannot parse float from empty string" else "invalid float literal") = u3_reason part := by
        intro part; unfold u3_reason; simp only [String.isEmpty_iff]
      simp only [re]
      unfold u3_bad
      cases ha : Rs.parseF (α := α) (Rs.trim a) with
      | error e => simp [ha, List.mapM_cons, Except.toOption]; rfl
      | ok w =>
        cases hb : Rs.parseF (α := α) (Rs.trim b) with
        | error e => simp [ha, hb, List.mapM_cons, Except.toOption]; rfl
        | ok x =>
          cases hc : Rs.parseF (α := α) (Rs.trim c) with
          | error e => simp [ha, hb, hc, List.mapM_cons, Except.toOption]; rfl
          | ok y =>
            cases hd : Rs.parseF (α := α) (Rs.trim d) with
            | error e => simp [ha, hb, hc, hd, List.mapM_cons, Except.toOption]; rfl
            | ok z => simp [ha, hb, hc, hd, List.mapM_cons, Except.toOption]; rfl
  · rw [ite_eq_right (show ¬(Array.toList ⟨parts⟩).length = 4 from c)]
    exact (ite_eq_left (by show ¬(parts.length : Int) = 4; exact_mod_cast c)).trans rfl

theorem u3_sync_box {text : String} {err e : Gen.outside.Sink} {box : Gen.projsync.Bbox α} (h : Gen.bin.projsync.parse_bbox (α := α) text err = .ok (box, e)) : e = err := by
  rw [u3_parse_bbox] at h
  dsimp only at h
  split_ifs at h
  split at h
  · cases h; rfl
  · cases h

/-! ## The options -/

theorem u3_sync_word {β : Type} (word : String) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 e : β) : (match word with
      | "--endpoint" => b0
      | "--user-writable-directory" => b1
      | "--user-directory" => b2
      | "--system-directory" => b3
      | "--target-dir" => b4
      | "--local-geojson-file" => b5
      | "--list-files" => b6
      | "--source-id" => b7
      | "--area-of-use" => b8
      | "--file" => b9
      | "--bbox" => b10
      | "--spatial-test" => b11
      | "--dry-run" => b12
      | "--exclude-world-coverage" => b13
      | "--all" => b14
      | "--no-version-filtering" => b15
      | "-q" => b16
      | "--quiet" => b17
      | "--verbose" => b18
      | "--version" => b19
      | "--help" => b20
      | _ => e) =
    if word = "--endpoint" then b0 else if word = "--user-writable-directory" then b1 else if word = "--user-directory" then b2 else if word = "--system-directory" then b3 else if word = "--target-dir" then b4 else if word = "--local-geojson-file" then b5 else if word = "--list-files" then b6 else if word = "--source-id" then b7 else if word = "--area-of-use" then b8 else if word = "--file" then b9 else if word = "--bbox" then b10 else if word = "--spatial-test" then b11 else if word = "--dry-run" then b12 else if word = "--exclude-world-coverage" then b13 else if word = "--all" then b14 else if word = "--no-version-filtering" then b15 else if word = "-q" then b16 else if word = "--quiet" then b17 else if word = "--verbose" then b18 else if word = "--version" then b19 else if word = "--help" then b20 else e := by
  by_cases c0 : word = "--endpoint"
  · subst c0; rfl
  by_cases c1 : word = "--user-writable-directory"
  · subst c1; rfl
  by_cases c2 : word = "--user-directory"
  · subst c2; rfl
  by_cases c3 : word = "--system-directory"
  · subst c3; rfl
  by_cases c4 : word = "--target-dir"
  · subst c4; rfl
  by_cases c5 : word = "--local-geojson-file"
  · subst c5; rfl
  by_cases c6 : word = "--list-files"
  · subst c6; rfl
  by_cases c7 : word = "--source-id"
  · subst c7; rfl
  by_cases c8 : word = "--area-of-use"
  · subst c8; rfl
  by_cases c9 : word = "--file"
  · subst c9; rfl
  by_cases c10 : word = "--bbox"
  · subst c10; rfl
  by_cases c11 : word = "--spatial-test"
  · subst c11; rfl
  by_cases c12 : word = "--dry-run"
  · subst c12; rfl
  by_cases c13 : word = "--exclude-world-coverage"
  · subst c13; rfl
  by_cases c14 : word = "--all"
  · subst c14; rfl
  by_cases c15 : word = "--no-version-filtering"
  · subst c15; rfl
  by_cases c16 : word = "-q"
  · subst c16; rfl
  by_cases c17 : word = "--quiet"
  · subst c17; rfl
  by_cases c18 : word = "--verbose"
  · subst c18; rfl
  by_cases c19 : word = "--version"
  · subst c19; rfl
  by_cases c20 : word = "--help"
  · subst c20; rfl
  rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_right c7, ite_eq_right c8, ite_eq_right c9, ite_eq_right c10, ite_eq_right c11, ite_eq_right c12, ite_eq_right c13, ite_eq_right c14, ite_eq_right c15, ite_eq_right c16, ite_eq_right c17, ite_eq_right c18, ite_eq_right c19, ite_eq_right c20]
  delta u3_sync_word.match_1
  dsimp only
  rw [dite_eq_right c0, dite_eq_right c1, dite_eq_right c2, dite_eq_right c3, dite_eq_right c4, dite_eq_right c5, dite_eq_right c6, dite_eq_right c7, dite_eq_right c8, dite_eq_right c9, dite_eq_right c10, dite_eq_right c11, dite_eq_right c12, dite_eq_right c13, dite_eq_right c14, dite_eq_right c15, dite_eq_right c16, dite_eq_right c17, dite_eq_right c18, dite_eq_right c19, dite_eq_right c20]

/-- What the words read so far ask for: the options, and the box of the last `--bbox`. -/
abbrev U3Asked (α : Type) := Gen.bin.projsync.Options α × Option (Gen.projsync.Bbox α)

/-- A refused command: the code and the two streams. -/
abbrev U3Stop := Int × Gen.outside.Sink × Gen.outside.Sink

/-- An option that takes the next word; with no next word, the usage and the code 1. -/
def u3_ask (out err : Gen.outside.Sink) (next : Option String) (k : String → U3Asked α) : Except U3Stop (U3Asked α × Bool) := match next with
  | some text => .ok (k text, true)
  | none => .error (1, out, u3_add err (Rs.bytes (Gen.bin.projsync.USAGE (α := α))))

/-- What one word does, `next` being the one after it; the answer tells whether `next` is taken. -/
def u3_word (out err : Gen.outside.Sink) (s : U3Asked α) (word : String) (next : Option String) : Except U3Stop (U3Asked α × Bool) :=
  let usage := Rs.bytes (Gen.bin.projsync.USAGE (α := α))
  let set := fun options => .ok ((options, s.2), false)
  if word = "--endpoint" then u3_ask out err next fun text => ({ s.1 with endpoint := some text }, s.2)
  else if word = "--user-writable-directory" then .ok (s, false)
  else if word = "--user-directory" then .ok (s, false)
  else if word = "--system-directory" then set { s.1 with target_dir := Gen.root.system_data_directory (α := α) }
  else if word = "--target-dir" then u3_ask out err next fun text => ({ s.1 with target_dir := some text }, s.2)
  else if word = "--local-geojson-file" then u3_ask out err next fun text => ({ s.1 with local_index := some text }, s.2)
  else if word = "--list-files" then set { s.1 with list_files := true }
  else if word = "--source-id" then u3_ask out err next fun text => ({ s.1 with query := { s.1.query with source_id := text } }, s.2)
  else if word = "--area-of-use" then u3_ask out err next fun text => ({ s.1 with query := { s.1.query with area_of_use := text } }, s.2)
  else if word = "--file" then u3_ask out err next fun text => ({ s.1 with query := { s.1.query with file := text } }, s.2)
  else if word = "--bbox" then match next with
    | none => .error (1, out, u3_add err usage)
    | some text => match Gen.bin.projsync.parse_bbox (α := α) text err with
      | .error (code, err) => .error (code, out, err)
      | .ok (box, _) => .ok ((s.1, some box), true)
  else if word = "--spatial-test" then match next with
    | none => .error (1, out, u3_add err usage)
    | some text =>
      if Rs.lower text = "contains" then .ok (({ s.1 with query := { s.1.query with spatial_test := .Contains } }, s.2), true)
      else if Rs.lower text = "intersects" then .ok (({ s.1 with query := { s.1.query with spatial_test := .Intersects } }, s.2), true)
      else .error (1, out, u3_add (u3_line err ("Unrecognized value for option --spatial-test: " ++ text)) usage)
  else if word = "--dry-run" then set { s.1 with dry_run := true }
  else if word = "--exclude-world-coverage" then set { s.1 with query := { s.1.query with world_coverage := .Exclude } }
  else if word = "--all" then set { s.1 with query := { s.1.query with all := true } }
  else if word = "--no-version-filtering" then set { s.1 with query := { s.1.query with version_filtering := .Ignore } }
  else if word = "-q" then set { s.1 with chatter := .Quiet }
  else if word = "--quiet" then set { s.1 with chatter := .Quiet }
  else if word = "--verbose" then set { s.1 with verbose := true }
  else if word = "--version" then .error (0, u3_line out ("projsync " ++ (Rs.World.builtWith "CARGO_PKG_VERSION").getD "" ++ " (Rust port of PROJ 9.9.1)"), err)
  else if word = "--help" then .error (0, u3_add out usage, err)
  else .error (1, out, u3_add err usage)

/-- The words, read from the first to the last; the first refusal ends the reading. -/
def u3_words (out err : Gen.outside.Sink) : List String → U3Asked α → Except U3Stop (U3Asked α)
  | [], s => .ok s
  | word :: rest, s => match u3_word out err s word rest.head? with
    | .error stop => .error stop
    | .ok (s, false) => u3_words out err rest s
    | .ok (s, true) => u3_words out err rest.tail s
termination_by words => words.length
decreasing_by all_goals simp

theorem u3_sync_else {β : Type} {p : Prop} [Decidable p] {a b c : β} (h1 : a ≠ c) (h2 : b ≠ c) : (if p then a else b) ≠ c := by split_ifs <;> assumption

theorem u3_sync_both {β γ : Type} (g : β → γ) {p : Prop} [Decidable p] {a b : γ} {c d : β} (h1 : a = g c) (h2 : b = g d) : (if p then a else b) = g (if p then c else d) := by split_ifs <;> assumption

theorem u3_sync_taken (out err : Gen.outside.Sink) (s t : U3Asked α) (word : String) : u3_word out err s word none ≠ .ok (t, true) := by
  unfold u3_word u3_ask
  dsimp only
  repeat' (first | refine u3_sync_else ?_ ?_ | (intro h; cases h))

def u3_sync_state (out err : Gen.outside.Sink) (s : U3Asked α) (index : Int) : Gen.outside.Sink × Gen.outside.Sink × Gen.bin.projsync.Options α × Option (Gen.projsync.Bbox α) × Int := (out, err, s.1, s.2, index)

def u3_sync_next (out err : Gen.outside.Sink) (k : ℕ) (r : Except U3Stop (U3Asked α × Bool)) : Except U3Stop (ForInStep (Gen.outside.Sink × Gen.outside.Sink × Gen.bin.projsync.Options α × Option (Gen.projsync.Bbox α) × Int)) := match r with
  | .error stop => .error stop
  | .ok (said, taken) => .ok (.yield (u3_sync_state out err said (if taken = true then (k : Int) + 1 + 1 else k + 1)))

theorem u3_sync_loop (out err : Gen.outside.Sink) (args : List String)
    (f : ℕ → Gen.outside.Sink × Gen.outside.Sink × Gen.bin.projsync.Options α × Option (Gen.projsync.Bbox α) × Int → Except U3Stop (ForInStep (Gen.outside.Sink × Gen.outside.Sink × Gen.bin.projsync.Options α × Option (Gen.projsync.Bbox α) × Int)))
    (hend : ∀ x s, f x (u3_sync_state out err s args.length) = .ok (.done (u3_sync_state out err s args.length)))
    (hstep : ∀ x s (k : ℕ) word rest, args.drop k = word :: rest → f x (u3_sync_state out err s k) = u3_sync_next out err k (u3_word out err s word rest.head?))
    (l : List ℕ) (k : ℕ) (hk : k ≤ args.length) (few : args.length - k < l.length) (s : U3Asked α) :
    ∃ j, forIn l (u3_sync_state out err s k) f = (u3_words out err (args.drop k) s).map fun s => u3_sync_state out err s j := by
  induction l generalizing k s with
  | nil => simp at few
  | cons n l ih =>
    rw [List.forIn_cons]
    cases q : args.drop k with
    | nil =>
      have hk' : k = args.length := by have := congrArg List.length q; rw [List.length_drop, List.length_nil] at this; omega
      subst hk'
      rw [hend, u3_words]
      exact ⟨args.length, rfl⟩
    | cons word rest =>
      have len := congrArg List.length q
      rw [List.length_drop, List.length_cons] at len
      simp only [List.length_cons] at few
      rw [hstep n s k word rest q, u3_words]
      cases w : u3_word out err s word rest.head? with
      | error message => exact ⟨0, rfl⟩
      | ok p =>
        obtain ⟨said, taken⟩ := p
        have d1 : args.drop (k + 1) = rest := by rw [← List.drop_drop, q]; rfl
        cases taken with
        | false =>
          obtain ⟨j, h⟩ := ih (k + 1) (by omega) (by omega) said
          rw [d1] at h
          exact ⟨j, h⟩
        | true =>
          cases rest with
          | nil => exact absurd w (u3_sync_taken _ _ _ _ _)
          | cons a rest =>
            simp only [List.length_cons] at len
            obtain ⟨j, h⟩ := ih (k + 1 + 1) (by omega) (by omega) said
            rw [← List.drop_drop, d1] at h
            exact ⟨j, h⟩

theorem u3_sync_bind {ε σ τ : Type} {x : Except ε σ} {k : σ → Except ε τ} {r : Except ε τ} {w : Int → Except ε σ} (h : ∃ j, x = w j) (hk : ∀ j, (w j >>= k) = r) : (x >>= k) = r := by
  obtain ⟨j, rfl⟩ := h; exact hk j

/-- The options before any word. -/
def u3_plain : Gen.bin.projsync.Options α := { endpoint := none, target_dir := none, local_index := none, list_files := false, dry_run := false, chatter := .Normal, verbose := false, query := { source_id := "", area_of_use := "", file := "", bbox := none, all := false, spatial_test := .Intersects, world_coverage := .Include, version_filtering := .Apply } }

/-- The words are read one after the other; then the box goes into the query, and a command that asks for no file is refused. -/
theorem u3_parse (args : Array String) (few : args.size < Rs.loopFuel) (out err : Gen.outside.Sink) :
    Gen.bin.projsync.parse (α := α) args out err = match u3_words out err args.toList (u3_plain, none) with
      | .error stop => .error stop
      | .ok (options, box) =>
        if options.list_files = false ∧ options.query.file = "" ∧ options.query.source_id = "" ∧ options.query.area_of_use = "" ∧ box.isNone ∧ options.query.all = false then
          .error (1, out, u3_add (u3_line err "At least one of --list-files, --file, --source-id, --area-of-use, --bbox or --all must be specified.\n") (Rs.bytes (Gen.bin.projsync.USAGE (α := α))))
        else .ok ({ options with query := { options.query with bbox := box } }, out, err) := by
  unfold Gen.bin.projsync.parse
  extract_lets o0 e0 opt0 box0 i0 t1 t2 t3
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine u3_sync_bind (w := fun j => (u3_words out err args.toList (u3_plain, none)).map fun s => u3_sync_state out err s j)
    (u3_sync_loop out err args.toList _ ?_ ?_ (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step) 0 (by omega) (by simpa [Std.Legacy.Range.size] using few) (u3_plain, none)) ?_
  · intro x s
    exact ite_eq_left (by simp [u3_sync_state])
  · intro x s k word rest h
    have len := congrArg List.length h
    rw [List.length_drop, List.length_cons] at len
    have hk : k < args.size := by rw [← Array.length_toList]; omega
    have hw : Rs.idx args (k : Int) = word := by
      rw [idx_eq _ _ (by simpa using hk)]
      have : args.toList[k]? = some word := by rw [← List.head?_drop, h]; rfl
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem hk] at this
      simpa using this
    have hn : args[((k : Int) + 1).toNat]? = rest.head? := by
      have : ((k : Int) + 1).toNat = k + 1 := by omega
      rw [this, ← Array.getElem?_toList, ← List.head?_drop, ← List.drop_drop, h]; rfl
    refine (ite_eq_right (not_not.mpr (by show (k : Int) < (args.size : Int); omega))).trans ?_
    obtain ⟨options, box⟩ := s
    dsimp only [u3_sync_state]
    rw [hw, u3_option_value, hn]
    refine (u3_sync_word _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    unfold u3_word
    generalize rest.head? = next
    dsimp only
    repeat' (first | refine u3_sync_both (u3_sync_next out err k) ?_ ?_ | rfl | (cases next <;> rfl))
    · cases next with
      | none => rfl
      | some text =>
        dsimp only [Except.mapError, bind, Except.bind]
        cases q : Gen.bin.projsync.parse_bbox (α := α) text err with
        | error e => rfl
        | ok b =>
          obtain ⟨b, e⟩ := b
          cases u3_sync_box q
          rfl
    · cases next with
      | none => rfl
      | some text =>
        dsimp only [Except.mapError, bind, Except.bind]
        rw [(u3_say _ _).2, u3_usage_error]
        generalize Rs.lower text = low
        by_cases l1 : low = "contains"
        · subst l1; rfl
        by_cases l2 : low = "intersects"
        · subst l2; rfl
        rw [ite_eq_right l1, ite_eq_right l2]
        split
        · next e => exact absurd rfl l1
        · next e => exact absurd rfl l2
        · rfl
    · rw [(u3_say _ _).1]; rfl
    · exact u3_sync_step (α := α) out _ fun t => (Except.error ((0 : Int), t, err) : Except U3Stop (ForInStep (Gen.outside.Sink × Gen.outside.Sink × Gen.bin.projsync.Options α × Option (Gen.projsync.Bbox α) × Int)))
    · rw [u3_usage_error]; rfl
  · intro j
    generalize u3_words (α := α) out err args.toList (u3_plain, none) = r
    cases r with
    | error stop => rfl
    | ok s =>
      obtain ⟨options, box⟩ := s
      dsimp only [Except.map, bind, Except.bind, u3_sync_state]
      have e : (¬(options.list_files || !options.query.file.isEmpty || !options.query.source_id.isEmpty || !options.query.area_of_use.isEmpty || box.isSome || options.query.all) = true) ↔
          (options.list_files = false ∧ options.query.file = "" ∧ options.query.source_id = "" ∧ options.query.area_of_use = "" ∧ box.isNone ∧ options.query.all = false) := by
        simp [and_assoc]
      by_cases c : options.list_files = false ∧ options.query.file = "" ∧ options.query.source_id = "" ∧ options.query.area_of_use = "" ∧ box.isNone ∧ options.query.all = false
      · rw [ite_eq_left c]
        refine (ite_eq_left (e.2 c)).trans ?_
        rw [(u3_say _ _).2, u3_usage_error]; rfl
      · rw [ite_eq_right c]
        exact (ite_eq_right (fun g => c (e.1 g))).trans rfl

/-! ## The command -/

/-- The words after the name of the program are read; a refused command stops there with its code, else the options are run. -/
theorem u3_run_with (argv : Array String) (out err : Gen.outside.Sink) :
    Gen.bin.projsync.run_with (α := α) argv out err = match Gen.bin.projsync.parse (α := α) (argv.extract 1 argv.size) out err with
      | .error stop => stop
      | .ok (options, out, err) => Gen.bin.projsync.run (α := α) options out err := by
  unfold Gen.bin.projsync.run_with
  have a : Rs.slice argv (1 : Int) (Int.ofNat argv.size) = argv.extract 1 argv.size := by unfold Rs.slice; simp
  rw [a]
  dsimp only
  generalize Gen.bin.projsync.parse (α := α) (argv.extract 1 argv.size) out err = r
  cases r with
  | error stop => rfl
  | ok r =>
    dsimp only [Except.map, Except.mapError]
    generalize Gen.bin.projsync.run (α := α) r.1 r.2.1 r.2.2 = s
    rfl

/-- `projsync` alone: the arguments of the process. -/
theorem u3_main (out err : Gen.outside.Sink) : Gen.bin.projsync.main (α := α) out err = Gen.bin.projsync.run_with (α := α) Rs.World.arguments out err := by
  unfold Gen.bin.projsync.main
  have ar : Gen.outside.arguments (α := α) = Rs.World.arguments := rfl
  dsimp only
  rw [ar]
  generalize Gen.bin.projsync.run_with (α := α) Rs.World.arguments out err = r
  rfl

end ProjModel.U3Projsync

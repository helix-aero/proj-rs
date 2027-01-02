import ProjProofs.LemmasC
import ProjModel.Gen.bin.gie

/-! # `gie`: the command -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ProjModel.U3GieRun

open LotC

variable {α : Type} [Num α]

/-! ## The streams -/

/-- What a stream holds after `more` is written: a closed stream takes nothing. -/
def u3_add (stream : Gen.outside.Sink) (more : Array Int) : Gen.outside.Sink := if stream.open' = true then { stream with bytes := stream.bytes ++ more } else stream

theorem u3_test_print (s : Gen.outside.Sink) (t : String) : Gen.outside.Sink.print (α := α) s t = u3_add s (Rs.bytes t) := by
  unfold Gen.outside.Sink.print u3_add
  by_cases h : s.open' = true <;> simp [h, id_pure, id_run]

theorem u3_test_write (s : Gen.outside.Sink) (b : Array Int) : (match Gen.outside.Sink.write_all (α := α) s b with
    | .ok t => t
    | .error _ => s) = u3_add s b := by
  unfold Gen.outside.Sink.write_all u3_add
  by_cases h : s.open' = true
  · simp [h]; rfl
  · simp [h]; rfl


/-! ## The command -/

/-- How much is told: -1 when quiet, else one more than the count of `-v`, no higher than the greatest `i64`. -/
def u3_verbosity (options : Gen.bin.gie.Options) : Int :=
  if options.quiet = true then -1 else max (-2 ^ 63) (min (2 ^ 63 - 1) ((if -2 ^ 63 ≤ options.verbose ∧ options.verbose ≤ 2 ^ 63 - 1 then options.verbose else 2 ^ 63 - 1) + 1))

/-- With a count that is not negative, only `-q` gives -1. -/
theorem u3_quiet (options : Gen.bin.gie.Options) (h : 0 ≤ options.verbose) : u3_verbosity options = -1 ↔ options.quiet = true := by
  unfold u3_verbosity
  split_ifs with a b
  · simp [a]
  · simp only [a]; constructor
    · intro e; omega
    · intro e; cases e
  · simp only [a]; constructor
    · intro e; omega
    · intro e; cases e

/-- The message for a file that cannot be read. -/
def u3_missing (file : String) : String := "-------------------------------------------------------------------------------\nCannot open specified input file '" ++ file ++ "' - bye!\n"

/-- The tests that fail in one file. -/
def u3_failed (file : String) : Int := match Gen.outside.read_to_string (α := α) file with
  | .ok text => (Gen.gie.run_text (α := α) text (Gen.gie.config_from_env (α := α))).counts.failed
  | .error _ => 0

/-- The code of a run in which `n` tests fail: `n`, and 255 when a byte does not hold it. -/
def u3_code (n : Int) : Int := if 0 ≤ n ∧ n ≤ 2 ^ 8 - 1 then n else 2 ^ 8 - 1

/-- The code is the one of a success only when no test fails. -/
theorem u3_code_zero (n : Int) : u3_code n = 0 ↔ n = 0 := by
  unfold u3_code; split <;> omega

/-- What is done with the files: a first look at each one before any test, then the tests of each one, in order. The code is the count of the tests that fail, 255 at most. -/
def u3_test (files : List String) (out err : Gen.outside.Sink) : Int × Gen.outside.Sink × Gen.outside.Sink :=
  match files.find? fun file => (Gen.outside.File.open' (α := α) file).toOption.isNone with
  | some file => (1, out, u3_add err (Rs.bytes (u3_missing file)))
  | none => match files.find? fun file => (Gen.outside.read_to_string (α := α) file).toOption.isNone with
    | some file => (1, out, u3_add err (Rs.bytes (u3_missing file)))
    | none => (u3_code (files.map (u3_failed (α := α))).sum, out, err)

theorem u3_test_missing (file : String) : Rs.trimEnd (Gen.bin.gie.delim (α := α)) ++ "\nCannot open specified input file '" ++ file ++ "' - bye!\n" = u3_missing file := by
  have e : Rs.trimEnd (Gen.bin.gie.delim (α := α)) ++ "\nCannot open specified input file '" = "-------------------------------------------------------------------------------\nCannot open specified input file '" := by unfold Gen.bin.gie.delim; decide +kernel
  rw [e]; rfl

theorem u3_test_bind {σ τ : Type} {x : Id σ} {k : σ → Id τ} {Q : σ → Prop} {r : τ} (h : Q (Id.run x)) (hk : ∀ s, Q s → Id.run (k s) = r) : Id.run (x >>= k) = r := hk _ h

/-- The first look at the files. -/
theorem u3_test_look (out err : Gen.outside.Sink) (l : List String) (f : String → Option (Int × Gen.outside.Sink × Gen.outside.Sink) × Gen.outside.Sink → Id (ForInStep (Option (Int × Gen.outside.Sink × Gen.outside.Sink) × Gen.outside.Sink)))
    (hf : ∀ file, f file (none, err) = if (Gen.outside.File.open' (α := α) file).toOption.isNone = true then pure (.done (some (1, out, u3_add err (Rs.bytes (u3_missing file))), u3_add err (Rs.bytes (u3_missing file)))) else pure (.yield (none, err))) :
    Id.run (forIn l (none, err) f) = match l.find? fun file => (Gen.outside.File.open' (α := α) file).toOption.isNone with
      | some file => (some (1, out, u3_add err (Rs.bytes (u3_missing file))), u3_add err (Rs.bytes (u3_missing file)))
      | none => (none, err) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, hf, List.find?_cons]
    by_cases c : (Gen.outside.File.open' (α := α) a).toOption.isNone = true
    · rw [ite_eq_left c, c]; rfl
    · rw [ite_eq_right c, Bool.eq_false_iff.2 c]; exact ih

/-- What the loop of the tests ends with: the first file that cannot be read, else the count of the tests that fail. -/
def u3_tested (out err : Gen.outside.Sink) (l : List String) (g : Gen.gie.Counts) (r : Option (Int × Gen.outside.Sink × Gen.outside.Sink) × Gen.outside.Sink × Gen.outside.Sink × Gen.gie.Counts) : Prop :=
  match l.find? fun file => (Gen.outside.read_to_string (α := α) file).toOption.isNone with
    | some file => ∃ e, r = (some (1, out, u3_add err (Rs.bytes (u3_missing file))), e)
    | none => ∃ o' g', r = (none, err, o', g') ∧ g'.failed = g.failed + (l.map (u3_failed (α := α))).sum

/-- The tests: what is written is not in the answer, the count of the tests that fail is. -/
theorem u3_test_tests (out err : Gen.outside.Sink) (l : List String) (f : String → Option (Int × Gen.outside.Sink × Gen.outside.Sink) × Gen.outside.Sink × Gen.outside.Sink × Gen.gie.Counts → Id (ForInStep (Option (Int × Gen.outside.Sink × Gen.outside.Sink) × Gen.outside.Sink × Gen.outside.Sink × Gen.gie.Counts)))
    (hbad : ∀ file o g, (Gen.outside.read_to_string (α := α) file).toOption.isNone = true → ∃ e, f file (none, err, o, g) = pure (.done (some (1, out, u3_add err (Rs.bytes (u3_missing file))), e)))
    (hgood : ∀ file o g, (Gen.outside.read_to_string (α := α) file).toOption.isNone = false → ∃ o' g', f file (none, err, o, g) = pure (.yield (none, err, o', g')) ∧ g'.failed = g.failed + u3_failed (α := α) file)
    (o : Gen.outside.Sink) (g : Gen.gie.Counts) : u3_tested (α := α) out err l g (Id.run (forIn l (none, err, o, g) f)) := by
  unfold u3_tested
  induction l generalizing o g with
  | nil => exact ⟨o, g, rfl, by simp⟩
  | cons a l ih =>
    rw [List.find?_cons]
    simp only [List.forIn_cons]
    by_cases c : (Gen.outside.read_to_string (α := α) a).toOption.isNone = true
    · obtain ⟨e, he⟩ := hbad a o g c
      rw [c, he]
      exact ⟨e, rfl⟩
    · obtain ⟨o', g', he, hg⟩ := hgood a o g (Bool.eq_false_iff.2 c)
      rw [Bool.eq_false_iff.2 c, he]
      have := ih o' g'
      dsimp only
      cases q : l.find? fun file => (Gen.outside.read_to_string (α := α) file).toOption.isNone with
      | some file => rw [q] at this; exact this
      | none =>
        rw [q] at this
        obtain ⟨o2, g2, h1, h2⟩ := this
        exact ⟨o2, g2, h1, by rw [h2, hg, List.map_cons, List.sum_cons, add_assoc]⟩

/-- The code and the streams of `gie`. -/
theorem u3_run_with (args : Array String) (out err : Gen.outside.Sink) :
    Gen.bin.gie.run_with (α := α) args out err =
      let program := ((args[0]?).bind Rs.fileName).getD "gie"
      let usage := Rs.bytes (Gen.bin.gie.usage (α := α) program)
      if args.size = 1 then (0, u3_add out usage, err)
      else match Gen.bin.gie.parse (α := α) (args.extract 1 args.size) with
        | .error message => (1, out, u3_add err (Rs.bytes (message ++ "\n")))
        | .ok options =>
          if options.help = true then (0, u3_add out usage, err)
          else if options.version = true then (0, u3_add out (Rs.bytes (program ++ ": Rel. 9.9.1, December 15th, 2026\n")), err)
          else match options.output.filter fun path => (Gen.outside.File.create (α := α) path).toOption.isNone with
            | some path => (1, out, u3_add err (Rs.bytes (program ++ ": Cannot open '" ++ path ++ "' for output\n")))
            | none =>
              if options.list = true then (0, out, err)
              else if options.files = #[] then (if u3_verbosity options = -1 then 255 else 0, out, err)
              else u3_test (α := α) options.files.toList out err := by
  unfold Gen.bin.gie.run_with
  have e0 : (Option.map (fun (name : String) => name) ((Rs.getO args 0).bind (fun (argv0 : String) => Rs.fileName argv0))).getD ((fun (_ : Unit) => "gie") ()) = ((args[0]?).bind Rs.fileName).getD "gie" := by
    unfold Rs.getO; show (Option.map id _).getD _ = _; rw [Option.map_id]; rfl
  have e1 : Rs.slice args (1 : Int) (Int.ofNat args.size) = args.extract 1 args.size := by unfold Rs.slice; simp
  rw [e0, e1]
  extract_lets o0 e0 program t2 o1 opt0 t9 o9 t10 config grand0 t23 o10 jp usage
  have h1 : o1 = u3_add out usage := u3_test_print _ _
  have h9 : o9 = u3_add out (Rs.bytes (program ++ ": Rel. 9.9.1, December 15th, 2026\n")) := by
    refine (u3_test_print _ _).trans ?_
    rw [String.append_assoc, String.append_assoc]; 
    have : ": " ++ (Gen.bin.gie.RELEASE (α := α) ++ "\n") = ": Rel. 9.9.1, December 15th, 2026\n" := by unfold Gen.bin.gie.RELEASE; decide +kernel
    rw [this]
  clear_value program o9 usage
  have hj : ∀ options, Id.run (jp () err options) =
      if options.help = true then (0, u3_add out usage, err)
      else if options.version = true then (0, u3_add out (Rs.bytes (program ++ ": Rel. 9.9.1, December 15th, 2026\n")), err)
      else match options.output.filter fun path => (Gen.outside.File.create (α := α) path).toOption.isNone with
        | some path => (1, out, u3_add err (Rs.bytes (program ++ ": Cannot open '" ++ path ++ "' for output\n")))
        | none =>
          if options.list = true then (0, out, err)
          else if options.files = #[] then (if u3_verbosity options = -1 then 255 else 0, out, err)
          else u3_test (α := α) options.files.toList out err := by
    intro options
    dsimp -zeta only [jp]
    clear jp
    by_cases c1 : options.help = true
    · rw [ite_eq_left c1, ite_eq_left c1, ← h1]; rfl
    rw [ite_eq_right c1, ite_eq_right c1]
    by_cases c2 : options.version = true
    · rw [ite_eq_left c2, ite_eq_left c2, ← h9]; rfl
    rw [ite_eq_right c2, ite_eq_right c2]
    extract_lets verbosity jpo
    have hv : verbosity = u3_verbosity options := by
      show (if _ then _ else _) = _
      unfold u3_verbosity
      by_cases a : options.quiet = true
      · rw [ite_eq_left a, ite_eq_left a]
      · rw [ite_eq_right a, ite_eq_right a]
        by_cases b : -2 ^ 63 ≤ options.verbose ∧ options.verbose ≤ 2 ^ 63 - 1
        · rw [ite_eq_left b, ite_eq_left b]; rfl
        · rw [ite_eq_right b, ite_eq_right b]; rfl
    clear_value verbosity
    subst hv
    have hk : ∀ o, Id.run (jpo () err o) =
        if options.list = true then (0, out, err)
        else if options.files = #[] then (if u3_verbosity options = -1 then 255 else 0, out, err)
        else u3_test (α := α) options.files.toList out err := by
      intro o
      dsimp -zeta only [jpo]
      clear jpo
      by_cases c3 : options.list = true
      · rw [ite_eq_left c3, ite_eq_left c3]; rfl
      rw [ite_eq_right c3, ite_eq_right c3]
      by_cases c4 : options.files = #[]
      · rw [ite_eq_left c4]
        refine (congrArg Id.run (ite_eq_left (Array.isEmpty_iff.2 c4))).trans ?_
        by_cases c5 : u3_verbosity options = -1
        · rw [ite_eq_left c5, ite_eq_left c5]; rfl
        · rw [ite_eq_right c5, ite_eq_right c5]
          dsimp only
          cases Gen.outside.Sink.write_all (α := α) o (Rs.bytes "Nothing to do\n") <;> rfl
      rw [ite_eq_right c4]
      refine (congrArg Id.run (ite_eq_right (fun h => c4 (Array.isEmpty_iff.1 h)))).trans ?_
      unfold u3_test
      rw [← Array.forIn_toList]
      refine u3_test_bind (Q := fun r => r = _) (u3_test_look (α := α) out err options.files.toList _ (fun file => ?_)) ?_
      · dsimp only
        rw [u3_test_print, u3_test_missing]
      intro r hr
      subst hr
      cases options.files.toList.find? fun file => (Gen.outside.File.open' (α := α) file).toOption.isNone with
      | some file => rfl
      | none =>
        dsimp only
        rw [← Array.forIn_toList]
        refine u3_test_bind (Q := u3_tested (α := α) out err options.files.toList grand0) (u3_test_tests (α := α) out err options.files.toList _ ?_ ?_ o grand0) ?_
        · intro file o g bad
          cases hr : Gen.outside.read_to_string (α := α) file with
          | ok text => rw [hr] at bad; cases bad
          | error e =>
            dsimp only
            rw [u3_test_print, u3_test_missing]
            exact ⟨_, rfl⟩
        · intro file o g good
          cases hr : Gen.outside.read_to_string (α := α) file with
          | error e => rw [hr] at good; cases good
          | ok text =>
            have hf : u3_failed (α := α) file = (Gen.gie.run_text (α := α) text config).counts.failed := by unfold u3_failed; rw [hr]
            rw [hf]
            dsimp only
            generalize Gen.gie.run_text (α := α) text config = report
            by_cases p : u3_verbosity options > 0
            · have p2 : u3_verbosity options ≥ 0 := le_of_lt p
              simp only [ite_eq_left p, ite_eq_left p2, id_bind]
              split <;> split <;> exact ⟨_, _, rfl, rfl⟩
            · simp only [ite_eq_right p, id_bind]
              by_cases p2 : u3_verbosity options ≥ 0
              · simp only [ite_eq_left p2]; exact ⟨_, _, rfl, rfl⟩
              · simp only [ite_eq_right p2]; exact ⟨_, _, rfl, rfl⟩
        · intro r hr
          unfold u3_tested at hr
          cases hq : options.files.toList.find? fun file => (Gen.outside.read_to_string (α := α) file).toOption.isNone with
          | some file =>
            rw [hq] at hr
            obtain ⟨e, rfl⟩ := hr
            rfl
          | none =>
            rw [hq] at hr
            obtain ⟨o', g', rfl, hg⟩ := hr
            have hz : grand0.failed = 0 := rfl
            rw [hz, zero_add] at hg
            dsimp only
            have hC : (if 0 ≤ g'.failed ∧ g'.failed ≤ 2 ^ 8 - 1 then Except.ok g'.failed else Except.error () : Except Unit Int).toOption.getD (2 ^ 8 - 1) = u3_code (options.files.toList.map (u3_failed (α := α))).sum := by
              rw [← hg]
              unfold u3_code
              split <;> rfl
            rw [hC]
            generalize u3_code (options.files.toList.map (u3_failed (α := α))).sum = code
            repeat' split
            all_goals rfl
    cases ho : options.output with
    | none => exact hk o10
    | some path =>
      cases hc : Gen.outside.File.create (α := α) path with
      | ok file =>
        have : (Option.some path).filter (fun path => (Gen.outside.File.create (α := α) path).toOption.isNone) = none := by simp [Option.filter, hc, Except.toOption]
        rw [this]
        dsimp only
        rw [hc]
        exact hk file
      | error e =>
        have : (Option.some path).filter (fun path => (Gen.outside.File.create (α := α) path).toOption.isNone) = some path := by simp [Option.filter, hc, Except.toOption]
        rw [this]
        dsimp only
        rw [hc]
        dsimp only
        rw [u3_test_print]; rfl
  by_cases c : args.size = 1
  · rw [ite_eq_left c, ← h1]
    exact (congrArg Id.run (ite_eq_left (by show (args.size : Int) = 1; exact_mod_cast c))).trans rfl
  · rw [ite_eq_right c]
    refine (congrArg Id.run (ite_eq_right (by show ¬(args.size : Int) = 1; exact_mod_cast c))).trans ?_
    cases Gen.bin.gie.parse (α := α) (args.extract 1 args.size) with
    | error message => dsimp only; rw [u3_test_print]; rfl
    | ok options => exact hj options

/-- `gie` alone: the arguments of the process. -/
theorem u3_main (out err : Gen.outside.Sink) : Gen.bin.gie.main (α := α) out err = Gen.bin.gie.run_with (α := α) Rs.World.arguments out err := by
  unfold Gen.bin.gie.main
  have ar : Gen.outside.arguments (α := α) = Rs.World.arguments := rfl
  dsimp only
  rw [ar]
  generalize Gen.bin.gie.run_with (α := α) Rs.World.arguments out err = r
  rfl

end ProjModel.U3GieRun

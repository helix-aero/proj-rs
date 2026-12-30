import ProjProofs.LemmasC
import ProjModel.Gen.bin

/-! # `proj-rs`: every tool in one executable -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.auxLemma false

namespace ProjModel.U3ProjRs

open LotC

variable {α : Type} [Num α]

/-! ## The last part of a path -/

theorem u3_tool_pChar (c : Char) (l : List Char) : Rs.pChar c l = match l with | d :: _ => if d = c then some 1 else none | [] => none := by
  unfold Rs.pChar
  cases l with
  | nil => rfl
  | cons d r => unfold Rs.pFn; by_cases h : d = c <;> simp [h]

theorem u3_tool_strip_end (s : String) (c : Char) : Rs.stripSuffix s (Rs.pChar c) = if s.toList.getLast? = some c then some (String.ofList s.toList.dropLast) else none := by
  unfold Rs.stripSuffix
  have key : ∀ k, (Rs.pChar c (s.toList.drop k) == some (s.length - k)) = true ↔ k + 1 = s.toList.length ∧ s.toList.getLast? = some c := by
    intro k
    rw [u3_tool_pChar, ← String.length_toList]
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

theorem u3_tool_trim_end (s : String) (c : Char) : (Rs.trimEndMatches s (Rs.pChar c)).toList = (s.toList.reverse.dropWhile (· == c)).reverse := by
  unfold Rs.trimEndMatches
  have g : ∀ n (s : String), s.length ≤ n → (Rs.trimEndMatches.go (Rs.pChar c) n s).toList = (s.toList.reverse.dropWhile (· == c)).reverse := by
    intro n
    induction n with
    | zero =>
      intro s h
      rw [← String.length_toList] at h
      have : s.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
      unfold Rs.trimEndMatches.go; rw [this]; rfl
    | succ n ih =>
      intro s h
      unfold Rs.trimEndMatches.go
      rw [u3_tool_strip_end]
      rcases List.eq_nil_or_concat s.toList with e | ⟨l, d, e⟩
      · rw [e]; simp only [List.getLast?_nil, reduceCtorEq, ite_false]; rw [e]; rfl
      · rw [e]
        by_cases q : d = c
        · subst q
          have hl : s.length = l.length + 1 := by rw [← String.length_toList, e]; simp
          simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or, ite_true, List.dropLast_concat, String.length_ofList]
          rw [ite_eq_left (by omega), ih _ (by rw [String.length_ofList]; omega), String.toList_ofList]
          simp
        · simp [q, e]
  exact g _ s le_rfl

theorem u3_tool_none_or {β : Type} (x : Option β) : Option.or none x = x := by cases x <;> rfl

theorem u3_tool_no_slash (name : String) (h : '/' ∉ name.toList) : Rs.rsplitOnce name (Rs.pChar '/') = none ∧ Rs.trimEndMatches name (Rs.pChar '/') = name := by
  constructor
  · unfold Rs.rsplitOnce Rs.locateLast
    have : (List.range (name.toList.length + 1)).reverse.findSome? (fun k => (Rs.pChar '/' (name.toList.drop k)).map fun n => (k, n)) = none := by
      rw [List.findSome?_eq_none_iff]
      intro k _
      rw [u3_tool_pChar]
      cases q : name.toList.drop k with
      | nil => rfl
      | cons d r =>
        have : d ∈ name.toList := List.mem_of_mem_drop (by rw [q]; simp)
        have hd : d ≠ '/' := fun e => h (e ▸ this)
        simp [hd]
    rw [this]; rfl
  · apply String.toList_inj.mp
    rw [u3_tool_trim_end]
    cases q : name.toList.reverse with
    | nil => rw [← List.reverse_reverse (as := name.toList), q]; rfl
    | cons d r =>
      have : d ∈ name.toList := by rw [← List.mem_reverse, q]; simp
      have hd : d ≠ '/' := fun e => h (e ▸ this)
      rw [List.dropWhile_cons_of_neg (by simpa using hd), ← q, List.reverse_reverse]

theorem u3_tool_last_part (dir name : String) (h : '/' ∉ name.toList) (h0 : name ≠ "") (h1 : name ≠ "..") :
    Rs.fileName (dir ++ "/" ++ name) = some name := by
  have hn : name.toList ≠ [] := fun e => h0 (String.toList_inj.mp e)
  have t : Rs.trimEndMatches (dir ++ "/" ++ name) (Rs.pChar '/') = dir ++ "/" ++ name := by
    apply String.toList_inj.mp
    rw [u3_tool_trim_end]
    have e : (dir ++ "/" ++ name).toList.reverse = name.toList.reverse ++ '/' :: dir.toList.reverse := by simp
    cases q : name.toList.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp q) hn
    | cons d r =>
      have : d ∈ name.toList := by rw [← List.mem_reverse, q]; simp
      have hd : d ≠ '/' := fun e => h (e ▸ this)
      rw [e, q, List.cons_append, List.dropWhile_cons_of_neg (by simpa using hd), ← List.cons_append, ← q, ← e, List.reverse_reverse]
  have l : (dir ++ "/" ++ name).toList = dir.toList ++ '/' :: name.toList := by simp
  have r : Rs.rsplitOnce (dir ++ "/" ++ name) (Rs.pChar '/') = some (dir, name) := by
    unfold Rs.rsplitOnce Rs.locateLast
    rw [l]
    have : (List.range ((dir.toList ++ '/' :: name.toList).length + 1)).reverse.findSome? (fun k => (Rs.pChar '/' ((dir.toList ++ '/' :: name.toList).drop k)).map fun n => (k, n)) = some (dir.toList.length, 1) := by
      have s1 : (dir.toList ++ '/' :: name.toList).length + 1 = dir.toList.length + 1 + (name.toList.length + 1) := by simp; omega
      rw [s1, List.range_add, List.reverse_append, List.findSome?_append]
      have a : (List.map (fun x => dir.toList.length + 1 + x) (List.range (name.toList.length + 1))).reverse.findSome? (fun k => (Rs.pChar '/' ((dir.toList ++ '/' :: name.toList).drop k)).map fun n => (k, n)) = none := by
        rw [List.findSome?_eq_none_iff]
        intro k hk
        rw [List.mem_reverse, List.mem_map] at hk
        obtain ⟨j, -, rfl⟩ := hk
        have : (dir.toList ++ '/' :: name.toList).drop (dir.toList.length + 1 + j) = name.toList.drop j := by
          rw [show dir.toList ++ '/' :: name.toList = (dir.toList ++ ['/']) ++ name.toList by simp, ← List.drop_drop, List.drop_left' (by simp)]
        rw [this, u3_tool_pChar]
        cases q : name.toList.drop j with
        | nil => rfl
        | cons d r =>
          have : d ∈ name.toList := List.mem_of_mem_drop (by rw [q]; simp)
          have hd : d ≠ '/' := fun e => h (e ▸ this)
          simp [hd]
      rw [a, List.range_succ, List.reverse_append, List.findSome?_append, u3_tool_none_or]
      simp [u3_tool_pChar]
    rw [this]
    have d : List.drop (dir.toList.length + 1) (dir.toList ++ '/' :: name.toList) = name.toList := by
      rw [show dir.toList ++ '/' :: name.toList = (dir.toList ++ ['/']) ++ name.toList by simp]
      exact List.drop_left' (by simp)
    simp only [Option.map_some]
    rw [d, List.take_left, String.ofList_toList, String.ofList_toList]
  unfold Rs.fileName
  dsimp only
  rw [t, r]
  dsimp only
  rw [ite_eq_right (by rintro (e | e); exacts [h0 e, h1 e])]

theorem u3_tool_suffix (s q t : String) : Rs.stripSuffix s (Rs.pStr q) = some t ↔ s = t ++ q := by
  have key : ∀ k, k ≤ s.length → ((Rs.pStr q (s.toList.drop k) == some (s.length - k)) = true ↔ s.toList.drop k = q.toList) := by
    intro k hk
    have hl : (s.toList.drop k).length = s.length - k := by rw [List.length_drop, String.length_toList]
    unfold Rs.pStr
    constructor
    · intro h
      split at h
      · next p =>
        have p := List.isPrefixOf_iff_prefix.mp p
        rw [beq_iff_eq, Option.some.injEq] at h
        exact (p.eq_of_length (by rw [hl, String.length_toList, h])).symm
      · cases h
    · intro h
      rw [h, ite_eq_left (by simp), beq_iff_eq, ← hl, h, String.length_toList]
  unfold Rs.stripSuffix
  constructor
  · intro h
    rw [Option.map_eq_some_iff] at h
    obtain ⟨k, hk, rfl⟩ := h
    have m := List.mem_of_find?_eq_some hk
    rw [List.mem_range] at m
    have hs := List.find?_some hk
    have := (key k (by omega)).1 hs
    apply String.toList_inj.mp
    rw [String.toList_append, String.toList_ofList, ← this, List.take_append_drop]
  · intro h
    subst h
    have hlen : (t ++ q).length = t.length + q.length := by simp
    have : (List.range ((t ++ q).length + 1)).find? (fun k => Rs.pStr q ((t ++ q).toList.drop k) == some ((t ++ q).length - k)) = some t.length := by
      rw [List.find?_range_eq_some]
      refine ⟨(key _ (by omega)).2 (by rw [← String.length_toList, String.toList_append, List.drop_left]), by rw [List.mem_range]; omega, ?_⟩
      intro j hj
      have n := (key j (by omega)).not.2 (fun e => by
        have := congrArg List.length e
        rw [List.length_drop, String.length_toList, String.length_toList] at this; omega)
      simpa using n
    rw [this, Option.map_some, ← String.length_toList, String.toList_append, List.take_left, String.ofList_toList]

theorem u3_tool_named (name : String) (h : '/' ∉ name.toList) : (Rs.fileName name).getD name = name := by
  unfold Rs.fileName
  dsimp only
  rw [(u3_tool_no_slash name h).2, (u3_tool_no_slash name h).1]
  dsimp only
  split_ifs <;> rfl

theorem u3_tool_invoked (argv0 : String) : Gen.bin.invoked_name (α := α) argv0 = (Rs.stripSuffix ((Rs.fileName argv0).getD argv0) (Rs.pStr ".exe")).getD ((Rs.fileName argv0).getD argv0) := by
  have e : (Option.map (fun (name : String) => name) (Rs.fileName argv0)).getD ((fun (_ : Unit) => argv0) ()) = (Rs.fileName argv0).getD argv0 := by cases Rs.fileName argv0 <;> rfl
  unfold Gen.bin.invoked_name
  rw [e]
  generalize (Rs.fileName argv0).getD argv0 = base
  dsimp only
  rw [ite_eq_right Bool.false_ne_true]
  generalize Rs.stripSuffix base (Rs.pStr ".exe") = stem
  cases stem <;> rfl

/-- The name the executable runs under: the last part of the path, without `.exe`. -/
theorem u3_invoked_name (dir name : String) (h : '/' ∉ name.toList) :
    (∀ argv0, argv0 = name ∨ (argv0 = dir ++ "/" ++ name ∧ name ≠ "" ∧ name ≠ "..") →
      (∀ stem, name = stem ++ ".exe" → Gen.bin.invoked_name (α := α) argv0 = stem) ∧ ((∀ stem, name ≠ stem ++ ".exe") → Gen.bin.invoked_name (α := α) argv0 = name)) := by
  intro argv0 ha
  have e : (Rs.fileName argv0).getD argv0 = name := by
    rcases ha with rfl | ⟨rfl, h0, h1⟩
    · exact u3_tool_named _ h
    · rw [u3_tool_last_part dir name h h0 h1]; rfl
  rw [u3_tool_invoked, e]
  constructor
  · intro stem hs
    rw [(u3_tool_suffix name ".exe" stem).2 hs]; rfl
  · intro hs
    cases q : Rs.stripSuffix name (Rs.pStr ".exe") with
    | none => rfl
    | some t => exact absurd ((u3_tool_suffix name ".exe" t).1 q) (hs t)

/-! ## The tools -/

theorem u3_tool_names : (Gen.bin.TOOLS (α := α)) = #["cct", "cs2cs", "geod", "gie", "invgeod", "invproj", "proj", "projinfo", "projsync"] := rfl

/-- Each tool gets the words given to it, or the arguments of the process when none are given; `proj` and `invproj` are one tool, `geod` and `invgeod` too.
`gie`, `projinfo` and `projsync` leave the input as it is. -/
theorem u3_run_tool (argv : Option (Array String)) (out err : Gen.outside.Sink) (input : Gen.outside.File) :
    let words := argv.getD Rs.World.arguments
    let still := fun r : Int × Gen.outside.Sink × Gen.outside.Sink => (r.1, r.2.1, r.2.2, input)
    Gen.bin.run_tool (α := α) "cct" argv out err input = Gen.bin.cct.run_with (α := α) words out err input ∧
    Gen.bin.run_tool (α := α) "cs2cs" argv out err input = Gen.bin.cs2cs.run_with (α := α) words out err input ∧
    Gen.bin.run_tool (α := α) "geod" argv out err input = Gen.bin.geod_cli.run (α := α) words out err input ∧
    Gen.bin.run_tool (α := α) "invgeod" argv out err input = Gen.bin.geod_cli.run (α := α) words out err input ∧
    Gen.bin.run_tool (α := α) "proj" argv out err input = Gen.bin.proj_cli.run (α := α) words out err input ∧
    Gen.bin.run_tool (α := α) "invproj" argv out err input = Gen.bin.proj_cli.run (α := α) words out err input ∧
    Gen.bin.run_tool (α := α) "gie" argv out err input = still (Gen.bin.gie.run_with (α := α) words out err) ∧
    Gen.bin.run_tool (α := α) "projinfo" argv out err input = still (Gen.bin.projinfo.run_with (α := α) words out err) ∧
    Gen.bin.run_tool (α := α) "projsync" argv out err input = still (Gen.bin.projsync.run_with (α := α) words out err) := by
  intro words still
  have e4 : ∀ r : Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File, (r.1, r.2.1, r.2.2.1, r.2.2.2) = r := fun _ => rfl
  have e3 : ∀ r : Int × Gen.outside.Sink × Gen.outside.Sink, (r.1, r.2.1, r.2.2) = r := fun _ => rfl
  have ar : Gen.outside.arguments (α := α) = Rs.World.arguments := rfl
  have m1 : Gen.bin.cct.main (α := α) out err input = Gen.bin.cct.run_with (α := α) Rs.World.arguments out err input := by
    unfold Gen.bin.cct.main; dsimp only; rw [ar]; exact e4 _
  have m2 : Gen.bin.cs2cs.main (α := α) out err input = Gen.bin.cs2cs.run_with (α := α) Rs.World.arguments out err input := by
    unfold Gen.bin.cs2cs.main; dsimp only; rw [ar]; exact e4 _
  have m3 : Gen.bin.gie.main (α := α) out err = Gen.bin.gie.run_with (α := α) Rs.World.arguments out err := by
    unfold Gen.bin.gie.main; dsimp only; rw [ar]; exact e3 _
  have m4 : Gen.bin.projinfo.main (α := α) out err = Gen.bin.projinfo.run_with (α := α) Rs.World.arguments out err := by
    unfold Gen.bin.projinfo.main; dsimp only; rw [ar]; exact e3 _
  have m5 : Gen.bin.projsync.main (α := α) out err = Gen.bin.projsync.run_with (α := α) Rs.World.arguments out err := by
    unfold Gen.bin.projsync.main; dsimp only; rw [ar]; exact e3 _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold Gen.bin.run_tool <;> dsimp only [still]
  · cases argv with
    | none => rw [m1]; exact e4 _
    | some w => exact e4 _
  · cases argv with
    | none => rw [m2]; exact e4 _
    | some w => exact e4 _
  · cases argv <;> exact e4 _
  · cases argv <;> exact e4 _
  · cases argv <;> exact e4 _
  · cases argv <;> exact e4 _
  · cases argv with
    | none => rw [m3]; rfl
    | some w => rfl
  · cases argv with
    | none => rw [m4]; rfl
    | some w => rfl
  · cases argv with
    | none => rw [m5]; rfl
    | some w => rfl

/-- The usage text, with the nine names. -/
theorem u3_usage : Gen.bin.usage (α := α) = "usage: proj-rs <tool> [arguments]\n\ntools: cct, cs2cs, geod, gie, invgeod, invproj, proj, projinfo, projsync\n\nproj-rs serve [--port N] [--open] serves a local page that converts between two CRS.\n\nLinked or copied under a tool's name, proj-rs runs that tool.\nproj-rs <tool> --help prints the usage of a tool; proj-rs --list prints the tool names,\none per line, for the install scripts (tools/dist-cli.sh, tools/dist-cli.ps1)." := by
  unfold Gen.bin.usage
  rw [u3_tool_names]
  have : Rs.join #["cct", "cs2cs", "geod", "gie", "invgeod", "invproj", "proj", "projinfo", "projsync"] ", " = "cct, cs2cs, geod, gie, invgeod, invproj, proj, projinfo, projsync" := by decide +kernel
  rw [this]
  decide +kernel

/-! ## The command -/

/-- What `proj-rs` does with its words, the first one being the path it runs under. -/
def u3_command (args : Array String) (out err : Gen.outside.Sink) (input : Gen.outside.File) : Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File :=
  let name := Gen.bin.invoked_name (α := α) ((args[0]?).getD "")
  let usage := Gen.bin.usage (α := α) ++ "\n"
  if name ∈ ["cct", "cs2cs", "geod", "gie", "invgeod", "invproj", "proj", "projinfo", "projsync"] then Gen.bin.run_tool (α := α) name none out err input
  else match args[1]? with
    | none => (1, out, err.print (α := α) usage, input)
    | some first =>
      if first ∈ ["-h", "--help", "help"] then (0, out.print (α := α) usage, err, input)
      else if first = "--list" then (0, out.print (α := α) "cct\ncs2cs\ngeod\ngie\ninvgeod\ninvproj\nproj\nprojinfo\nprojsync\n", err, input)
      else if first ∈ ["-V", "--version"] then (0, out.print (α := α) "proj-rs: Rel. 9.9.1, December 15th, 2026\n", err, input)
      else if first = "serve" then
        let served := Gen.bin.serve.run (α := α) (args.extract 2 args.size) out err
        (served.1, served.2.1, served.2.2, input)
      else if first ∈ ["cct", "cs2cs", "geod", "gie", "invgeod", "invproj", "proj", "projinfo", "projsync"] then Gen.bin.run_tool (α := α) first (some (args.extract 1 args.size)) out err input
      else (1, out, err.print (α := α) ("proj-rs: '" ++ first ++ "' is not a tool\n" ++ usage), input)

theorem u3_tool_mem (name : String) : (Gen.bin.TOOLS (α := α)).contains name = true ↔ name ∈ ["cct", "cs2cs", "geod", "gie", "invgeod", "invproj", "proj", "projinfo", "projsync"] := by
  rw [u3_tool_names, Array.contains_iff_mem]; exact Array.mem_def

theorem u3_tool_word {β : Type} (first : String) (H L V S E : β) : (match first with
      | "-h" => H
      | "--help" => H
      | "help" => H
      | "--list" => L
      | "-V" => V
      | "--version" => V
      | "serve" => S
      | _ => E) = if first ∈ ["-h", "--help", "help"] then H else if first = "--list" then L else if first ∈ ["-V", "--version"] then V else if first = "serve" then S else E := by
  by_cases c1 : first = "-h"
  · subst c1; rfl
  by_cases c2 : first = "--help"
  · subst c2; rfl
  by_cases c3 : first = "help"
  · subst c3; rfl
  by_cases c4 : first = "--list"
  · subst c4; rfl
  by_cases c5 : first = "-V"
  · subst c5; rfl
  by_cases c6 : first = "--version"
  · subst c6; rfl
  by_cases c7 : first = "serve"
  · subst c7; rfl
  rw [ite_eq_right (by simp [c1, c2, c3]), ite_eq_right c4, ite_eq_right (by simp [c5, c6]), ite_eq_right c7]
  delta u3_tool_word.match_1
  dsimp only
  rw [dite_eq_right c1, dite_eq_right c2, dite_eq_right c3, dite_eq_right c4, dite_eq_right c5, dite_eq_right c6, dite_eq_right c7]

theorem u3_main (out err : Gen.outside.Sink) (input : Gen.outside.File) :
    Gen.bin.main (α := α) out err input = u3_command (α := α) Rs.World.arguments out err input := by
  unfold Gen.bin.main u3_command
  have w : Gen.outside.arguments (α := α) = Rs.World.arguments := rfl
  rw [w]
  generalize Rs.World.arguments = args
  have e4 : ∀ r : Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File, (r.1, r.2.1, r.2.2.1, r.2.2.2) = r := fun _ => rfl
  have l1 : Rs.join (Gen.bin.TOOLS (α := α)) "\n" ++ "\n" = "cct\ncs2cs\ngeod\ngie\ninvgeod\ninvproj\nproj\nprojinfo\nprojsync\n" := by rw [u3_tool_names]; decide +kernel
  have l2 : "proj-rs: " ++ (Gen.bin.RELEASE (α := α)) ++ "\n" = "proj-rs: Rel. 9.9.1, December 15th, 2026\n" := by unfold Gen.bin.RELEASE; decide +kernel
  have a0 : (Option.map (fun (x__ : String) => x__) (Rs.getO args 0)).getD "" = (args[0]?).getD "" := by unfold Rs.getO; simp
  have a1 : Rs.getO args 1 = args[1]? := by unfold Rs.getO; simp
  have a2 : Rs.slice args (2 : Int) (Int.ofNat args.size) = args.extract 2 args.size := by unfold Rs.slice; simp
  have a3 : Rs.slice args (1 : Int) (Int.ofNat args.size) = args.extract 1 args.size := by unfold Rs.slice; simp
  dsimp only
  rw [a0, l1, l2, a1, a2, a3]
  generalize Gen.bin.invoked_name (α := α) ((args[0]?).getD "") = name
  by_cases c : name ∈ ["cct", "cs2cs", "geod", "gie", "invgeod", "invproj", "proj", "projinfo", "projsync"]
  · rw [ite_eq_left c]
    exact (congrArg Id.run (ite_eq_left ((u3_tool_mem name).2 c))).trans (e4 _)
  rw [ite_eq_right c]
  refine (congrArg Id.run (ite_eq_right ((u3_tool_mem name).not.2 c))).trans ?_
  cases args[1]? with
  | none => rfl
  | some first =>
    dsimp only
    refine (congrArg Id.run (u3_tool_word first _ _ _ _ _)).trans ?_
    by_cases c1 : first ∈ ["-h", "--help", "help"]
    · rw [ite_eq_left c1, ite_eq_left c1]; rfl
    rw [ite_eq_right c1, ite_eq_right c1]
    by_cases c2 : first = "--list"
    · rw [ite_eq_left c2, ite_eq_left c2]; rfl
    rw [ite_eq_right c2, ite_eq_right c2]
    by_cases c3 : first ∈ ["-V", "--version"]
    · rw [ite_eq_left c3, ite_eq_left c3]; rfl
    rw [ite_eq_right c3, ite_eq_right c3]
    by_cases c4 : first = "serve"
    · rw [ite_eq_left c4, ite_eq_left c4]; rfl
    rw [ite_eq_right c4, ite_eq_right c4]
    by_cases c5 : first ∈ ["cct", "cs2cs", "geod", "gie", "invgeod", "invproj", "proj", "projinfo", "projsync"]
    · rw [ite_eq_left c5]
      exact (congrArg Id.run (ite_eq_left ((u3_tool_mem first).2 c5))).trans (e4 _)
    · rw [ite_eq_right c5, ← String.append_assoc]
      exact (congrArg Id.run (ite_eq_right ((u3_tool_mem first).not.2 c5))).trans rfl

end ProjModel.U3ProjRs

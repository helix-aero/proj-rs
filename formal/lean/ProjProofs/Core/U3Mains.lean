import ProjProofs.LemmasC
import ProjModel.Gen.bin.geod_main
import ProjModel.Gen.bin.invgeod_main
import ProjModel.Gen.bin.proj_main
import ProjModel.Gen.bin.invproj_main
import ProjModel.Gen.bin.projinfo

/-! # The commands of one tool, and `projinfo` -/

set_option linter.unusedVariables false

namespace ProjModel.U3Mains

open LotC

variable {α : Type} [Num α]

/-- `geod` and `invgeod` are one command: what the outside gives as arguments is run by the common code, and its code and streams are given back. -/
theorem u3_geod_main (out err : Gen.outside.Sink) (input : Gen.outside.File) :
    Gen.bin.geod_main.main (α := α) out err input = Gen.bin.geod_cli.run (α := α) Rs.World.arguments out err input ∧
    Gen.bin.invgeod_main.main (α := α) out err input = Gen.bin.geod_cli.run (α := α) Rs.World.arguments out err input := ⟨rfl, rfl⟩

/-- `proj` and `invproj` are one command as well. -/
theorem u3_proj_main (out err : Gen.outside.Sink) (input : Gen.outside.File) :
    Gen.bin.proj_main.main (α := α) out err input = Gen.bin.proj_cli.run (α := α) Rs.World.arguments out err input ∧
    Gen.bin.invproj_main.main (α := α) out err input = Gen.bin.proj_cli.run (α := α) Rs.World.arguments out err input := ⟨rfl, rfl⟩

/-! ## `projinfo` -/

/-- What a stream holds after `more` is written: a closed stream takes nothing. -/
def u3_add (stream : Gen.outside.Sink) (more : Array Int) : Gen.outside.Sink := if stream.open' = true then { stream with bytes := stream.bytes ++ more } else stream

theorem u3_info_add_add (s : Gen.outside.Sink) (a b : Array Int) : u3_add (u3_add s a) b = u3_add s (a ++ b) := by
  unfold u3_add
  by_cases h : s.open' = true
  · simp [h, Array.append_assoc]
  · simp [h]

theorem u3_info_add_nil (s : Gen.outside.Sink) : u3_add s #[] = s := by
  unfold u3_add; split_ifs <;> simp

theorem u3_info_print (s : Gen.outside.Sink) (t : String) : Gen.outside.Sink.print (α := α) s t = u3_add s (Rs.bytes t) := by
  unfold Gen.outside.Sink.print u3_add
  by_cases h : s.open' = true <;> simp [h, id_pure, id_run]

theorem u3_info_write (s : Gen.outside.Sink) (b : Array Int) : (match Gen.outside.Sink.write_all (α := α) s b with
    | .ok t => t
    | .error _ => s) = u3_add s b := by
  unfold Gen.outside.Sink.write_all u3_add
  by_cases h : s.open' = true
  · simp [h]; rfl
  · simp [h]; rfl

/-- The bytes `projinfo` writes to the error stream: each warning as its bytes, then each error, one a line. -/
def u3_messages (report : Gen.projinfo.Report) : List (Array Int) :=
  report.warning_bytes.toList.map (· ++ #[10]) ++ report.errors.toList.map fun error => Rs.bytes (error ++ "\n")

theorem u3_info_all {β : Type} (l : List β) (g : β → Array Int) (s : Gen.outside.Sink) : l.foldl (fun t x => u3_add t (g x)) s = u3_add s ((l.map g).foldl (· ++ ·) #[]) := by
  have key : ∀ (l : List β) (a : Array Int), (l.map g).foldl (· ++ ·) a = a ++ (l.map g).foldl (· ++ ·) #[] := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x l ih => intro a; rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih, ih (#[] ++ g x)]; simp [Array.append_assoc]
  induction l generalizing s with
  | nil => simp [u3_info_add_nil]
  | cons x l ih => rw [List.foldl_cons, ih, u3_info_add_add, List.map_cons, List.foldl_cons, key l (#[] ++ g x)]; simp

theorem u3_info_loop {β : Type} (a : Array β) (f : β → Gen.outside.Sink → Id (ForInStep Gen.outside.Sink)) (g : β → Array Int) (hf : ∀ x t, f x t = pure (.yield (u3_add t (g x)))) (s : Gen.outside.Sink) :
    Id.run (forIn a s f) = u3_add s ((a.toList.map g).foldl (· ++ ·) #[]) := by
  rw [← Array.forIn_toList, ← u3_info_all]
  generalize a.toList = l
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => rw [List.forIn_cons, hf, List.foldl_cons]; exact ih _

theorem u3_info_bind {σ τ : Type} {x : Id σ} {k : σ → Id τ} {v : σ} {r : τ} (h : Id.run x = v) (hk : Id.run (k v) = r) : Id.run (x >>= k) = r := by subst h; exact hk

theorem u3_info_step {β : Type} (s : Gen.outside.Sink) (b : Array Int) (k : Gen.outside.Sink → β) : (match Gen.outside.Sink.write_all (α := α) s b with
    | .ok t => k t
    | .error _ => k s) = k (u3_add s b) := by
  rw [← u3_info_write (α := α)]
  cases Gen.outside.Sink.write_all (α := α) s b <;> rfl

theorem u3_info_flat (l : List (Array Int)) (a : Array Int) : l.foldl (· ++ ·) a = a ++ l.foldl (· ++ ·) #[] := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (#[] ++ x)]; simp [Array.append_assoc]

/-- `projinfo` makes one report of the words after its name. The text of the report goes to the output with an end of line, or nothing when it is empty;
the warnings then the errors go to the error stream; the code is 0 for a success, 1 for a failure. -/
theorem u3_projinfo_run_with (argv : Array String) (out err : Gen.outside.Sink) :
    Gen.bin.projinfo.run_with (α := α) argv out err =
      let report := Gen.projinfo.run (α := α) (argv.extract 1 argv.size)
      (match report.status with
        | .Success => 0
        | .Failure => 1,
        if report.output = "" then out else u3_add out (Rs.bytes (report.output ++ "\n")),
        u3_add err ((u3_messages report).foldl (· ++ ·) #[])) := by
  unfold Gen.bin.projinfo.run_with
  have a : (Rs.slice argv (1 : Int) (Int.ofNat argv.size)).map (fun (x__ : String) => x__) = argv.extract 1 argv.size := by unfold Rs.slice; simp
  extract_lets o0 e0 args arguments report t8 o8 jp1 jp2 report2
  have hr : report = report2 := congrArg (Gen.projinfo.run (α := α)) a
  rw [← hr]
  have ht : o8 = u3_add out (Rs.bytes (report.output ++ "\n")) := u3_info_print _ _
  clear_value report o8
  clear report2 hr
  refine (congrArg Id.run (ite_eq_left trivial)).trans ?_
  refine u3_info_bind (u3_info_loop _ _ (fun w => w ++ #[10]) ?_ err) ?_
  · intro w t
    have h3 : ∀ s, jp2 () s = pure (.yield (u3_add s #[10])) := fun s => u3_info_step (α := α) s #[10] fun t => (pure (ForInStep.yield t) : Id (ForInStep Gen.outside.Sink))
    have := u3_info_step (α := α) t w (jp2 ())
    refine Eq.trans this ?_
    rw [h3, u3_info_add_add]
  · have h1 : ∀ e, Id.run (jp1 () e) = (match report.status with
        | .Success => 0
        | .Failure => 1, if report.output = "" then out else u3_add out (Rs.bytes (report.output ++ "\n")), u3_add e ((report.errors.toList.map fun error => Rs.bytes (error ++ "\n")).foldl (· ++ ·) #[])) := by
      intro e
      dsimp -zeta only [jp1]
      extract_lets jp3
      have h3 : ∀ o, Id.run (jp3 () o) = (match report.status with
        | .Success => 0
        | .Failure => 1, o, u3_add e ((report.errors.toList.map fun error => Rs.bytes (error ++ "\n")).foldl (· ++ ·) #[])) := by
        intro o
        refine u3_info_bind (u3_info_loop _ _ (fun error => Rs.bytes (error ++ "\n")) (fun x t => ?_) e) ?_
        · dsimp only; rw [u3_info_print]
        · dsimp only; cases report.status <;> rfl
      by_cases c : report.output = ""
      · rw [ite_eq_left c]
        exact (congrArg Id.run (ite_eq_right (not_not.mpr (by rw [c]; rfl)))).trans (h3 out)
      · rw [ite_eq_right c, ← ht]
        exact (congrArg Id.run (ite_eq_left (by rw [String.isEmpty_iff]; exact c))).trans (h3 o8)
    rw [h1, u3_info_add_add]
    unfold u3_messages
    rw [List.foldl_append, ← u3_info_flat]

/-- `projinfo` alone: the arguments of the process. -/
theorem u3_projinfo_main (out err : Gen.outside.Sink) : Gen.bin.projinfo.main (α := α) out err = Gen.bin.projinfo.run_with (α := α) Rs.World.arguments out err := rfl

end ProjModel.U3Mains

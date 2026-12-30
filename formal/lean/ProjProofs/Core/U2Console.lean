import ProjProofs.Reals
import ProjModel.Gen.bin.cs2cs

/-! # cs2cs: what it writes on its error output, and its entry points -/

namespace ProjModel.U2Console

open ProjModel Gen.bin.cs2cs Gen.outside

variable {α : Type} [Num α]

private theorem u2_print (s : Sink) (t : String) :
    Sink.print (α := α) s t = if s.open' = true then { bytes := s.bytes ++ Rs.bytes t, open' := true } else s := by
  obtain ⟨b, o⟩ := s
  cases o <;> rfl

theorem u2_print_join (s : Sink) (a b : String) :
    Sink.print (α := α) (Sink.print (α := α) s a) b = Sink.print (α := α) s (a ++ b) := by
  simp only [u2_print]
  by_cases h : s.open' = true
  · simp [h, Rs.bytes]
  · simp [h]

theorem u2_proj_debug_level (err : Sink) :
    proj_debug_level (α := α) err = match var (α := α) "PROJ_DEBUG" with
      | .error _ => (1, err)
      | .ok value => match debug_level_of (α := α) value with
        | some level => (level, err)
        | none => (1, Sink.print (α := α) err ("Invalid value for PROJ_DEBUG: " ++ value ++ "\n")) := by
  unfold proj_debug_level
  cases var (α := α) "PROJ_DEBUG" with
  | error _ => rfl
  | ok value => cases h : debug_level_of (α := α) value <;> simp [h, Id.run] <;> rfl

theorem u2_known_debug_level (err : Sink) : known_debug_level (α := α) = (proj_debug_level (α := α) err).1 := by
  rw [u2_proj_debug_level]
  unfold known_debug_level
  cases var (α := α) "PROJ_DEBUG" with
  | error _ => rfl
  | ok value => simp only; cases debug_level_of (α := α) value <;> rfl

/-- The level of `PROJ_DEBUG` a line needs to be seen. -/
def u2_needed (level : Gen.iso19111.alternatives.LogLevel) : Int := match level with | .Error => 1 | .Debug => 2

theorem u2_print_line (line : Gen.iso19111.alternatives.LogLine) (err : Sink) :
    print_line (α := α) line err =
      if u2_needed line.level ≤ known_debug_level (α := α) then Sink.print (α := α) err (line.text ++ "\n") else err := by
  unfold print_line u2_needed
  cases line.level <;> simp only [Id.run, ge_iff_le] <;> split_ifs <;> rfl

private theorem u2_lines (lines : Array Gen.iso19111.alternatives.LogLine) (err : Sink) :
    (forIn lines err (fun line s => pure (ForInStep.yield (print_line (α := α) line s))) : Id Sink) =
      lines.toList.foldl (fun s line => print_line (α := α) line s) err := by
  rw [← Array.forIn_toList]
  generalize lines.toList = l
  induction l generalizing err with
  | nil => rfl
  | cons a l ih => rw [List.forIn_cons]; exact ih _

/-- The lines of the creation that the level lets through, one below the other. -/
def u2_creation (α : Type) [Num α] (log : Gen.iso19111.select.PipelineLog) : String :=
  String.join (((log.creation.toList.filter fun l => decide (u2_needed l.level ≤ known_debug_level (α := α))).map fun l => l.text ++ "\n"))

private theorem u2_print_empty (s : Sink) : Sink.print (α := α) s "" = s := by
  rw [u2_print]
  obtain ⟨b, o⟩ := s
  cases o <;> simp [Rs.bytes]

private theorem u2_fold (l : List Gen.iso19111.alternatives.LogLine) (err : Sink) :
    l.foldl (fun s line => print_line (α := α) line s) err = Sink.print (α := α) err
      (String.join ((l.filter fun l => decide (u2_needed l.level ≤ known_debug_level (α := α))).map fun l => l.text ++ "\n")) := by
  induction l generalizing err with
  | nil => exact (u2_print_empty err).symm
  | cons a l ih =>
    rw [List.foldl_cons, ih, u2_print_line, List.filter_cons]
    by_cases h : u2_needed a.level ≤ known_debug_level (α := α)
    · simp only [h, ite_true, decide_true, List.map_cons, String.join_cons, u2_print_join]
    · simp only [h, ite_false, decide_false, Bool.false_eq_true]

theorem u2_logged_pipe (pipe : Gen.engine.CrsPipeline α) (log : Gen.iso19111.select.PipelineLog) (err : Sink) :
    logged_pipe (α := α) pipe log err =
      (if log.first_use = none then .Pipe pipe else .Logged { pipe := pipe, log := log, used := false },
        Sink.print (α := α) err (u2_creation α log)) := by
  unfold logged_pipe
  simp only [Id.run]
  erw [u2_lines, u2_fold]
  cases h : log.first_use <;> rfl

theorem u2_logged_failing (message : String) (log : Gen.iso19111.select.PipelineLog) (err : Sink) :
    logged_failing (α := α) message log err =
      (if log.first_use = none then .Failing message else .LoggedFailing { message := message, log := log, used := false },
        Sink.print (α := α) err (u2_creation α log)) := by
  unfold logged_failing
  simp only [Id.run]
  erw [u2_lines, u2_fold]
  cases h : log.first_use <;> rfl

theorem u2_refused (message side cause : String) (err : Sink) :
    refused (α := α) message = .Grid (message ++ "\n\ncannot initialize transformation\ncause: File not found or invalid") ∧
      refused_side (α := α) side cause err =
        ({ code := 3, message := "cannot instantiate " ++ side ++ " coordinate system", plain := false },
          Sink.print (α := α) err ("proj_coordinate_metadata_create: " ++ cause ++ "\n")) := ⟨rfl, rfl⟩

theorem u2_report (prog : String) (code : Int) (message : String) (os : Option IoError) (err : Sink) :
    report (α := α) prog code message os err = Sink.print (α := α) err
      ((if var (α := α) "PROJ_DISPLAY_PROGRAM_NAME" = .ok "NO" then "" else RELEASE (α := α) ++ "\n<" ++ prog ++ ">: ") ++ "\n" ++
        (match os with
          | some e => if code = 2 ∨ code = -2 then
              "Sys errno: " ++ toString ((IoError.raw_os_error (α := α) e).getD 0) ++ ": " ++ e.text ++ "\n" else ""
          | none => "") ++
        message ++ "\n" ++ (if 0 < code then "program abnormally terminated\n" else "\n")) := by
  have hv : (var (α := α) "PROJ_DISPLAY_PROGRAM_NAME").toOption ≠ some "NO" ↔
      ¬ var (α := α) "PROJ_DISPLAY_PROGRAM_NAME" = .ok "NO" := by
    cases var (α := α) "PROJ_DISPLAY_PROGRAM_NAME" <;> simp [Except.toOption]
  unfold report
  simp only [Id.run, hv, gt_iff_lt]
  by_cases h1 : var (α := α) "PROJ_DISPLAY_PROGRAM_NAME" = .ok "NO" <;>
    by_cases h2 : code = 2 ∨ code = -2 <;> by_cases h3 : 0 < code <;> cases os <;>
    simp only [h1, h2, h3, not_true_eq_false, not_false_eq_true, ite_true, ite_false, pure_bind, u2_print_join, String.append_assoc,
      String.empty_append, String.append_empty, IoError.to_string] <;> rfl

theorem u2_trace_path (built : BuiltEngine α) (err : Sink) :
    trace_path (α := α) built err =
      if var_os (α := α) "PROJ_RS_TRACE_PATH" = none then err else
        Sink.print (α := α) err ("cs2cs: path=" ++ (match built.path with
          | .Iso => "iso\n"
          | p => BuildPath.name (α := α) p ++ (match built.iso with
            | .NotTried => " iso=not-tried\n"
            | .Failed error => " iso=failed: " ++ Rs.replace error (Rs.pChar '\n') " " ++ "\n"))) := by
  unfold trace_path
  simp only [Id.run, Option.isNone_iff_eq_none]
  by_cases h : var_os (α := α) "PROJ_RS_TRACE_PATH" = none
  · simp only [h, ite_true]; rfl
  · cases h1 : built.path <;> cases h2 : built.iso <;> simp only [h, ite_false, BuildPath.name, String.append_assoc] <;> rfl

theorem u2_main (argv : Array String) (out err : Sink) (stdin : File) :
    run_with (α := α) argv out err stdin = command (α := α) argv out err stdin ∧
      main (α := α) out err stdin = command (α := α) Rs.World.arguments out err stdin := by
  have h : ∀ a, run_with (α := α) a out err stdin = command (α := α) a out err stdin := by
    intro a
    delta run_with
    simp only [Id.run]
    generalize command (α := α) a out err stdin = r
    rfl
  refine ⟨h argv, ?_⟩
  rw [← h]
  delta main Gen.outside.arguments
  simp only [Id.run]
  generalize run_with (α := α) Rs.World.arguments out err stdin = r
  rfl

end ProjModel.U2Console

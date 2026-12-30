import ProjProofs.LemmasC
import ProjModel.Gen.bin.gie

/-! # `gie`: the usage -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ProjModel.U3GieText

open LotC

variable {α : Type} [Num α]

/-! ## The texts -/

/-- 79 dashes and an end of line. -/
theorem u3_delim : (Gen.bin.gie.delim (α := α)).toList = List.replicate 79 '-' ++ ['\n'] := by
  unfold Gen.bin.gie.delim
  decide +kernel

theorem u3_test_join (l : List String) (a : String) : l.foldl (· ++ ·) a = a ++ l.foldl (· ++ ·) "" := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, List.foldl_cons, ih, ih ("" ++ x)]; simp [String.append_assoc]

theorem u3_test_glue (l : List String) : Rs.join l.toArray "" = l.foldl (· ++ ·) "" := by
  unfold Rs.join
  show String.intercalate "" l = _
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, u3_test_join, String.empty_append, ← ih]
    cases l with
    | nil => simp
    | cons b l => rw [String.intercalate_cons_cons, String.append_empty]

theorem u3_test_usage (p t tail : String) (h : " [-options]... infile...\n" ++ t = tail) :
    "" ++ ("--------------------------------------------------------------------------------" ++ "\n") ++ ("Usage: " ++ p ++ " [-options]... infile..." ++ "\n") ++ t = "--------------------------------------------------------------------------------\nUsage: " ++ p ++ tail := by
  have e1 : "--------------------------------------------------------------------------------\nUsage: " = "--------------------------------------------------------------------------------" ++ "\n" ++ "Usage: " := by decide +kernel
  have e2 : " [-options]... infile...\n" = " [-options]... infile..." ++ "\n" := by decide +kernel
  rw [← h, e1, e2, String.empty_append]
  simp only [String.append_assoc]

/-- The lines of the usage after the two first. -/
def u3_usage_lines : List String := [
  "--------------------------------------------------------------------------------",
  "Options:",
  "--------------------------------------------------------------------------------",
  "    -h                Help: print this usage information",
  "    -o /path/to/file  Specify output file name",
  "    -v                Verbose: Provide non-essential informational output.",
  "                      Repeat -v for more verbosity (e.g. -vv)",
  "    -q                Quiet: Opposite of verbose. In quiet mode not even errors",
  "                      are reported. Only interaction is through the return code",
  "                      (0 on success, non-zero indicates number of FAILED tests)",
  "    -l                List the PROJ internal system error codes",
  "--------------------------------------------------------------------------------",
  "Long Options:",
  "--------------------------------------------------------------------------------",
  "    --output          Alias for -o",
  "    --verbose         Alias for -v",
  "    --help            Alias for -h",
  "    --list            Alias for -l",
  "    --version         Print version number",
  "--------------------------------------------------------------------------------",
  "Examples:",
  "--------------------------------------------------------------------------------",
  "1. Run all tests in file \"corner-cases.gie\", providing much extra information",
  "       gie -vvvv corner-cases.gie",
  "2. Run all tests in files \"foo\" and \"bar\", providing info on failures only",
  "       gie foo bar",
  "--------------------------------------------------------------------------------"]

/-- The usage: the name of the program stands in the second line, the other lines are the same for all; each one ends with an end of line. -/
theorem u3_usage (program : String) : Gen.bin.gie.usage (α := α) program =
    "--------------------------------------------------------------------------------\nUsage: " ++ program ++ (" [-options]... infile...\n" ++ (u3_usage_lines.map (· ++ "\n")).foldl (· ++ ·) "") := by
  unfold Gen.bin.gie.usage
  have r : Rs.repeatS "-" 80 = "--------------------------------------------------------------------------------" := by decide +kernel
  rw [r]
  dsimp only
  rw [List.map_toArray, u3_test_glue]
  simp only [List.map_cons, List.map_nil]
  rw [List.foldl_cons, List.foldl_cons, u3_test_join]
  unfold u3_usage_lines
  simp only [List.map_cons, List.map_nil]
  exact u3_test_usage program _ _ rfl

end ProjModel.U3GieText

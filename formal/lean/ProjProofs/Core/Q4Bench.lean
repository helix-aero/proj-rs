import ProjProofs.Reals
import ProjModel.Gen.ported

/-! # The definitions the benches run -/

namespace ProjModel.Q4Bench

variable {α : Type} [Num α]

/-- The definition a bench runs for the operation NAME starts with the word `+proj=NAME`; only `nkg`, a chain of the database, is a URN. -/
theorem q4_bench_definition (name : String) (h : name ≠ "nkg") :
    ("+proj=" ++ name ++ " ").toList <+: (Gen.ported.bench_definition (α := α) name ++ " ").toList := by
  unfold Gen.ported.bench_definition
  split
  all_goals first
    | exact absurd rfl h
    | simp [-String.reduceAppend]

end ProjModel.Q4Bench

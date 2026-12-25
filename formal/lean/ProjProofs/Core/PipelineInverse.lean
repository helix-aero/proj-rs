import ProjProofs.Core.PipelineRules

/-! # `iso19111::pipeline`: what `Pipeline::inverse` runs -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.pipeline.rules

open LotC

variable {P : Type}

def has (k : String) (s : Step) : Bool := s.params.any fun p => decide (p.key = k)

/-- One step in a pipeline that runs forward, as `pipeline.cpp` and `engine.rs` do it: `f` is the operation, `g` its inverse,
`+omit_fwd` skips it. -/
def ahead (f g : String → Array Param → P → P) (s : Step) (q : P) : P :=
  if has "omit_fwd" s = true then q else if s.inverted = true then g s.name s.params q else f s.name s.params q
/-- The same step in a pipeline that runs backward: `+omit_inv` skips it. -/
def back (f g : String → Array Param → P → P) (s : Step) (q : P) : P :=
  if has "omit_inv" s = true then q else if s.inverted = true then f s.name s.params q else g s.name s.params q

/-- Without `+omit_fwd` and `+omit_inv`, the inverse of a pipeline run forward is the pipeline run backward. -/
theorem Pipeline.inverse_runs_back (f g : String → Array Param → P → P)
    (h1 : ∀ ps, f "pop" ps = g "push" ps) (h2 : ∀ ps, f "push" ps = g "pop" ps) (p : Pipeline)
    (h : ∀ s ∈ p.steps, has "omit_fwd" s = false ∧ has "omit_inv" s = false) (q : P) :
    run (ahead f g) (Pipeline.inverse (α := ℝ) p).steps q = p.steps.toList.reverse.foldl (fun q s => back f g s q) q := by
  obtain ⟨⟨steps⟩⟩ := p
  unfold Pipeline.inverse run
  simp only [Array.toList_map, Array.toList_reverse, List.foldl_map]
  have hr : ∀ s ∈ steps.reverse, has "omit_fwd" s = false ∧ has "omit_inv" s = false := fun s hs => h s (by simpa using hs)
  revert q
  generalize steps.reverse = l at hr
  induction l with
  | nil => intro q; rfl
  | cons s l ih =>
    intro q
    rw [List.foldl_cons, List.foldl_cons, ih fun s hs => hr s (List.mem_cons_of_mem _ hs)]
    congr 1
    obtain ⟨o1, o2⟩ := hr s (by simp)
    obtain ⟨n, i, ps⟩ := s
    have o1' (n' : String) (i' : Bool) : has "omit_fwd" ⟨n', i', ps⟩ = false := o1
    simp only [back, o2, id_run, id_pure, Bool.false_eq_true, ite_false]
    by_cases c1 : n = "push"
    · subst c1; cases i <;> simp [ahead, o1', h1]
    · by_cases c2 : n = "pop"
      · subst c2; cases i <;> simp [ahead, o1', h2]
      · have m : (match n with | "push" | "pop" => true | _ => false) = false := by split <;> simp_all
        cases i <;> simp [ahead, o1', m]

/-- With `+omit_inv` it is wrong: a step that the pipeline skips on its way back is run by the inverse. PROJ swaps the two flags
(`PROJStringFormatter::stopInversion`), and `stop_inversion` of the port too, but not `Pipeline::inverse`. -/
theorem Pipeline.inverse_runs_omitted (f g : String → Array Param → P → P) (n : String) (ps : Array Param) (h1 : n ≠ "push") (h2 : n ≠ "pop")
    (h3 : ps.any (fun p => decide (p.key = "omit_fwd")) = false) (h4 : ps.any (fun p => decide (p.key = "omit_inv")) = true) (q : P) :
    back f g ⟨n, false, ps⟩ q = q ∧ run (ahead f g) (Pipeline.inverse (α := ℝ) ⟨#[⟨n, false, ps⟩]⟩).steps q = g n ps q := by
  have m : (match n with | "push" | "pop" => true | _ => false) = false := by split <;> simp_all
  constructor
  · have o : has "omit_inv" ⟨n, false, ps⟩ = true := h4
    simp [back, o]
  · have o : has "omit_fwd" ⟨n, true, ps⟩ = false := h3
    simp [Pipeline.inverse, run, ahead, o, m, id_run, id_pure]

/-- And with `+omit_fwd` the inverse skips the step that the way back runs. -/
theorem Pipeline.inverse_skips_omitted (f g : String → Array Param → P → P) (n : String) (ps : Array Param) (h1 : n ≠ "push") (h2 : n ≠ "pop")
    (h3 : ps.any (fun p => decide (p.key = "omit_fwd")) = true) (h4 : ps.any (fun p => decide (p.key = "omit_inv")) = false) (q : P) :
    back f g ⟨n, false, ps⟩ q = g n ps q ∧ run (ahead f g) (Pipeline.inverse (α := ℝ) ⟨#[⟨n, false, ps⟩]⟩).steps q = q := by
  have m : (match n with | "push" | "pop" => true | _ => false) = false := by split <;> simp_all
  constructor
  · have o : has "omit_inv" ⟨n, false, ps⟩ = false := h4
    simp [back, o]
  · have o : has "omit_fwd" ⟨n, true, ps⟩ = true := h3
    simp [Pipeline.inverse, run, ahead, o, m, id_run, id_pure]

end ProjModel.Gen.iso19111.pipeline.rules

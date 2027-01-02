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

/-- The flags, written as PROJ writes them, without a value, change places. -/
theorem has_swapParam (n n' : String) (i i' : Bool) (ps : Array Param) (hv : ∀ p ∈ ps, p.key = "omit_fwd" ∨ p.key = "omit_inv" → p.value = "") :
    has "omit_fwd" ⟨n, i, ps.map swapParam⟩ = has "omit_inv" ⟨n', i', ps⟩ := by
  unfold has
  rw [Bool.eq_iff_iff, Array.any_eq_true', Array.any_eq_true']
  have key (p : Param) (hp : p ∈ ps) : (swapParam p).key = "omit_fwd" ↔ p.key = "omit_inv" := by
    obtain ⟨k, v⟩ := p
    have hv := hv _ hp
    simp only at hv
    unfold swapParam Param.is
    by_cases h1 : k = "omit_fwd"
    · subst h1; have := hv (Or.inl rfl); subst this; decide
    · by_cases h2 : k = "omit_inv"
      · subst h2; have := hv (Or.inr rfl); subst this; decide
      · simp [h1, h2]
  constructor
  · rintro ⟨q, hq, e⟩
    obtain ⟨p, hp, rfl⟩ := Array.mem_map.mp hq
    exact ⟨p, hp, by simpa using (key p hp).mp (by simpa using e)⟩
  · rintro ⟨p, hp, e⟩
    exact ⟨_, Array.mem_map.mpr ⟨p, hp, rfl⟩, by simpa using (key p hp).mpr (by simpa using e)⟩

/-- The inverse of a pipeline run forward is the pipeline run backward, a step skipped in one direction included. `f` and `g` do
not read the two flags (`h0`); the flags have no value (`hv`). -/
theorem Pipeline.inverse_runs_back (f g : String → Array Param → P → P)
    (h0 : ∀ n ps, f n (ps.map swapParam) = f n ps ∧ g n (ps.map swapParam) = g n ps)
    (h1 : ∀ ps, f "pop" ps = g "push" ps) (h2 : ∀ ps, f "push" ps = g "pop" ps) (p : Pipeline)
    (hv : ∀ s ∈ p.steps, ∀ p ∈ s.params, p.key = "omit_fwd" ∨ p.key = "omit_inv" → p.value = "") (q : P) :
    run (ahead f g) (Pipeline.inverse (α := ℝ) p).steps q = p.steps.toList.reverse.foldl (fun q s => back f g s q) q := by
  obtain ⟨⟨steps⟩⟩ := p
  rw [Pipeline.inverse_eq]
  unfold run
  simp only [Array.toList_map, Array.toList_reverse, List.foldl_map]
  have hr : ∀ s ∈ steps.reverse, ∀ p ∈ s.params, p.key = "omit_fwd" ∨ p.key = "omit_inv" → p.value = "" :=
    fun s hs => hv s (by simpa using hs)
  revert q
  generalize steps.reverse = l at hr
  induction l with
  | nil => intro q; rfl
  | cons s l ih =>
    intro q
    rw [List.foldl_cons, List.foldl_cons, ih fun s hs => hr s (List.mem_cons_of_mem _ hs)]
    congr 1
    have o := fun n' i' => has_swapParam n' s.name i' s.inverted s.params (hr s (by simp))
    obtain ⟨n, i, ps⟩ := s
    simp only at o
    unfold invertStep
    by_cases c1 : n = "push"
    · subst c1; cases i <;> simp [ahead, back, o, h0, h1]
    · by_cases c2 : n = "pop"
      · subst c2; cases i <;> simp [ahead, back, o, h0, h2]
      · cases i <;> simp [ahead, back, o, h0, c1, c2]

end ProjModel.Gen.iso19111.pipeline.rules

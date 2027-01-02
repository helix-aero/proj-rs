import ProjProofs.Core.PipeText
import ProjProofs.Core.PipeTextInvert
import ProjProofs.Core.PipelineInverse

/-! # Write a pipeline, read it back, run it: the inverse keeps undoing the pipeline through the text -/

set_option linter.unusedSimpArgs false

namespace ProjProofs.PipeFull
open ProjModel ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.pipeline.rules LotC
open ProjProofs.PipeText ProjProofs.PipeInv

variable {P : Type}

/-- The text of these steps on one line, as the formatter writes it. -/
noncomputable def textOf (steps : Array Step) : String :=
  PipelineFormatter.render (α := ℝ) ({ (default : PipelineFormatter) with steps := steps }) .Single

/-- `omit_fwd` and `omit_inv` have no value. -/
def Bare (s : Step) : Prop := ∀ p ∈ s.params, p.key = "omit_fwd" ∨ p.key = "omit_inv" → p.value = ""

private theorem swap_cases (p : Param) : swapParam p = p ∨
    (p.value = "" ∧ (p.key = "omit_fwd" ∧ swapParam p = { p with key := "omit_inv" } ∨
      p.key = "omit_inv" ∧ swapParam p = { p with key := "omit_fwd" })) := by
  obtain ⟨k, v⟩ := p
  unfold swapParam Param.is
  by_cases h1 : k = "omit_fwd" ∧ v = ""
  · obtain ⟨rfl, rfl⟩ := h1
    right; refine ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩; simp
  · by_cases h2 : k = "omit_inv" ∧ v = ""
    · obtain ⟨rfl, rfl⟩ := h2
      right; refine ⟨rfl, Or.inr ⟨rfl, ?_⟩⟩; simp
    · left; simp [h1, h2]

/-- Exchanging the two flags leaves a readable step readable. -/
theorem swapped_readable (s : Step) (n : String) (i : Bool) (h : Ok s) (hc : Clean s)
    (hn : n ≠ "" ∧ n ≠ "pipeline" ∧ NoWs n.toList) :
    Ok ⟨n, i, s.params.map swapParam⟩ ∧ Clean ⟨n, i, s.params.map swapParam⟩ := by
  have lit : ∀ t : String, t.toList.all (fun c => !Rs.isWs c) = true → NoWs t.toList := fun t ht c hc => by
    simpa using List.all_eq_true.mp ht c hc
  have one : ∀ p ∈ s.params.toList,
      ('=' ∉ (swapParam p).key.toList ∧ tok (swapParam p) ≠ "step" ∧ tok (swapParam p) ≠ "inv" ∧
        tok (swapParam p) ≠ "proj=pipeline") ∧ NoWs (swapParam p).key.toList ∧ NoWs (swapParam p).value.toList := by
    intro p hp
    rcases swap_cases p with e | ⟨v, ⟨_, e⟩ | ⟨_, e⟩⟩
    · rw [e]; exact ⟨h.2.2 p hp, hc.2 p hp⟩
    · rw [e]
      refine ⟨?_, lit "omit_inv" (by decide), (hc.2 p hp).2⟩
      simp only [tok, v]
      decide
    · rw [e]
      refine ⟨?_, lit "omit_fwd" (by decide), (hc.2 p hp).2⟩
      simp only [tok, v]
      decide
  refine ⟨⟨hn.1, hn.2.1, fun p hp => ?_⟩, hn.2.2, fun p hp => ?_⟩
  all_goals
    simp only [Array.toList_map, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
  exacts [(one q hq).1, (one q hq).2]

theorem invert_readable (s : Step) (h : Ok s) (hc : Clean s) : Ok (invertStep s) ∧ Clean (invertStep s) := by
  have lit : ∀ t : String, t.toList.all (fun c => !Rs.isWs c) = true → NoWs t.toList := fun t ht c hc => by
    simpa using List.all_eq_true.mp ht c hc
  unfold invertStep
  split
  · refine swapped_readable s _ _ h hc ?_
    split
    · exact ⟨by decide, by decide, lit _ (by decide)⟩
    · exact ⟨by decide, by decide, lit _ (by decide)⟩
  · exact swapped_readable s _ _ h hc ⟨h.1, h.2.1, hc.1⟩

/-- **Write the inverse, read it, run it**: the text of `inverse(p)` reads back as `inverse(p)`, and running what was
read is running `p` backward, `+omit_inv` steps skipped. `p` has readable steps without white space, the inverse needs a
pipeline or has two steps; `f` and `g` do not read the two flags and take push and pop as each other's inverse. -/
theorem written_inverse_runs_back (f g : String → Array Param → P → P)
    (h0 : ∀ n ps, f n (ps.map swapParam) = f n ps ∧ g n (ps.map swapParam) = g n ps)
    (h1 : ∀ ps, f "pop" ps = g "push" ps) (h2 : ∀ ps, f "push" ps = g "pop" ps) (p : Pipeline)
    (hr : ∀ s ∈ p.steps, Ok s ∧ Clean s ∧ Bare s)
    (hm : Int.ofNat (Pipeline.inverse (α := ℝ) p).steps.size > 1 ∨
      (Option.map (needs_pipeline (α := ℝ)) (Rs.getO (Pipeline.inverse (α := ℝ) p).steps 0)).getD false = true)
    (q : P) :
    run (ahead f g) (Pipeline.parse (α := ℝ) (textOf (Pipeline.inverse (α := ℝ) p).steps)).steps q =
      p.steps.toList.reverse.foldl (fun q s => back f g s q) q := by
  have hread : ∀ s ∈ (Pipeline.inverse (α := ℝ) p).steps, Ok s ∧ Clean s := by
    intro s hs
    rw [Pipeline.inverse_eq] at hs
    obtain ⟨t, ht, rfl⟩ := Array.mem_map.mp hs
    have := hr t (by simpa using ht)
    exact invert_readable t this.1 this.2.1
  unfold textOf
  rw [parse_render_pipeline _ hread hm]
  exact Pipeline.inverse_runs_back f g h0 h1 h2 p (fun s hs => (hr s hs).2.2) q

/-- **Round trip through the text**: with no `omit_fwd`/`omit_inv` and operations that `g` undoes, running `p` and
then what is read from the text of its inverse gives the point back. -/
theorem written_inverse_undoes (f g : String → Array Param → P → P)
    (h0 : ∀ n ps, f n (ps.map swapParam) = f n ps ∧ g n (ps.map swapParam) = g n ps)
    (h1 : ∀ ps, f "pop" ps = g "push" ps) (h2 : ∀ ps, f "push" ps = g "pop" ps)
    (hfg : ∀ n ps q, g n ps (f n ps q) = q ∧ f n ps (g n ps q) = q) (p : Pipeline)
    (hr : ∀ s ∈ p.steps, Ok s ∧ Clean s ∧ has "omit_fwd" s = false ∧ has "omit_inv" s = false)
    (hm : Int.ofNat (Pipeline.inverse (α := ℝ) p).steps.size > 1 ∨
      (Option.map (needs_pipeline (α := ℝ)) (Rs.getO (Pipeline.inverse (α := ℝ) p).steps 0)).getD false = true)
    (q : P) :
    run (ahead f g) (Pipeline.parse (α := ℝ) (textOf (Pipeline.inverse (α := ℝ) p).steps)).steps
      (run (ahead f g) p.steps q) = q := by
  have hb : ∀ s ∈ p.steps, Bare s := by
    intro s hs x hx hk
    have h := hr s hs
    unfold has at h
    rcases hk with hk | hk
    · have := Array.any_eq_false'.mp h.2.2.1 x hx
      simp [hk] at this
    · have := Array.any_eq_false'.mp h.2.2.2 x hx
      simp [hk] at this
  rw [written_inverse_runs_back f g h0 h1 h2 p (fun s hs => ⟨(hr s hs).1, (hr s hs).2.1, hb s hs⟩) hm]
  unfold run
  have key : ∀ l : List Step, (∀ s ∈ l, has "omit_fwd" s = false ∧ has "omit_inv" s = false) → ∀ q : P,
      l.reverse.foldl (fun q s => back f g s q) (l.foldl (fun p s => ahead f g s p) q) = q := by
    intro l
    induction l with
    | nil => intro _ q; rfl
    | cons s l ih =>
      intro h q
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons (a := s) (l := l)]
      rw [ih fun t ht => h t (by simp [ht])]
      have := h s (by simp)
      simp only [List.foldl_cons, List.foldl_nil, back, ahead, this.1, this.2, Bool.false_eq_true, ↓reduceIte]
      split
      · exact (hfg _ _ _).2
      · exact (hfg _ _ _).1
  exact key _ (fun s hs => (hr s (by simpa using hs)).2.2) q

/-! ## A chain built by the formatter inside `start_inversion` / `stop_inversion` -/

/-- `add_step`, then `add_param` for each pair, for each step asked for. -/
noncomputable def build (f : PipelineFormatter) (specs : List (String × List (String × String))) :
    PipelineFormatter :=
  specs.foldl (fun f sp => sp.2.foldl (fun f kv => PipelineFormatter.add_param (α := ℝ) f kv.1 kv.2)
    (PipelineFormatter.add_step (α := ℝ) f sp.1)) f

def stepOf (sp : String × List (String × String)) : Step :=
  ⟨sp.1, false, (sp.2.map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩

theorem build_eq (specs : List (String × List (String × String))) (f : PipelineFormatter) :
    build f specs = { f with steps := f.steps ++ (specs.map stepOf).toArray } := by
  induction specs generalizing f with
  | nil => simp [build]
  | cons sp l ih =>
    unfold build at ih ⊢
    rw [List.foldl_cons, add_step_params, ih]
    congr 1
    apply Array.toList_inj.mp
    simp [stepOf]

/-- **Built forward, written, read**: the steps asked of the formatter are read back, names, parameters and order. -/
theorem built_read_back (specs : List (String × List (String × String)))
    (h : ∀ s ∈ specs.map stepOf, Ok s ∧ Clean s) (hl : 1 < specs.length) :
    Pipeline.parse (α := ℝ) (PipelineFormatter.render (α := ℝ) (build default specs) .Single) =
      ⟨(specs.map stepOf).toArray⟩ := by
  have e : build default specs = { (default : PipelineFormatter) with steps := (specs.map stepOf).toArray } := by
    rw [build_eq]
    congr 1
    exact Array.empty_append
  rw [e]
  refine parse_render_pipeline _ (fun s hs => h s (by simpa using hs)) (Or.inl ?_)
  simpa using Int.ofNat_lt.mpr hl

/-- **Built inverted, written, read, run**: a chain added between `start_inversion` and `stop_inversion` is read from
its text as the steps reversed and inverted, and running it is running the chain asked for backward. No condition on
push and pop. `f` and `g` do not read the two flags; the steps are readable, without white space, flags without value. -/
theorem built_inverted_runs_back (f g : String → Array Param → P → P)
    (h0 : ∀ n ps, f n (ps.map swapParam) = f n ps ∧ g n (ps.map swapParam) = g n ps)
    (specs : List (String × List (String × String))) (hr : ∀ s ∈ specs.map stepOf, Ok s ∧ Clean s ∧ Bare s)
    (hne : specs ≠ []) (q : P) :
    run (ahead f g) (Pipeline.parse (α := ℝ) (PipelineFormatter.render (α := ℝ)
        (PipelineFormatter.stop_inversion (α := ℝ)
          (build (PipelineFormatter.start_inversion (α := ℝ) default) specs)) .Single)).steps q =
      (specs.map stepOf).reverse.foldl (fun q s => back f g s q) q := by
  have e : PipelineFormatter.stop_inversion (α := ℝ)
      (build (PipelineFormatter.start_inversion (α := ℝ) default) specs) =
      { (default : PipelineFormatter) with steps := (((specs.map stepOf).toArray.map flip).reverse) } := by
    rw [stop_inversion_eq _ #[] (specs.map stepOf).toArray #[]]
    · rw [build_eq, start_inversion_eq]
      congr 1
      exact Array.empty_append
    · rw [build_eq]; rfl
    · rw [build_eq]; rfl
  have hread : ∀ s ∈ ((specs.map stepOf).toArray.map flip).reverse, Ok s ∧ Clean s := by
    intro s hs
    rw [Array.mem_reverse] at hs
    obtain ⟨t, ht, rfl⟩ := Array.mem_map.mp hs
    have := hr t (by simpa using ht)
    exact swapped_readable t _ _ this.1 this.2.1 ⟨this.1.1, this.1.2.1, this.2.1.1⟩
  have hm : Int.ofNat (((specs.map stepOf).toArray.map flip).reverse).size > 1 ∨
      (Option.map (needs_pipeline (α := ℝ)) (Rs.getO (((specs.map stepOf).toArray.map flip).reverse) 0)).getD false
        = true := by
    right
    have hpos : 0 < (((specs.map stepOf).toArray.map flip).reverse).size := by
      simpa using List.length_pos_iff.mpr hne
    have g0 : Rs.getO (((specs.map stepOf).toArray.map flip).reverse) 0 =
        some ((((specs.map stepOf).toArray.map flip).reverse)[0]'hpos) :=
      Array.getElem?_eq_getElem hpos
    have hinv : (((specs.map stepOf).toArray.map flip).reverse)[0].inverted = true := by
      have hmem := Array.getElem_mem hpos
      rw [Array.mem_reverse] at hmem
      obtain ⟨t, ht, e⟩ := Array.mem_map.mp hmem
      obtain ⟨sp, _, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp ht)
      rw [← e]; rfl
    rw [g0, Option.map_some, Option.getD_some]
    unfold needs_pipeline
    rw [hinv, Bool.true_or]
  rw [e, parse_render_pipeline _ hread hm]
  unfold run
  simp only [Array.toList_reverse, Array.toList_map, List.toList_toArray]
  have key : ∀ l : List Step, (∀ s ∈ l, Bare s) → ∀ q : P,
      (l.map flip).foldl (fun p s => ahead f g s p) q = l.foldl (fun q s => back f g s q) q := by
    intro l
    induction l with
    | nil => intro _ q; rfl
    | cons s l ih =>
      intro h q
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih fun t ht => h t (by simp [ht])]
      congr 1
      have o := has_swapParam s.name s.name (!s.inverted) s.inverted s.params (h s (by simp))
      obtain ⟨n, i, ps⟩ := s
      simp only at o
      cases i <;> simp only [Bool.not_false, Bool.not_true] at o <;> simp [PipeInv.flip, ahead, back, o, h0]
  rw [← List.map_reverse]
  exact key _ (fun s hs => (hr s (by simpa using hs)).2.2) q

end ProjProofs.PipeFull

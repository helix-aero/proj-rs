import ProjProofs.Core.PipelineGrids
import ProjProofs.Core.PipelineFinish

/-! # `iso19111::pipeline`: the four passes together keep what a chain does -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.N8PipeWhole

open ProjModel LotC Gen.iso19111.pipeline Gen.iso19111.pipeline.rules

/-- A step for which every rule keeps the numbers: not `pop`, `cart` nor `helmert`, not `axis=swu`, and no `+inv` on a `push`,
a `unitconvert` or a `set`. -/
def Direct (s : Step) : Prop :=
  s.name ≠ "pop" ∧ s.name ≠ "cart" ∧ s.name ≠ "helmert" ∧ Rs.getO s.params 0 ≠ some ⟨"axis", "swu"⟩ ∧
    (s.name = "push" ∨ s.name = "unitconvert" ∨ s.name = "set" → s.inverted = false)

/-- A chain of at most `n` such steps. -/
def Chain (n : ℕ) (a : Array Step) : Prop := a.size ≤ n ∧ ∀ s ∈ a, Direct s

theorem direct_default : Direct default := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem Chain.idx {n : ℕ} {a : Array Step} (h : Chain n a) (k : ℤ) : Direct (Rs.idx a k) := by
  unfold Rs.idx Array.getD
  split
  · exact h.2 _ (Array.getElem_mem _)
  · exact direct_default

theorem Chain.erase {n : ℕ} {a : Array Step} (h : Chain n a) (k : ℕ) : Chain n (a.eraseIdxIfInBounds k) := by
  unfold Array.eraseIdxIfInBounds
  split
  · exact ⟨by have := h.1; simp; omega, fun s hs => h.2 s (Array.mem_of_mem_eraseIdx hs)⟩
  · exact h

theorem Chain.set {n : ℕ} {a : Array Step} (h : Chain n a) (k : ℤ) (v : Step) (hv : Direct v) : Chain n (Rs.setIdx a k v) := by
  refine ⟨by simpa [Rs.setIdx] using h.1, fun s hs => ?_⟩
  rcases Array.mem_or_eq_of_mem_setIfInBounds hs with g | rfl
  · exact h.2 s g
  · exact hv

theorem of_slice {a : Array Step} {i j : ℤ} {s : Step} (h : s ∈ Rs.slice a i j) : s ∈ a := by
  unfold Rs.slice at h
  rw [← Array.mem_toList_iff, Array.toList_extract, List.extract_eq_take_drop] at h
  exact Array.mem_toList_iff.1 (List.mem_of_mem_drop (List.mem_of_mem_take h))

theorem Chain.delete {n : ℕ} {a : Array Step} (h : Chain n a) (k : ℤ) : Chain n (delete_pair (α := ℝ) a k).2 := by
  unfold delete_pair
  dsimp only [id_run, id_pure]
  have e : ((k + 1) + 1).toNat ≥ k.toNat := by omega
  refine ⟨by have := h.1; simp [Rs.slice]; omega, fun s hs => ?_⟩
  rcases Array.mem_append.1 hs with g | g
  · exact h.2 s (of_slice g)
  · exact h.2 s (of_slice g)

theorem Direct.params {s : Step} (h : Direct s) (p : Array Param) (hp : Rs.getO p 0 ≠ some ⟨"axis", "swu"⟩) : Direct { s with params := p } :=
  ⟨h.1, h.2.1, h.2.2.1, hp, h.2.2.2.2⟩

theorem Direct.forward {s : Step} (h : Direct s) : Direct { s with inverted := false } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => rfl⟩

theorem order_value (p : Array Param) (v : String) (hv : v ≠ "swu") :
    Rs.getO (Rs.setIdx p 0 { (Rs.idx p 0) with value := v }) 0 ≠ some ⟨"axis", "swu"⟩ := by
  unfold Rs.getO Rs.setIdx
  intro h
  rw [show (0 : ℤ).toNat = 0 from rfl, Array.getElem?_setIfInBounds_self] at h
  split at h
  · simp only [Option.some.injEq, Param.mk.injEq] at h
    exact hv h.2
  · cases h

theorem Chain.merge {n : ℕ} {a : Array Step} (h : Chain n a) (k : ℤ) (m : Array Param) (hm : Rs.getO m 0 ≠ some ⟨"axis", "swu"⟩) :
    Chain n (merge_into_cur (α := ℝ) a k m).2 := by
  unfold merge_into_cur
  dsimp only [id_run, id_pure]
  exact (h.set _ _ ((h.idx _).params m hm)).erase _

theorem Chain.z_only {n : ℕ} {a : Array Step} (h : Chain n a) (k : ℤ) (i o : String) : Chain n (keep_z_only (α := ℝ) a k i o).2 := by
  unfold keep_z_only
  dsimp only [id_run, id_pure]
  split
  · exact h.delete k
  · exact h.merge _ _ (by simp [Rs.getO])

theorem Chain.unit_merge {n : ℕ} {a : Array Step} (h : Chain n a) (k : ℤ) : Chain n (unitconvert_merge (α := ℝ) a k).2 := by
  unfold unitconvert_merge
  dsimp only [id_run, id_pure]
  repeat' split
  all_goals first
    | exact h
    | exact h.z_only _ _ _
    | exact h.merge _ _ (by simp [Rs.getO])

theorem Chain.unit {n : ℕ} {a : Array Step} (h : Chain n a) (k : ℤ) : Chain n (unitconvert_rewrite (α := ℝ) a k).2 := by
  unfold unitconvert_rewrite
  dsimp only [id_run, id_pure]
  repeat' split
  all_goals first
    | exact h
    | exact h.delete _
    | exact h.unit_merge _

/-- What a rule leaves is such a chain. -/
def Good (n : ℕ) (r : Option ℤ × Array Step) : Prop := Chain n r.2

set_option maxHeartbeats 1000000 in
/-- A rule on two neighbours brings no step of a new kind, and no step more. -/
theorem Chain.adjacent {n : ℕ} {a : Array Step} (h : Chain n a) (k : ℤ) : Good n (adjacent_rule (α := ℝ) a k) := by
  unfold adjacent_rule
  simp only [id_run, id_pure]
  refine on_ite (Good n) (fun _ => h.erase _) (fun _ => ?_)
  have hu := h.unit k
  generalize unitconvert_rewrite (α := ℝ) a k = r at hu ⊢
  obtain ⟨m, b⟩ := r
  dsimp only at hu
  have q := (hu.idx k).2.2.1
  clear h
  cases m with
  | some _ => exact hu
  | none =>
  dsimp only
  repeat' with_reducible refine on_ite (Good n) (fun c => ?_) (fun _ => ?_)
  all_goals try first | exact absurd c.1.1.2 q | exact absurd c.1.1.1.2 q
  all_goals unfold Good
  all_goals dsimp only
  all_goals first
    | with_reducible exact hu
    | with_reducible exact hu.delete _
    | with_reducible exact hu.erase _
    | with_reducible exact (hu.erase _).erase _
    | with_reducible exact (hu.set _ _ (hu.idx _)).set _ _ (hu.idx _)
    | with_reducible exact Chain.erase (Chain.set (hu.set _ _ (hu.idx _).forward) _ _
        (((hu.set _ _ (hu.idx _).forward).idx _).params _ (order_value _ _ (by decide)))) _

theorem Chain.noops (f : PipelineFormatter) (n : ℕ) (hn : n < 200000) (h : Chain n f.steps) : Chain n (f.drop_noops (α := ℝ)).steps := by
  unfold PipelineFormatter.drop_noops
  simp only [id_run, id_pure]
  refine while_inv Rs.loopFuel (f, (0 : ℤ)) _ (fun s => Chain n s.1.steps ∧ 0 ≤ s.2 ∧ s.2 ≤ s.1.steps.size)
    (fun s => Chain n s.1.steps) (fun s => (2 * (s.1.steps.size : ℤ) - s.2).toNat)
    ⟨h, le_rfl, by simp⟩ (by have := h.1; simp only [Rs.loopFuel]; omega) ?_
  rintro - ⟨g, i⟩ ⟨hg, h0, h1⟩
  dsimp only at hg h0 h1 ⊢
  by_cases c : i < Int.ofNat g.steps.size
  swap
  · exact Or.inl ⟨(g, i), ite_eq_left c, hg⟩
  rw [ite_eq_right (not_not.mpr c)]
  have c' : i < (g.steps.size : ℤ) := c
  have ki := hg.idx i
  refine on_ite (fun r => (∃ s' : PipelineFormatter × ℤ, r = ForInStep.done s' ∧ Chain n s'.1.steps) ∨ ∃ s' : PipelineFormatter × ℤ, r = ForInStep.yield s' ∧
      (Chain n s'.1.steps ∧ 0 ≤ s'.2 ∧ s'.2 ≤ s'.1.steps.size) ∧ (2 * (s'.1.steps.size : ℤ) - s'.2).toNat < (2 * (g.steps.size : ℤ) - i).toNat) (fun _ => ?_) (fun _ => ?_)
  · refine Or.inr ⟨_, rfl, ⟨hg.erase _, h0, ?_⟩, ?_⟩ <;>
      simp only [Array.eraseIdxIfInBounds, show i.toNat < g.steps.size by omega, dite_true, Array.size_eraseIdx] <;> omega
  · rw [ite_eq_right (fun g' => by have := ki.2.2.2.2 (Or.inl g'.2); rw [this] at g'; exact absurd g'.1 (by decide)), ite_eq_right (fun g' => ki.1 g'.2)]
    exact Or.inr ⟨_, rfl, ⟨hg, by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩

theorem Direct.normal {s : Step} (h : Direct s) (hi : s.inverted = true) : Direct (normalize_inverse (α := ℝ) s) := by
  have nu : s.name ≠ "unitconvert" := fun g => by have := h.2.2.2.2 (Or.inr (Or.inl g)); rw [hi] at this; cases this
  have ns : s.name ≠ "set" := fun g => by have := h.2.2.2.2 (Or.inr (Or.inr g)); rw [hi] at this; cases this
  obtain ⟨m, i, ps⟩ := s
  unfold normalize_inverse
  simp only [id_run, id_pure]
  by_cases c : m = "axisswap"
  · subst c
    repeat' split
    all_goals first
      | exact h
      | exact h.forward
      | exact h.forward.params _ (order_value _ _ (by decide))
  · split
    · exact absurd rfl c
    · exact h

theorem Chain.normal (f : PipelineFormatter) (n : ℕ) (h : Chain n f.steps) : Chain n (f.normalize_inverses (α := ℝ)).steps := by
  unfold PipelineFormatter.normalize_inverses
  refine range_inv 0 _ (Int.natCast_nonneg _) _ _ (fun _ (g : PipelineFormatter) => Chain n g.steps) (fun (g : PipelineFormatter) => Chain n g.steps) h (fun _ h => h) ?_
  intro i g _ _ hg
  dsimp only
  by_cases c : (Rs.idx g.steps i).inverted = true
  · exact Or.inr ⟨_, ite_eq_right (not_not.mpr c), hg.set _ _ ((hg.idx _).normal c)⟩
  · exact Or.inr ⟨_, ite_eq_left c, hg⟩

theorem loop_keeps {σ : Type} (n : ℕ) (init : σ) (f : ℕ → σ → Id (ForInStep σ)) (P : σ → Prop) (h0 : P init)
    (step : ∀ i s, P s → (∃ s', f i s = .done s' ∧ P s') ∨ (∃ s', f i s = .yield s' ∧ P s')) : P (Id.run (forIn [0:n] init f)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = l
  induction l generalizing init with
  | nil => exact h0
  | cons a l ih =>
    rw [List.forIn_cons]
    rcases step a init h0 with ⟨s', e, h⟩ | ⟨s', e, h⟩
    · rw [e]; exact h
    · rw [e]; exact ih s' h

theorem Chain.merged (f : PipelineFormatter) (n : ℕ) (h : Chain n f.steps) : Chain n (f.merge_adjacent (α := ℝ)).steps := by
  unfold PipelineFormatter.merge_adjacent
  simp only [id_run, id_pure]
  refine loop_keeps Rs.loopFuel (f, (1 : ℤ)) _ (fun s => Chain n s.1.steps) h ?_
  rintro - ⟨g, k⟩ hg
  dsimp only at hg ⊢
  by_cases c : k < Int.ofNat g.steps.size
  · rw [ite_eq_right (not_not.mpr c)]
    have ha : Chain n (adjacent_rule (α := ℝ) g.steps k).2 := hg.adjacent k
    cases (adjacent_rule (α := ℝ) g.steps k).1 with
    | some _ => exact Or.inr ⟨_, rfl, ha⟩
    | none => exact Or.inr ⟨_, rfl, ha⟩
  · exact Or.inl ⟨(g, k), ite_eq_left c, hg⟩

/-- The whole of `finish_layout`, for a chain of fewer than 200000 steps without `pop`, `cart`, `helmert` nor `axis=swu`, whose
`push`, `unitconvert` and `set` have no `+inv`, and whose `noop` steps have no parameter: what is written is a chain that does
to every point what the chain given does. The other steps are free, inverted or not. `Meaning`, `Plainly` and `Grids` say what
the steps the rules look at do. -/
theorem n8_finish_layout {u e : String → ℝ} {act : Step → Pt → Pt} (hu : ∀ n, u n ≠ 0) (M : Meaning u e act) (P : Plainly act) (G : Grids act)
    (f : PipelineFormatter) (l : ProjStringLayout) (hs : f.steps.size < 200000) (hd : ∀ s ∈ f.steps, Direct s)
    (hn : ∀ s ∈ f.steps, s.name = "noop" → s.params = #[]) :
    ∃ g : PipelineFormatter, f.finish_layout (α := ℝ) l = g.render (α := ℝ) l ∧ ∀ q, run act g.steps q = run act f.steps q := by
  have c0 : Chain f.steps.size f.steps := ⟨le_rfl, hd⟩
  have c1 := Chain.noops f _ hs c0
  have c2 := Chain.normal _ _ c1
  have c3 := Chain.merged _ _ c2
  refine ⟨_, rfl, fun q => ?_⟩
  have r4 := (rewrite_patterns_sound hu M G _ (lt_of_le_of_lt c3.1 hs) (fun s hs => by
    have := c3.2 s (by simpa using hs)
    exact ⟨this.2.2.2.1, fun g => by
      rcases g with g | g | g
      · exact this.2.2.2.2 (Or.inl g)
      · exact absurd g this.1
      · exact this.2.2.2.2 (Or.inr (Or.inl g))⟩) q).1
  have r3 := merge_adjacent_sound hu M _ (lt_of_le_of_lt c2.1 (by omega)) (fun s hs => by
    have := c2.2 s (by simpa using hs)
    exact ⟨this.1, this.2.1, this.2.2.1, fun g => this.2.2.2.2 (by tauto)⟩) q
  exact r4.trans (r3.trans ((normalize_inverses_sound hu M P _ q).trans (drop_noops_sound hu M P f (by omega) (fun s hs => hn s (by simpa using hs)) q)))

end ProjModel.N8PipeWhole

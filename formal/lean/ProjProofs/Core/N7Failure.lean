import ProjProofs.LemmasC
import ProjProofs.Core.Frame
import ProjModel.Gen.engine.failure_log.s02

/-! # `failure_log`: the line that says which step refused a point -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace ProjModel.Gen.engine.failure_log

open LotC Real

theorem n7_forIn_inv {ι σ : Type} (l : List ι) (f : ι → σ → Id (ForInStep σ)) (P : σ → Prop)
    (hy : ∀ a ∈ l, ∀ s, P s → ∃ s', f a s = ForInStep.yield s' ∧ P s') :
    ∀ s, P s → P (forIn (m := Id) l s f) := by
  induction l with
  | nil => intro s h; exact h
  | cons a l ih =>
    intro s h
    obtain ⟨s', e, h'⟩ := hy a (by simp) s h
    rw [List.forIn_cons, e]
    exact ih (fun b hb => hy b (by simp [hb])) s' h'

/-- `latitude_gate` refuses a latitude exactly when it is more than `1e-12` radian beyond a pole, the same in the north and in the south. -/
theorem n7_refused (y : ℝ) : (Gen.engine.latitude_gate y).toOption.isNone = true ↔ π / 2 + 1e-12 < |y| := by
  rcases Gen.engine.latitude_gate_cases y with ⟨h, e⟩ | ⟨h, p, e, -⟩
  · rw [e]; exact iff_of_true rfl h
  · rw [e]; exact iff_of_false Bool.false_ne_true (not_lt.2 h)

/-- `gate` calls a longitude invalid only beyond ten radians, a latitude only beyond the pole; and it calls invalid every latitude that
is more than `1e-12` radian beyond a pole. A point inside `±90°` and `±10` radians with a height is let through. -/
theorem n7_gate (c : Gen.engine.Coord ℝ) :
    (gate c = .Logged "Invalid latitude" → π / 2 < |c.y| ∧ c.x ≠ Num.infinity ∧ c.y ≠ Num.infinity) ∧
    (gate c = .Logged "Invalid longitude" → 10 < |c.x|) ∧
    (π / 2 + 1e-12 < |c.y| → c.x ≠ Num.infinity → c.y ≠ Num.infinity → gate c = .Logged "Invalid latitude") ∧
    (|c.y| ≤ π / 2 → 10 < |c.x| → gate c = .Logged "Invalid longitude") ∧
    (|c.y| ≤ π / 2 → |c.x| ≤ 10 → c.z ≠ Num.infinity → gate c = .Pass) ∧
    (∀ t, gate c = .Logged t → t = "Invalid latitude" ∨ t = "Invalid longitude") := by
  have p4 := pi_lt_d2
  have p3 := pi_gt_three
  have n : ("Invalid longitude" : String) ≠ "Invalid latitude" := by decide
  unfold gate
  simp only [n7_refused]
  simp only [id_run, id_pure, num_abs, fracPi2_real, num_eq, num_pi, num_ofScientific, Gen.engine.EPS_LAT, gt_iff_lt, decide_eq_true_eq]
  norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all
  · intro h1 h2 h3
    rw [if_pos (by linarith)]
    simp only [h2, h3, or_self, if_false]
    rw [if_pos (by linarith)]
  · intro h1 h2
    rw [if_neg (not_lt.mpr h1), if_pos ⟨by linarith, h2⟩]
  · intro h1 h2 h3
    rw [if_neg (not_lt.mpr h1), if_neg (by intro h; linarith [h.2]), if_neg h3]
  · intro t
    split_ifs <;> simp_all <;> tauto

/-- A single operation gives a line only when it reads radians on its left and runs `fwd_prepare`; the line is its name and one of the two
texts, the longitude's only when it is beyond ten radians, the latitude's only when it is beyond a pole. -/
theorem n7_operation_failure (name : String) (step : Gen.engine.Step ℝ) (c : Gen.engine.Coord ℝ) (line : String)
    (h : operation_failure name step c = some line) :
    step.input_kind = .Angular ∧ name ≠ "unitconvert" ∧ name ≠ "axisswap" ∧ name ≠ "pipeline" ∧
      ((line = name ++ ": " ++ "Invalid latitude" ∧ π / 2 < |c.y|) ∨ (line = name ++ ": " ++ "Invalid longitude" ∧ 10 < |c.x|)) := by
  unfold operation_failure at h
  simp only [id_run, id_pure] at h
  split_ifs at h with k
  push Not at k
  obtain ⟨k1, k2⟩ := k
  have s : name ≠ "unitconvert" ∧ name ≠ "axisswap" ∧ name ≠ "pipeline" := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact k1 rfl
  refine ⟨k2, s.1, s.2.1, s.2.2, ?_⟩
  obtain ⟨g1, g2, -, -, -, g6⟩ := n7_gate c
  split at h
  · rename_i t e
    cases h
    rcases g6 t e with rfl | rfl
    · exact Or.inl ⟨rfl, (g1 e).1⟩
    · exact Or.inr ⟨rfl, g2 e⟩
  all_goals cases h

/-- The two sides of a step, before its neighbours are asked. -/
def n7_sides (s : Gen.engine.PipeStep ℝ) : Gen.engine.IoKind × Gen.engine.IoKind := (s.inner.input_kind, s.inner.output_kind)

/-- What the two passes keep: a step that names a side keeps both, and a side given to another is one that some step has. -/
def N7Units (steps : Array (Gen.engine.PipeStep ℝ)) (u : Array (Gen.engine.IoKind × Gen.engine.IoKind)) : Prop :=
  u.size = steps.size ∧ ∀ i : ℕ, (h : i < steps.size) →
    (n7_sides steps[i] ≠ (.Any, .Any) → u[i]? = some (n7_sides steps[i])) ∧
    ∃ a b, u[i]? = some (a, b) ∧ ∃ j, ∃ hj : j < steps.size, ∃ k, ∃ hk : k < steps.size,
      (a = (n7_sides steps[j]).1 ∨ a = (n7_sides steps[j]).2) ∧ (b = (n7_sides steps[k]).1 ∨ b = (n7_sides steps[k]).2)

theorem N7Units.set {steps : Array (Gen.engine.PipeStep ℝ)} {u : Array (Gen.engine.IoKind × Gen.engine.IoKind)} (h : N7Units steps u)
    {i j : ℤ} (hi : 0 ≤ i) (hi' : i < steps.size) (hj : 0 ≤ j) (hj' : j < steps.size) {c : Gen.engine.IoKind}
    (w : Rs.idx u i = (.Any, .Any)) (hc : c = (Rs.idx u j).1 ∨ c = (Rs.idx u j).2) : N7Units steps (Rs.setIdx u i (c, c)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp [Rs.setIdx, h1], fun k hk => ?_⟩
  have iu : i.toNat < u.size := by omega
  have ju : j.toNat < u.size := by omega
  rw [idx_eq _ _ iu] at w
  rw [idx_eq _ _ ju] at hc
  by_cases e : k = i.toNat
  · subst e
    constructor
    · intro n
      have := (h2 _ hk).1 n
      rw [Array.getElem?_eq_getElem iu, w] at this
      exact absurd (Option.some.inj this).symm n
    · obtain ⟨-, a, b, e1, p, hp, q, hq, e2, e3⟩ := h2 j.toNat (by omega)
      rw [Array.getElem?_eq_getElem ju] at e1
      rw [Option.some.inj e1] at hc
      refine ⟨c, c, by simp [Rs.setIdx, iu], ?_⟩
      rcases hc with rfl | rfl
      · exact ⟨p, hp, p, hp, e2, e2⟩
      · exact ⟨q, hq, q, hq, e3, e3⟩
  · have : (Rs.setIdx u i (c, c))[k]? = u[k]? := by simp [Rs.setIdx, Array.getElem?_setIfInBounds, Ne.symm e]
    rw [this]; exact h2 k hk

/-- One left side per step. A step that names one of its two sides keeps its own left side; a step that takes anything on both sides
(`noop`, `axisswap`...) gets a side that some step of the pipeline has: no unit is made up. -/
theorem n7_resolved_lefts (steps : Array (Gen.engine.PipeStep ℝ)) :
    (resolved_lefts steps).size = steps.size ∧ ∀ i : ℕ, (h : i < steps.size) →
      (¬ (steps[i].inner.input_kind = .Any ∧ steps[i].inner.output_kind = .Any) → (resolved_lefts steps)[i]? = some steps[i].inner.input_kind) ∧
      ∃ a, (resolved_lefts steps)[i]? = some a ∧ ∃ j, ∃ hj : j < steps.size, a = steps[j].inner.input_kind ∨ a = steps[j].inner.output_kind := by
  suffices ∃ u, N7Units steps u ∧ resolved_lefts steps = u.map (fun unit => unit.1) by
    obtain ⟨u, ⟨h1, h2⟩, e⟩ := this
    rw [e]
    refine ⟨by simpa using h1, fun i h => ⟨fun n => ?_, ?_⟩⟩
    · rw [Array.getElem?_map, (h2 i h).1 (by intro k; apply n; simpa [n7_sides] using k)]; rfl
    · obtain ⟨-, a, b, e1, p, hp, -, -, e2, -⟩ := h2 i h
      exact ⟨a, by rw [Array.getElem?_map, e1]; rfl, p, hp, e2⟩
  unfold resolved_lefts
  simp only [id_run, id_pure]
  refine ⟨_, ?_, rfl⟩
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  apply n7_forIn_inv
  · intro i hi u hu
    simp only [Array.mem_toList_iff, Rs.rangeI, Array.mem_map, Array.mem_range] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    simp only [Int.ofNat_eq_natCast] at hk
    have a1 : (0 : ℤ) ≤ 1 + k := by omega
    have a2 : (1 + k : ℤ) < steps.size := by omega
    split_ifs with c1 c2 <;> refine ⟨_, rfl, ?_⟩ <;> try exact hu
    all_goals
      refine hu.set a1 a2 (j := 1 + k - 1) (by omega) (by omega) (by simpa [Prod.ext_iff] using c1) ?_
      first | simp | (split_ifs <;> simp)
  · apply n7_forIn_inv
    · intro i hi u hu
      simp only [Array.mem_toList_iff, Array.mem_reverse, Rs.rangeI, Array.mem_map, Array.mem_range, Rs.imax, Rs.imin, Int.ofNat_eq_natCast] at hi
      obtain ⟨k, hk, rfl⟩ := hi
      have a1 : (0 : ℤ) ≤ 0 + k := by omega
      have a2 : (0 + k + 1 : ℤ) < steps.size := by omega
      split_ifs with c1 c2 <;> refine ⟨_, rfl, ?_⟩ <;> try exact hu
      all_goals
        refine hu.set a1 (by omega) (j := 0 + k + 1) (by omega) a2 (by simpa [Prod.ext_iff] using c1) ?_
        first | simp | (split_ifs <;> simp)
    · refine ⟨by simp, fun i h => ⟨fun _ => by simp [n7_sides, h], ?_⟩⟩
      exact ⟨_, _, by simp only [Array.getElem?_map, Array.getElem?_eq_getElem h]; rfl, i, h, i, h, Or.inl rfl, Or.inr rfl⟩

theorem n7_option_forIn {ι σ : Type} (l : List ι) (f : ι → σ → Option (ForInStep σ)) (P Q : σ → Prop)
    (hf : ∀ a ∈ l, ∀ s r, P s → f a s = some r → (match r with | .yield s' => P s' | .done s' => Q s')) :
    ∀ s r, P s → forIn l s f = some r → P r ∨ Q r := by
  induction l with
  | nil => intro s r h e; cases e; exact Or.inl h
  | cons a l ih =>
    intro s r h e
    rw [List.forIn_cons] at e
    cases h1 : f a s with
    | none => rw [h1] at e; cases e
    | some t =>
      have := hf a (by simp) s t h h1
      rw [h1] at e
      cases t with
      | done s' => cases e; exact Or.inr this
      | yield s' => exact ih (fun b hb => hf b (by simp [hb])) s' r this e

/-- The line of a pipeline names one of its steps: a step that the run does not omit in this direction, that this direction runs forward,
that is not `unitconvert`, `axisswap` or `pipeline`, and whose left side is in radians once its neighbours are asked; then one of the two
texts. -/
theorem n7_pipeline_failure (steps : Array (Gen.engine.PipeStep ℝ)) (c : Gen.engine.Coord ℝ) (inverse_chain : Bool) (line : String)
    (h : pipeline_failure steps c inverse_chain = some line) :
    ∃ i : ℕ, ∃ hi : i < steps.size, steps[i].inverted = inverse_chain ∧
      (if inverse_chain then steps[i].omit_inv else steps[i].omit_fwd) = false ∧ (resolved_lefts steps)[i]? = some .Angular ∧
      steps[i].name ≠ "unitconvert" ∧ steps[i].name ≠ "axisswap" ∧ steps[i].name ≠ "pipeline" ∧
      (line = steps[i].name ++ ": " ++ "Invalid latitude" ∨ line = steps[i].name ++ ": " ++ "Invalid longitude") := by
  unfold pipeline_failure at h
  simp only [] at h
  set order : Array ℤ := if inverse_chain = true then _ else _ with ho
  have mem : ∀ i ∈ order.toList, ∃ k : ℕ, i = k ∧ ∃ hk : k < steps.size, (if inverse_chain then steps[k].omit_inv else steps[k].omit_fwd) = false := by
    intro i hi
    have : i ∈ Rs.rangeI 0 (Int.ofNat steps.size) ∧ (if inverse_chain then (Rs.idx steps i).omit_inv else (Rs.idx steps i).omit_fwd) = false := by
      rw [ho] at hi
      cases inverse_chain <;> simpa using hi
    obtain ⟨h1, h2⟩ := this
    simp only [Rs.rangeI, Array.mem_map, Array.mem_range, Int.ofNat_eq_natCast, sub_zero, Int.toNat_natCast, zero_add] at h1
    obtain ⟨k, hk, rfl⟩ := h1
    refine ⟨k, rfl, hk, ?_⟩
    rwa [idx_eq _ _ (by simpa using hk)] at h2
  clear_value order
  obtain ⟨r, e1, e2⟩ := Option.bind_eq_some_iff.mp h
  rw [← Array.forIn_toList] at e1
  have key := n7_option_forIn order.toList _ (fun s => s.1 = none) (fun s => ∀ l, s.1 = some l →
    ∃ i : ℕ, ∃ hi : i < steps.size, steps[i].inverted = inverse_chain ∧
      (if inverse_chain then steps[i].omit_inv else steps[i].omit_fwd) = false ∧ (resolved_lefts steps)[i]? = some .Angular ∧
      steps[i].name ≠ "unitconvert" ∧ steps[i].name ≠ "axisswap" ∧ steps[i].name ≠ "pipeline" ∧
      (l = steps[i].name ++ ": " ++ "Invalid latitude" ∨ l = steps[i].name ++ ": " ++ "Invalid longitude")) ?_ _ _ rfl e1
  · rcases key with k | k
    · simp only [k] at e2
      cases e2
    · obtain ⟨o, st⟩ := r
      cases o with
      | none => cases e2
      | some l => cases e2; exact k _ rfl
  · intro i hi s r hs hr
    obtain ⟨k, rfl, hk, om⟩ := mem i hi
    have ik : Rs.idx steps (k : ℤ) = steps[k] := by rw [idx_eq _ _ (by simpa using hk)]; simp
    rw [ik] at hr
    have fin : ∀ (x : Except Gen.engine.TransformError (Gen.engine.Coord ℝ)) (g : Gen.engine.Coord ℝ → ForInStep (Option String × Gen.engine.PipelineStack ℝ × Gen.engine.Coord ℝ)),
        (∀ a, ∃ b, g a = .yield (none, b)) → (x.toOption >>= fun a => pure (g a)) = some r → ∃ b, r = .yield (none, b) := by
      intro x g hg e
      cases x with
      | error e' => cases e
      | ok a => obtain ⟨b, hb⟩ := hg a; exact ⟨b, by cases e; exact hb⟩
    have main : (∃ b, r = .yield (none, b)) ∨ (((¬ decide (steps[k].inverted ≠ inverse_chain) = true ∧ ¬ skips_prepare (α := ℝ) steps[k].name = true) ∧
        Rs.idx (resolved_lefts steps) (k : ℤ) = .Angular) ∧ ∃ t b, gate s.2.2 = .Logged t ∧ r = .done (some (steps[k].name ++ ": " ++ t), b)) := by
      repeat' split at hr
      all_goals first
        | (left; exact fin _ _ (fun a => ⟨_, rfl⟩) hr)
        | (right; rename_i c1 _ _ t e; cases hr; exact ⟨c1, t, _, e, rfl⟩)
        | (right; rename_i c1 _ t e; cases hr; exact ⟨c1, t, _, e, rfl⟩)
        | (cases hr)
    rcases main with ⟨b, rfl⟩ | ⟨⟨⟨c1, c2⟩, c3⟩, t, b, e, rfl⟩
    · rfl
    · intro l hl
      cases hl
      have sz : k < (resolved_lefts steps).size := by rw [(n7_resolved_lefts steps).1]; exact hk
      refine ⟨k, hk, by simpa using c1, om, ?_, ?_, ?_, ?_, ?_⟩
      · rw [idx_eq _ _ (by simpa using sz)] at c3
        rw [Array.getElem?_eq_getElem sz]; simpa using c3
      · intro n; rw [n] at c2; exact c2 rfl
      · intro n; rw [n] at c2; exact c2 rfl
      · intro n; rw [n] at c2; exact c2 rfl
      · rcases (n7_gate _).2.2.2.2.2 t e with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl

end ProjModel.Gen.engine.failure_log

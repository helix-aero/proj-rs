import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.datadir.s00

/-! # The grids a PROJ string names, the directory beside the program -/

set_option linter.unusedSectionVars false

namespace ProjModel.N8Texts

open ProjModel Gen.iso19111

variable {α : Type} [Num α]

theorem mem_takeWhile_rest {β : Type} (f : β → Bool) (a : Array β) (x : β) :
    x ∈ a ↔ x ∈ a.takeWhile f ∨ x ∈ a.extract (a.takeWhile f).size a.size := by
  have h1 : (a.takeWhile f).toList = a.toList.takeWhile f := by simp
  have h2 : (a.extract (a.takeWhile f).size a.size).toList = a.toList.drop (a.toList.takeWhile f).length := by
    rw [Array.toList_extract, ← Array.length_toList, h1]
    simp [List.extract_eq_take_drop]
  rw [← Array.mem_toList_iff, ← Array.mem_toList_iff, ← Array.mem_toList_iff, h1, h2]
  have e := List.prefix_iff_eq_take.1 (List.takeWhile_prefix (l := a.toList) f)
  rw [← List.mem_append]
  have : a.toList.takeWhile f ++ a.toList.drop (a.toList.takeWhile f).length = a.toList := by
    conv_lhs => arg 1; rw [e]
    exact List.take_append_drop _ _
  rw [this]

theorem mem_setPut (m : Array String) (k x : String) (cmp : Option (String → String → Ordering)) : x ∈ Rs.setPut cmp m k ↔ x ∈ m ∨ x = k := by
  unfold Rs.setPut
  split
  · next h =>
    have h : k ∈ m := by simpa using h
    exact ⟨Or.inl, fun g => g.elim id (fun e => e ▸ h)⟩
  · split
    · next f =>
      unfold Rs.insertAt
      rw [Array.mem_append, Array.mem_append, mem_takeWhile_rest (fun e => f e k == .lt) m x]
      simp only [List.mem_toArray, List.mem_singleton]
      tauto
    · rw [Array.mem_push]

theorem mem_puts (l : List String) (cmp : Option (String → String → Ordering)) : ∀ (m : Array String) (x : String),
    x ∈ l.foldl (fun m x => Rs.setPut cmp m x) m ↔ x ∈ m ∨ x ∈ l := by
  induction l with
  | nil => intro m x; simp
  | cons a l ih => intro m x; rw [List.foldl_cons, ih, mem_setPut]; simp only [List.mem_cons]; tauto

/-- A name written in a `+grids` or a `+file` parameter. -/
def Written (p : pipeline.Param) (g : String) : Prop :=
  (p.key = "grids" ∨ p.key = "file") ∧ g ∈ Rs.split p.value (Rs.pChar ',') ∧ g ≠ ""

/-- `used_grid_names` gives exactly the names written between commas in the `+grids` and `+file` parameters of the steps,
the empty ones left out: none is forgotten and none is added. -/
theorem n8_used_grid_names (text g : String) :
    g ∈ pipeline.used_grid_names (α := α) text ↔
      ∃ s ∈ (pipeline.parse_proj_string (α := α) text #[]).1, ∃ p ∈ s.params, Written p g := by
  unfold pipeline.used_grid_names
  dsimp only
  generalize (pipeline.parse_proj_string (α := α) text #[]).1 = steps
  let Q (n : Array String) : Prop := g ∈ n ↔ ∃ s ∈ steps, ∃ p ∈ s.params, Written p g
  change Q _
  refine LotC.array_inv steps _ _ (fun i (n : Array String) => g ∈ n ↔ ∃ (j : ℕ) (_ : j < i) (h : j < steps.size), ∃ p ∈ steps[j].params, Written p g) Q (by simp) ?_ ?_
  · intro n h
    refine h.trans ⟨?_, ?_⟩
    · rintro ⟨j, _, hj, p, hp, w⟩; exact ⟨_, Array.getElem_mem hj, p, hp, w⟩
    · rintro ⟨s, hs, p, hp, w⟩
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 hs
      exact ⟨j, hj, hj, p, hp, w⟩
  · intro i hi n hn
    refine Or.inr ⟨_, rfl, ?_⟩
    let R (m : Array String) : Prop := g ∈ m ↔ g ∈ n ∨ ∃ p ∈ steps[i].params, Written p g
    have inner : R (Id.run (forIn steps[i].params n fun param names =>
        if (param.key = "grids") ∨ (param.key = "file") then
          pure (ForInStep.yield ((((Rs.split param.value (Rs.pChar ',')).filter (fun (name : String) => !name.isEmpty)).map (fun (x__ : String) => x__)).foldl (fun m x => Rs.setPut (some Rs.cmpS) m x) names))
        else pure (ForInStep.yield names))) := by
      refine LotC.array_inv steps[i].params _ _ (fun k (m : Array String) => g ∈ m ↔ g ∈ n ∨ ∃ (j : ℕ) (_ : j < k) (h : j < steps[i].params.size), Written steps[i].params[j] g) R (by simp) ?_ ?_
      · intro m h
        refine h.trans (or_congr_right ⟨?_, ?_⟩)
        · rintro ⟨j, _, hj, w⟩; exact ⟨_, Array.getElem_mem hj, w⟩
        · rintro ⟨p, hp, w⟩
          obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 hp
          exact ⟨j, hj, hj, w⟩
      · intro k hk m hm
        have grow : (∃ (j : ℕ) (_ : j < k + 1) (h : j < steps[i].params.size), Written steps[i].params[j] g) ↔
            (∃ (j : ℕ) (_ : j < k) (h : j < steps[i].params.size), Written steps[i].params[j] g) ∨ Written steps[i].params[k] g := by
          constructor
          · rintro ⟨j, a, b, w⟩
            rcases (by omega : j < k ∨ j = k) with q | rfl
            · exact Or.inl ⟨j, q, b, w⟩
            · exact Or.inr w
          · rintro (⟨j, a, b, w⟩ | w)
            · exact ⟨j, by omega, b, w⟩
            · exact ⟨k, by omega, hk, w⟩
        by_cases c : steps[i].params[k].key = "grids" ∨ steps[i].params[k].key = "file"
        · refine Or.inr ⟨_, ite_eq_left c, ?_⟩
          rw [← Array.foldl_toList, mem_puts, hm, grow, or_assoc]
          refine or_congr_right (or_congr_right ?_)
          unfold Written
          simp [c]
        · refine Or.inr ⟨_, ite_eq_right c, ?_⟩
          rw [hm, grow]
          have : ¬ Written steps[i].params[k] g := fun w => c w.1
          simp only [this, or_false]
    refine inner.trans ?_
    rw [hn]
    constructor
    · rintro (⟨j, a, b, w⟩ | w)
      · exact ⟨j, by omega, b, w⟩
      · exact ⟨i, by omega, hi, w⟩
    · rintro ⟨j, a, b, w⟩
      rcases (by omega : j < i ∨ j = i) with q | rfl
      · exact Or.inl ⟨j, q, b, w⟩
      · exact Or.inr w

/-- The directory beside the program always ends with `share/proj`, whatever the path of the program and the system. -/
theorem n8_relative_share (m : String) (os : Gen.datadir.Os) :
    "share/proj".toList <:+ (Gen.datadir.relative_share_proj_for (α := α) m os).toList := by
  have a : "share/proj".toList <:+ (Id.run (pure "../share/proj")).toList := ⟨"../".toList, by decide⟩
  have b : "share/proj".toList <:+ (Id.run (pure "share/proj")).toList := List.suffix_refl _
  have c : ∀ t : String, "share/proj".toList <:+ (Id.run (pure (t ++ "/share/proj"))).toList := fun t =>
    ⟨t.toList ++ ['/'], by simp⟩
  unfold Gen.datadir.relative_share_proj_for
  generalize "share/proj".toList = w at a b c ⊢
  simp only []
  repeat' split
  all_goals first | with_reducible exact a | with_reducible exact b | with_reducible exact c _

end ProjModel.N8Texts

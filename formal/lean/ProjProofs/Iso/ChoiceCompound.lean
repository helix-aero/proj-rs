import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.compound.s12

/-! # `iso19111::compound`: accuracy, units and steps of the joined operations -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.compound

open LotC

theorem sequenceO_list {β : Type} (l : List (Option β)) (acc : Option (Array β)) (r : Array β)
    (h : l.foldl (fun acc x => do let acc ← acc; let x ← x; return acc.push x) acc = some r) :
    ∃ a, acc = some a ∧ (∀ x ∈ l, x.isSome) ∧ r.toList = a.toList ++ l.filterMap id := by
  induction l generalizing acc with
  | nil => exact ⟨r, h, by simp, by simp⟩
  | cons x l ih =>
    obtain ⟨a, ha, hl, hr⟩ := ih _ h
    cases acc with
    | none => cases ha
    | some b =>
      cases x with
      | none => cases ha
      | some y =>
        cases ha
        exact ⟨b, rfl, by simpa using hl, by simp [hr]⟩

/-- What one operation adds to the sum: nothing for a conversion, else its accuracy. -/
noncomputable def part (op : Gen.iso19111.model.CoordinateOperation ℝ) : Option ℝ :=
  match op with
  | .Conversion _ => some (0.0 : ℝ)
  | other => other.accuracy

theorem sumF_eq (a : Array ℝ) : Rs.sumF a = a.toList.sum := by
  have h : ∀ (l : List ℝ) (s : ℝ), l.foldl (fun s x => s + x) s = s + l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => intro s; rw [List.foldl_cons, ih, List.sum_cons]; ring
  have z : (Num.ofInt 0 : ℝ) = 0 := by
    show ((0 : ℤ) : ℝ) = 0
    norm_num
  unfold Rs.sumF
  rw [← Array.foldl_toList]
  exact (h _ _).trans (by rw [z, zero_add])

theorem sum_of_parts (ops : Array (Gen.iso19111.model.CoordinateOperation ℝ)) (v : ℝ)
    (f : Gen.iso19111.model.CoordinateOperation ℝ → Option ℝ) (e : ∀ op, f op = part op)
    (h : Option.map (fun x => Rs.sumF x) (Rs.sequenceO (ops.map f)) = some v) :
    (∀ op ∈ ops, (part op).isSome) ∧ v = (ops.toList.filterMap part).sum := by
  rw [show f = part from funext e] at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold Rs.sequenceO at hr
  rw [← Array.foldl_toList] at hr
  obtain ⟨a, ha, hall, hlist⟩ := sequenceO_list _ _ _ hr
  cases ha
  rw [Array.toList_map] at hall hlist
  refine ⟨fun op hop => hall _ (List.mem_map_of_mem (by simpa using hop)), ?_⟩
  rw [sumF_eq, hlist]
  simp [List.filterMap_map]

/-- The accuracy of operations in a row is known only when each one that is not a conversion has its own, and it is then
their sum: an operation of unknown accuracy is never counted as exact. -/
theorem accuracy_sum_spec (ops : Array (Gen.iso19111.model.CoordinateOperation ℝ)) (v : ℝ) (h : accuracy_sum ops = some v) :
    (∀ op ∈ ops, (part op).isSome) ∧ v = (ops.toList.filterMap part).sum := by
  unfold accuracy_sum at h
  refine sum_of_parts ops v _ (fun op => ?_) h
  cases op <;> rfl

/-- The height scale between two vertical axes: the ratio of their units in metres, negated exactly when one points up
and the other down; no axis of destination stands for metres up; a destination unit of zero is refused. -/
theorem ballpark_scale_spec (src : Gen.iso19111.model.Axis ℝ) (dst : Option (Gen.iso19111.model.Axis ℝ)) :
    let cs := src.unit'.conversion_to_si
    let cd := (dst.map fun a => a.unit'.conversion_to_si).getD 1
    let dd := (dst.map fun a => a.direction').getD "up"
    (ballpark_scale src dst = none ↔ cd = 0) ∧
    (cd ≠ 0 → ballpark_scale src dst =
      some (if (src.direction' = "up" ∧ dd = "down") ∨ (src.direction' = "down" ∧ dd = "up") then -(cs / cd) else cs / cd)) := by
  have eqn : ∀ a b : ℝ, Num.eq a b ↔ a = b := fun _ _ => Iff.rfl
  intro cs cd dd
  have h1 : (1.0 : ℝ) = 1 := one_lit
  cases dst with
  | none =>
    have c1 : cd = 1 := rfl
    unfold ballpark_scale
    simp [c1, cs, dd, eqn, h1, zero_lit]
  | some d =>
    unfold ballpark_scale
    by_cases c : d.unit'.conversion_to_si = 0
    · simp [cd, eqn, zero_lit, c]
    · simp [cd, cs, dd, eqn, zero_lit, c]

/-- A candidate of unknown accuracy never improves on the best one. -/
theorem improves_unknown (acc : ℝ) (steps : ℤ) (best : ℝ × ℤ) (h : acc < 0) : improves acc steps best = false := by
  unfold improves
  have : ¬ 0 ≤ acc := not_le.mpr h
  simp [zero_lit, this]

/-- A known accuracy improves on an unknown best; against a known one it must be better, or as good in fewer steps. -/
theorem improves_iff (acc : ℝ) (steps : ℤ) (best : ℝ × ℤ) :
    improves acc steps best = true ↔ 0 ≤ acc ∧ (best.1 < 0 ∨ acc < best.1 ∨ (acc = best.1 ∧ steps < best.2)) := by
  have eqn : ∀ a b : ℝ, Num.eq a b ↔ a = b := fun _ _ => Iff.rfl
  unfold improves
  simp [zero_lit, eqn, or_assoc]

/-- Keeping the candidate that improves is a strict order: the best one kept can only get better. -/
theorem improves_trans (a b c : ℝ × ℤ) (h1 : improves a.1 a.2 b = true) (h2 : improves b.1 b.2 c = true) :
    improves a.1 a.2 c = true ∧ improves b.1 b.2 a = false := by
  rw [improves_iff] at h1 h2
  obtain ⟨a0, h1⟩ := h1
  obtain ⟨b0, h2⟩ := h2
  have h1' : a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := h1.resolve_left (not_lt.mpr b0)
  constructor
  · rw [improves_iff]
    refine ⟨a0, ?_⟩
    rcases h2 with h2 | h2 | ⟨h2, h2'⟩
    · exact Or.inl h2
    · rcases h1' with h | ⟨h, _⟩ <;> exact Or.inr (Or.inl (by linarith))
    · rcases h1' with h | ⟨h, h'⟩
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr ⟨h.trans h2, by omega⟩)
  · rw [Bool.eq_false_iff, Ne, improves_iff]
    rintro ⟨_, h | h | ⟨h, h'⟩⟩
    · linarith
    · rcases h1' with k | ⟨k, _⟩ <;> linarith
    · rcases h1' with k | ⟨_, k⟩
      · linarith
      · omega

/-- The steps of a concatenated operation that is not written as one PROJ string take its place, oriented; every other
operation stays as it is, in order. -/
theorem flatten_steps_spec (ops : Array (Gen.iso19111.model.CoordinateOperation ℝ)) :
    (flatten_steps ops).toList = ops.toList.flatMap fun op => match op with
      | .Concatenated c => if c.proj_based.isNone then
          c.steps.toList.map Gen.iso19111.model.ConcatenatedStep.oriented_operation else [op]
      | _ => [op] := by
  have H : ∀ (f : Gen.iso19111.model.CoordinateOperation ℝ → Array (Gen.iso19111.model.CoordinateOperation ℝ) →
        Id (ForInStep (Array (Gen.iso19111.model.CoordinateOperation ℝ))))
      (g : Gen.iso19111.model.CoordinateOperation ℝ → List (Gen.iso19111.model.CoordinateOperation ℝ)),
      (∀ op acc, ∃ s, f op acc = ForInStep.yield s ∧ s.toList = acc.toList ++ g op) →
      ∀ (l : List (Gen.iso19111.model.CoordinateOperation ℝ)) (acc : Array (Gen.iso19111.model.CoordinateOperation ℝ)),
        (Id.run (forIn l acc f)).toList = acc.toList ++ l.flatMap g := by
    intro f g hf l
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc
      obtain ⟨s, e, hs⟩ := hf a acc
      rw [List.forIn_cons, List.flatMap_cons, e, ← List.append_assoc, ← hs]
      exact ih s
  unfold flatten_steps
  simp only [id_bind, id_run, id_pure]
  rw [← Array.forIn_toList]
  refine (H _ _ (fun op acc => ?_) ops.toList #[]).trans (by rw [Array.toList_empty, List.nil_append])
  cases op with
  | Concatenated c =>
    by_cases h : c.proj_based.isNone = true
    · exact ⟨_, by simp only [h, if_true]; rfl, by simp [h]⟩
    · exact ⟨_, by simp only [h, if_false, Bool.false_eq_true]; rfl, by simp [h]⟩
  | Conversion c => exact ⟨_, rfl, by simp⟩
  | Transformation c => exact ⟨_, rfl, by simp⟩

/-- The ETRS89 ensemble shortcut, which counts one accuracy for two steps, is taken only when both are within 0.1 m and
the ends are national ETRS89 realisations through ETRS89 or an ETRF. -/
theorem etrs89_ensemble_pair_bound (a b : Gen.iso19111.model.CoordinateOperation ℝ) (largest : ℝ)
    (h : is_etrs89_ensemble_pair a b largest = true) : largest ≤ 0.1 ∧
      ∃ c1 m c2, Gen.iso19111.bound_ops.operation_source a = some c1 ∧ Gen.iso19111.bound_ops.operation_target a = some m ∧
        Gen.iso19111.bound_ops.operation_target b = some c2 ∧ (m.name = "ETRS89" ∨ Rs.startsWith m.name (Rs.pStr "ETRF") = true) ∧
        Rs.startsWith c1.name (Rs.pStr "ETRS89-") = true ∧ Rs.startsWith c2.name (Rs.pStr "ETRS89-") = true := by
  unfold is_etrs89_ensemble_pair at h
  split at h
  case h_2 => cases h
  case h_1 c1 m c2 e =>
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    simp only [id_run, id_pure, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, num_le] at h
    exact ⟨h.1.1.1, c1, m, c2, e1, e2, e3, h.1.1.2, h.1.2, h.2⟩

end ProjModel.Gen.iso19111.compound

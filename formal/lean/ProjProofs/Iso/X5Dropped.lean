import ProjProofs.Iso.RcSortLoop
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.factory.s16

/-! # `iso19111::factory`: no operation is dropped without one that does better -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.X5Dropped

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

private theorem x5via {σ β : Type} (x : Id σ) (k : σ → Id β) (G : β → Prop) (Q : σ → Prop) (h : Q (Id.run x))
    (g : ∀ s, Q s → G (Id.run (k s))) : G (Id.run (x >>= k)) := g _ h

variable {α : Type} [Num α]

/-- The functions of the crate that call each other, as `select_candidates` calls them. -/
abbrev X5Calls (α : Type) [Num α] : Unit → Gen.crs.ignf_definition.Cycle α := Gen.crs.ignf_definition.deep Rs.loopFuel

/-- The number of steps the selection counts: 1 for an operation of a registry, its transformations for a chain that was built. -/
def x5_steps (o : CoordinateOperation α) : Int :=
  if (CoordinateOperation.identifiers o).isEmpty = true then transformation_step_count o else 1

/-- Two operations are for the same area: neither has one, or each area contains the other. -/
def X5SameArea (a b : CoordinateOperation α) : Prop :=
  match operation_extent a, operation_extent b with
  | none, none => True
  | some x, some y => extent_contains x y = true ∧ extent_contains y x = true
  | _, _ => False

/-- `a` does at least as well as `b`: it is the same operation, or it is for the same area with fewer steps, and its accuracy is known and no worse. -/
def X5AsGood (acc : CoordinateOperation α → α) (a b : CoordinateOperation α) : Prop :=
  CoordinateOperation.is_equivalent_to a b = true ∨
    X5SameArea a b ∧ x5_steps a < x5_steps b ∧ (0.0 : α) ≤ acc a ∧ (acc a ≤ acc b ∨ acc b < (0.0 : α))

/-- The two operations are written with the same PROJ string and have the same box. -/
def X5SameText (text : CoordinateOperation α → Except FactoryError String) (a b : CoordinateOperation α) : Prop :=
  ∃ t, text a = .ok t ∧ text b = .ok t ∧
    (match (operation_extent a).bind (fun (e : ObjectDomain α) => e.bounding_box), (operation_extent b).bind (fun (e : ObjectDomain α) => e.bounding_box) with
      | some x, some y => BoundingBox.beq x y | none, none => true | _, _ => false) = true

/-- What a step of the selection does to a list: it keeps the order and the first one, and answers for each one it takes away. -/
structure X5Thins (J : CoordinateOperation α → CoordinateOperation α → Prop) (l l' : List (CoordinateOperation α)) : Prop where
  sublist : l'.Sublist l
  head : l'.head? = l.head?
  reason : ∀ o ∈ l, o ∈ l' ∨ ∃ a ∈ l', J a o

omit [Num α] in
private theorem x5_picked (l : List (CoordinateOperation α)) : ∀ keep : List Bool,
    ((l.zip keep).filterMap fun x : CoordinateOperation α × Bool => if x.2 then some x.1 else none).Sublist l := by
  induction l with
  | nil => intro keep; simp
  | cons a l ih =>
    intro keep
    cases keep with
    | nil => simp
    | cons b keep =>
      cases b with
      | true => simpa using (ih keep)
      | false => simpa using (ih keep).cons a

private theorem x5_uninteresting (r : Unit → Gen.crs.ignf_definition.Cycle α) (operations : Array (CoordinateOperation α)) :
    X5Thins (X5AsGood (r ()).part0.iso19111_compound_get_accuracy) operations.toList (remove_uninteresting_ops.once r operations).toList := by
  unfold remove_uninteresting_ops.once
  generalize (r ()).part0.iso19111_compound_get_accuracy = acc
  let Good : ℕ → Array Bool × Option (CoordinateOperation α × Option (ObjectDomain α) × α × Int) → Prop := fun k s =>
    s.1.size = k ∧ (∀ a e c t, s.2 = some (a, e, c, t) → e = operation_extent a ∧ c = acc a ∧ t = x5_steps a ∧
        ∃ i, i < k ∧ s.1[i]? = some true ∧ operations[i]? = some a) ∧ (s.2 = none → k = 0) ∧ (0 < k → s.1[0]? = some true) ∧
      ∀ j, j < k → s.1[j]? = some true ∨ ∃ i a b, i < k ∧ s.1[i]? = some true ∧ operations[i]? = some a ∧ operations[j]? = some b ∧ X5AsGood acc a b
  refine x5via _ _ (fun s : Array (CoordinateOperation α) => X5Thins (X5AsGood acc) operations.toList s.toList) (Good operations.size)
    (LotC.array_inv _ _ _ Good (Good operations.size) ?_ (fun s h => h) ?_) ?_
  · exact ⟨rfl, fun a e c t h => (by cases h), fun _ => rfl, fun h => absurd h (lt_irrefl 0), fun j h => absurd h (by omega)⟩
  · rintro k hk ⟨keep, last⟩ ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    have here : operations[k]? = some operations[k] := Array.getElem?_eq_getElem hk
    generalize operations[k] = o at here ⊢
    have old : ∀ (b : Bool) (i : ℕ) (v : Bool), keep[i]? = some v → (keep.push b)[i]? = some v := by
      intro b i v h
      have : i < keep.size := by by_contra c; rw [Array.getElem?_eq_none (by omega)] at h; cases h
      rw [Array.getElem?_push_lt this]; rwa [Array.getElem?_eq_getElem this] at h
    have new : ∀ b : Bool, (keep.push b)[k]? = some b := by intro b; rw [← h1]; simp
    have rest : ∀ (b : Bool) (j : ℕ), j < k → (keep.push b)[j]? = some true ∨ ∃ i a c, i < k + 1 ∧ (keep.push b)[i]? = some true ∧ operations[i]? = some a ∧
        operations[j]? = some c ∧ X5AsGood acc a c := by
      intro b j hj
      rcases h5 j hj with h | ⟨i, a, c, hi, ki, q⟩
      · exact Or.inl (old b j _ h)
      · exact Or.inr ⟨i, a, c, by omega, old b i _ ki, q⟩
    have split : ∀ j, j < k + 1 → j < k ∨ j = k := fun j hj => by omega
    have stay : Good (k + 1) (keep.push true, some (o, operation_extent o, acc o, x5_steps o)) := by
      refine ⟨by simp [h1], ?_, fun h => (by cases h), fun _ => ?_, fun j hj => ?_⟩
      · intro a e c t h
        cases h
        exact ⟨rfl, rfl, rfl, k, by omega, new true, here⟩
      · rcases Nat.eq_zero_or_pos k with z | z
        · have := new true; rwa [z] at this
        · exact old _ _ _ (h4 z)
      · rcases split j hj with h | rfl
        · exact rest true j h
        · exact Or.inl (new true)
    right
    have count : (if (CoordinateOperation.identifiers o).isEmpty = true then transformation_step_count o else (1 : Int)) = x5_steps o := rfl
    rw [count]
    cases last with
    | none => exact ⟨_, rfl, stay⟩
    | some x =>
      obtain ⟨a, e, c, t⟩ := x
      obtain ⟨he, hc, ht, i, hi, ki, oi⟩ := h2 a e c t rfl
      have drop : X5AsGood acc a o → Good (k + 1) (keep.push false, some (a, e, c, t)) := by
        intro g
        refine ⟨by simp [h1], ?_, fun h => (by cases h), fun _ => old _ _ _ (h4 (by omega)), fun j hj => ?_⟩
        · intro a' e' c' t' h
          cases h
          exact ⟨he, hc, ht, i, by omega, old _ _ _ ki, oi⟩
        · rcases split j hj with h | rfl
          · exact rest false j h
          · exact Or.inr ⟨i, a, o, by omega, old _ _ _ ki, oi, here, g⟩
      dsimp only
      by_cases q : CoordinateOperation.is_equivalent_to a o = true
      · rw [ite_eq_left q]; exact ⟨_, rfl, drop (Or.inl q)⟩
      rw [ite_eq_right q]
      subst he hc ht
      have key : ∀ same : Bool, (same = true → X5SameArea a o) → ∃ s',
          (if (((acc o ≥ acc a ∧ acc a ≥ (0.0 : α)) ∨ (acc o < (0.0 : α) ∧ acc a ≥ (0.0 : α))) ∧ same = true) ∧ x5_steps o > x5_steps a then
            (pure (ForInStep.yield (keep.push false, some (a, operation_extent a, acc a, x5_steps a))) : Id _)
          else pure (ForInStep.yield (keep.push true, some (o, operation_extent o, acc o, x5_steps o)))) = ForInStep.yield s' ∧ Good (k + 1) s' := by
        intro same hs
        split
        · rename_i w
          obtain ⟨⟨ac, w⟩, st⟩ := w
          refine ⟨_, rfl, drop (Or.inr ⟨hs w, st, ?_⟩)⟩
          rcases ac with ⟨p, q⟩ | ⟨p, q⟩
          · exact ⟨q, Or.inl p⟩
          · exact ⟨q, Or.inr p⟩
        · exact ⟨_, rfl, stay⟩
      refine key _ ?_
      unfold X5SameArea
      cases operation_extent a <;> cases operation_extent o <;> simp
      exact fun h1 h2 => ⟨h2, h1⟩
  · rintro ⟨keep, last⟩ ⟨h1, -, -, h4, h5⟩
    dsimp only at h1 h4 h5 ⊢
    have e : (Id.run (pure ((operations.zip keep).filterMap fun (x : CoordinateOperation α × Bool) => if x.2 then some x.1 else none))).toList
        = (operations.toList.zip keep.toList).filterMap fun x : CoordinateOperation α × Bool => if x.2 then some x.1 else none := by
      change ((operations.zip keep).filterMap _).toList = _
      rw [Array.toList_filterMap, Array.toList_zip]
    have mem : ∀ (i : ℕ) (a : CoordinateOperation α), keep[i]? = some true → operations[i]? = some a →
        a ∈ (operations.toList.zip keep.toList).filterMap fun x : CoordinateOperation α × Bool => if x.2 then some x.1 else none := by
      intro i a k o
      refine List.mem_filterMap.mpr ⟨(a, true), List.mem_of_getElem? (i := i) ?_, rfl⟩
      rw [List.getElem?_zip_eq_some]
      exact ⟨by simpa using o, by simpa using k⟩
    refine ⟨by rw [e]; exact x5_picked _ _, ?_, ?_⟩
    · rw [e]
      cases l : operations.toList with
      | nil => rfl
      | cons a t =>
        have p : 0 < operations.size := by rw [← Array.length_toList, l]; simp
        have := h4 p
        cases m : keep.toList with
        | nil => rw [← Array.length_toList, m] at h1; simp at h1; omega
        | cons b u =>
          rw [← Array.getElem?_toList, m] at this
          simp only [List.getElem?_cons_zero, Option.some.injEq] at this
          subst this
          rfl
    · intro o ho
      rw [e]
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
      have hj' : j < operations.size := by simpa using hj
      have oj : operations[j]? = some operations.toList[j] := by rw [Array.getElem?_eq_getElem hj']; simp
      rcases h5 j hj' with h | ⟨i, a, b, _, ki, oi, oj', g⟩
      · exact Or.inl (mem j _ h oj)
      · rw [oj] at oj'; cases oj'
        exact Or.inr ⟨a, mem i a ki oi, g⟩

/-- An operation goes from the ranked list only when one that stays does at least as well: the same operation, or one for the same area, of known accuracy no worse, with fewer steps. -/
theorem x5_uninteresting_is_covered (operations : Array (CoordinateOperation α)) :
    X5Thins (X5AsGood (X5Calls α ()).part0.iso19111_compound_get_accuracy) operations.toList (remove_uninteresting_ops operations).toList :=
  x5_uninteresting (Gen.crs.ignf_definition.deep Rs.loopFuel) operations

private theorem x5_same_text_new {text : CoordinateOperation α → Except FactoryError String} {all kept : List (CoordinateOperation α)}
    (h : X5Thins (X5SameText text) all kept) (o : CoordinateOperation α) : X5Thins (X5SameText text) (all ++ [o]) (kept ++ [o]) := by
  refine ⟨h.sublist.append (List.Sublist.refl _), by rw [List.head?_append, List.head?_append, h.head], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · rcases h.reason x hx with k | ⟨a, ha, k⟩
    · exact Or.inl (List.mem_append_left _ k)
    · exact Or.inr ⟨a, List.mem_append_left _ ha, k⟩
  · exact Or.inl (List.mem_append_right _ hx)

private theorem x5_same_text_old {text : CoordinateOperation α → Except FactoryError String} {all kept : List (CoordinateOperation α)}
    (h : X5Thins (X5SameText text) all kept) (o : CoordinateOperation α) (old : ∃ a ∈ kept, X5SameText text a o) :
    X5Thins (X5SameText text) (all ++ [o]) kept := by
  refine ⟨h.sublist.trans (List.sublist_append_left _ _), ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha, _⟩ := old
    rw [List.head?_append, ← h.head]
    cases kept with
    | nil => cases ha
    | cons => rfl
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.reason x hx
    · rw [List.mem_singleton.mp hx]; exact Or.inr old

private theorem x5_duplicates (r : Unit → Gen.crs.ignf_definition.Cycle α) (operations : Array (CoordinateOperation α)) (db : DatabaseContext α) :
    X5Thins (X5SameText fun o => (r ()).part2.iso19111_model_CoordinateOperation_export_to_proj_string_with_database o db .Single)
      operations.toList (remove_duplicate_ops.once r operations db).toList := by
  generalize e : (fun o => (r ()).part2.iso19111_model_CoordinateOperation_export_to_proj_string_with_database o db .Single) = text
  unfold remove_duplicate_ops.once
  by_cases n : Int.ofNat operations.size ≤ (1 : Int)
  · rw [ite_eq_left n]
    exact ⟨List.Sublist.refl _, rfl, fun o ho => Or.inl ho⟩
  rw [ite_eq_right n]
  refine x5via _ _ (fun s : Array (CoordinateOperation α) => X5Thins (X5SameText text) operations.toList s.toList)
    (fun s : Array (String × Option (BoundingBox α)) × Array (CoordinateOperation α) => X5Thins (X5SameText text) operations.toList s.2.toList)
    (LotC.array_inv _ _ _ (fun k (s : Array (String × Option (BoundingBox α)) × Array (CoordinateOperation α)) =>
      X5Thins (X5SameText text) (operations.toList.take k) s.2.toList
        ∧ ∀ x ∈ s.1, ∃ a ∈ s.2.toList, text a = .ok x.1 ∧ (operation_extent a).bind (fun (e : ObjectDomain α) => e.bounding_box) = x.2)
      (fun s : Array (String × Option (BoundingBox α)) × Array (CoordinateOperation α) => X5Thins (X5SameText text) operations.toList s.2.toList)
      ?_ ?_ ?_) (fun s h => h)
  · exact ⟨⟨List.Sublist.refl _, rfl, fun o h => absurd h (by simp)⟩, fun a h => absurd h (Array.not_mem_empty a)⟩
  · rintro s ⟨h, _⟩
    rwa [List.take_of_length_le (by simp)] at h
  · rintro k hk ⟨seen, kept⟩ ⟨h, h2⟩
    dsimp only at h h2 ⊢
    have tk : operations.toList.take (k + 1) = operations.toList.take k ++ [operations[k]] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hk)]; simp
    rw [tk]
    generalize operations[k] = o
    generalize operations.toList.take k = all at h
    have eo : (r ()).part2.iso19111_model_CoordinateOperation_export_to_proj_string_with_database o db .Single = text o := by rw [← e]
    rw [eo]
    have more : ∀ x ∈ seen, ∃ a ∈ (kept.push o).toList, text a = .ok x.1 ∧ (operation_extent a).bind (fun (e : ObjectDomain α) => e.bounding_box) = x.2 := by
      intro x hx
      obtain ⟨a, ha, k⟩ := h2 x hx
      exact ⟨a, by rw [Array.toList_push]; exact List.mem_append_left _ ha, k⟩
    cases t : text o with
    | error m => exact Or.inr ⟨_, rfl, by rw [Array.toList_push]; exact x5_same_text_new h o, more⟩
    | ok u =>
      right
      dsimp only
      refine x5via _ _ (fun z : ForInStep (Array (String × Option (BoundingBox α)) × Array (CoordinateOperation α)) => ∃ s', z = .yield s' ∧
          X5Thins (X5SameText text) (all ++ [o]) s'.2.toList ∧
          ∀ x ∈ s'.1, ∃ a ∈ s'.2.toList, text a = .ok x.1 ∧ (operation_extent a).bind (fun (e : ObjectDomain α) => e.bounding_box) = x.2)
        (fun twice : Bool => twice = true → ∃ a ∈ kept.toList, X5SameText text a o)
        (LotC.array_inv _ _ _ (fun _ (twice : Bool) => twice = true → ∃ a ∈ kept.toList, X5SameText text a o)
          (fun twice : Bool => twice = true → ∃ a ∈ kept.toList, X5SameText text a o) (fun h => by cases h) (fun _ h => h) ?_) ?_
      · rintro i hi twice ht
        right
        obtain ⟨a, ha, at', ab⟩ := h2 seen[i] (Array.getElem_mem hi)
        generalize seen[i] = x at at' ab
        obtain ⟨other, b⟩ := x
        dsimp only at at' ab ⊢
        split_ifs with c
        · refine ⟨_, rfl, fun _ => ⟨a, ha, u, by rw [at', c.1], t, ?_⟩⟩
          rw [ab]; exact c.2
        · exact ⟨_, rfl, ht⟩
      · intro twice ht
        cases twice with
        | true => exact ⟨_, rfl, x5_same_text_old h o (ht rfl), h2⟩
        | false =>
          refine ⟨_, rfl, by rw [Array.toList_push]; exact x5_same_text_new h o, fun x hx => ?_⟩
          rcases Array.mem_push.mp hx with hx | rfl
          · exact more x hx
          · exact ⟨o, by rw [Array.toList_push]; exact List.mem_append_right _ (List.mem_singleton_self _), t, rfl⟩

/-- An operation that PROJ makes up when it has nothing better: a ballpark one, or one that changes nothing. -/
def X5MadeUp (o : CoordinateOperation α) : Prop :=
  o.has_ballpark_transformation = true ∨ select.is_null_transformation (α := α) (CoordinateOperation.name o) = true

private theorem x5_synthetic (l : Array (CoordinateOperation α)) (f : Filtered α) :
    (remove_synthetic_null_transforms l f).toList.Sublist l.toList ∧ (remove_synthetic_null_transforms l f).toList.head? = l.toList.head? ∧
      ∀ o ∈ l.toList, o ∈ (remove_synthetic_null_transforms l f).toList ∨
        (X5MadeUp o ∧ f.contains_area_without_grid = true ∧ 0 < (remove_synthetic_null_transforms l f).size) := by
  unfold remove_synthetic_null_transforms
  dsimp only
  split
  · rename_i h
    obtain ⟨⟨free, big⟩, last⟩ := h
    have big' : 1 < l.size := by simpa using big
    change l.pop.toList.Sublist l.toList ∧ l.pop.toList.head? = l.toList.head? ∧ ∀ o ∈ l.toList, o ∈ l.pop.toList ∨ (X5MadeUp o ∧ f.contains_area_without_grid = true ∧ 0 < l.pop.size)
    rw [Array.toList_pop]
    have ne : l.toList ≠ [] := by intro e; rw [← Array.length_toList, e] at big'; simp at big'
    have cut := List.dropLast_append_getLast ne
    refine ⟨List.dropLast_sublist _, ?_, fun o ho => ?_⟩
    · cases e : l.toList with
      | nil => rfl
      | cons a t =>
        cases t with
        | nil => rw [← Array.length_toList, e] at big'; simp at big'
        | cons b t => rfl
    · rw [← cut] at ho
      rcases List.mem_append.mp ho with ho | ho
      · exact Or.inl ho
      · refine Or.inr ⟨?_, free, by simpa using big'⟩
        rw [List.mem_singleton.mp ho]
        rw [← Array.getLast?_toList, List.getLast?_eq_getLast_of_ne_nil ne] at last
        simpa [X5MadeUp] using last
  · exact ⟨List.Sublist.refl _, rfl, fun o ho => Or.inl ho⟩

/-- `a` stands for `o` in the answer: it is `o`, it does at least as well, it is written the same for the same box, or it is written the same as one that does at least as well. -/
def X5StandsFor (acc : CoordinateOperation α → α) (text : CoordinateOperation α → Except FactoryError String) (a o : CoordinateOperation α) : Prop :=
  a = o ∨ X5AsGood acc a o ∨ X5SameText text a o ∨ ∃ b, X5AsGood acc b o ∧ X5SameText text a b

/-- The operations that pass the filter on the accuracy, the ballpark choice and the area, as `select_candidates` takes them. -/
noncomputable def x5_passed (found : Array (CoordinateOperation ℝ)) (source target : Crs ℝ) (context : CoordinateOperationContext ℝ) : Filtered ℝ :=
  (X5Calls ℝ ()).part1.iso19111_factory_filter_and_sort found context (sort_extents context source target)

/-- The rank of an operation for this pair of systems: what `precedes` compares. -/
noncomputable def x5_rank (source target : Crs ℝ) (context : CoordinateOperationContext ℝ) (o : CoordinateOperation ℝ) : select.Characteristics ℝ :=
  (Gen.crs.ignf_definition.deep (α := ℝ) 999999 ()).part2.iso19111_select_characteristics o context.db source target context.grid_availability
    context.alternative_grid_names (sort_extents context source target)

/-- What the user is offered, for fewer than a million operations that pass the filter. The first one is a best one: none of those that passed goes before it. The others follow
in order. Something is offered as soon as something passed. And none that passed is dropped in silence: one of the answer stands for it, unless it is, or gives way to, an operation
that is ballpark or changes nothing while another one without a grid covers the area. -/
theorem x5_select_candidates (found : Array (CoordinateOperation ℝ)) (source target : Crs ℝ) (context : CoordinateOperationContext ℝ)
    (small : (x5_passed found source target context).operations.size < 1000000) :
    let passed := (x5_passed found source target context).operations
    let answer := select_candidates found source target context
    (∀ o ∈ answer, o ∈ passed) ∧
    (∀ first, answer.toList.head? = some first → ∀ o ∈ passed, select.precedes (x5_rank source target context o) (x5_rank source target context first) = false) ∧
    (answer.toList.Pairwise fun x y => select.precedes (x5_rank source target context y) (x5_rank source target context x) = false) ∧
    (passed ≠ #[] → answer ≠ #[]) ∧
    ∀ o ∈ passed, ∃ a, X5StandsFor (Gen.crs.ignf_definition.deep (α := ℝ) 999999 ()).part0.iso19111_compound_get_accuracy
        (fun o => (Gen.crs.ignf_definition.deep (α := ℝ) 999999 ()).part2.iso19111_model_CoordinateOperation_export_to_proj_string_with_database o context.db .Single) a o ∧
      (a ∈ answer ∨ X5MadeUp a ∧ (x5_passed found source target context).contains_area_without_grid = true ∧ answer ≠ #[]) := by
  intro passed answer
  let r := Gen.crs.ignf_definition.deep (α := ℝ) 999999
  let l0 := select.sort_candidates.once r passed context.db source target context.grid_availability context.alternative_grid_names (sort_extents context source target)
  let f : Filtered ℝ := { x5_passed found source target context with operations := default }
  let l1 := remove_synthetic_null_transforms l0 f
  let l2 := remove_uninteresting_ops.once r l1
  let l3 := remove_duplicate_ops.once r l2 context.db
  have ans : answer = remove_synthetic_null_transforms l3 f := rfl
  have free : f.contains_area_without_grid = (x5_passed found source target context).contains_area_without_grid := rfl
  obtain ⟨s1, h1, c1⟩ := x5_synthetic l0 f
  obtain ⟨s2, h2, c2⟩ := x5_uninteresting r l1
  obtain ⟨s3, h3, c3⟩ := x5_duplicates r l2 context.db
  obtain ⟨s4, h4, c4⟩ := x5_synthetic l3 f
  rw [← ans] at s4 h4 c4
  have sub : answer.toList.Sublist l0.toList := s4.trans (s3.trans (s2.trans s1))
  have head : answer.toList.head? = l0.toList.head? := h4.trans (h3.trans (h2.trans h1))
  let ranked := passed.map fun o => (o, x5_rank source target context o)
  have e0 : l0 = (select.sort ranked).map Prod.fst := rfl
  have perm := (select.sort_keeps_all ranked (by simpa [ranked] using small)).1
  have own : ∀ p ∈ (select.sort ranked).toList, p.1 ∈ passed ∧ p.2 = x5_rank source target context p.1 := by
    intro p hp
    obtain ⟨o, ho, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp (perm.subset hp))
    exact ⟨ho, rfl⟩
  have all : ∀ o ∈ passed, o ∈ l0.toList := by
    intro o ho
    rw [e0, Array.toList_map]
    exact List.mem_map.mpr ⟨(o, x5_rank source target context o), perm.symm.subset (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨o, ho, rfl⟩)), rfl⟩
  have order : l0.toList.Pairwise fun x y => select.precedes (x5_rank source target context y) (x5_rank source target context x) = false := by
    rw [e0, Array.toList_map, List.pairwise_map]
    refine (select.sort_in_order ranked (by simpa [ranked] using small)).imp_of_mem fun {x y} hx hy h => ?_
    rw [← (own x hx).2, ← (own y hy).2]; exact h
  have some_left : passed ≠ #[] → answer ≠ #[] := by
    intro n e
    have : l0.toList = [] := by rw [e] at head; exact List.head?_eq_none_iff.mp head.symm
    refine n (Array.eq_empty_iff_forall_not_mem.mpr fun o ho => ?_)
    have := all o ho
    simp_all
  refine ⟨fun o ho => ?_, fun first hf o ho => ?_, order.sublist sub, some_left, fun o ho => ?_⟩
  · have := sub.subset (Array.mem_toList_iff.mpr ho)
    rw [e0, Array.toList_map] at this
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
    exact (own p hp).1
  · rw [head] at hf
    have mem := all o ho
    cases e : l0.toList with
    | nil => rw [e] at hf; cases hf
    | cons a t =>
      rw [e] at hf mem order
      cases hf
      rcases List.mem_cons.mp mem with rfl | m
      · exact Bool.eq_false_iff.mpr fun h => absurd h (by rw [select.precedes_asymm _ _ h]; exact Bool.false_ne_true)
      · exact (List.pairwise_cons.mp order).1 o m
  · have ne : answer ≠ #[] := some_left (fun e => by rw [e] at ho; exact Array.not_mem_empty _ ho)
    have up4 : ∀ a ∈ l3.toList, a ∈ answer ∨ X5MadeUp a ∧ (x5_passed found source target context).contains_area_without_grid = true ∧ answer ≠ #[] := by
      intro a ha
      rcases c4 a ha with h | ⟨h, k, _⟩
      · exact Or.inl (Array.mem_toList_iff.mp h)
      · exact Or.inr ⟨h, k, ne⟩
    rcases c1 o (all o ho) with h | ⟨h, k, _⟩
    · rcases c2 o h with h | ⟨b, hb, g⟩
      · rcases c3 o h with h | ⟨a, ha, g⟩
        · exact ⟨o, Or.inl rfl, up4 o h⟩
        · exact ⟨a, Or.inr (Or.inr (Or.inl g)), up4 a ha⟩
      · rcases c3 b hb with h | ⟨a, ha, g'⟩
        · exact ⟨b, Or.inr (Or.inl g), up4 b h⟩
        · exact ⟨a, Or.inr (Or.inr (Or.inr ⟨b, g, g'⟩)), up4 a ha⟩
    · exact ⟨o, Or.inl rfl, Or.inr ⟨h, k, ne⟩⟩

end ProjModel.X5Dropped

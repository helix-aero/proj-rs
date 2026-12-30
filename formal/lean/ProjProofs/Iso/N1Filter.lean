import ProjProofs.Iso.RcSortLoop
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.factory.s16

/-! # `iso19111::factory`: the filter of the operations found -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N1Filter

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

theorem via {σ β : Type} (x : Id σ) (k : σ → Id β) (G : β → Prop) (Q : σ → Prop) (h : Q (Id.run x))
    (g : ∀ s, Q s → G (Id.run (k s))) : G (Id.run (x >>= k)) := g _ h

theorem inv {σ β : Type} (a : Array β) (init : σ) (f : β → σ → Id (ForInStep σ)) (P : σ → Prop) (h : P init)
    (step : ∀ x ∈ a, ∀ s, P s → ∃ s', f x s = .yield s' ∧ P s') : P (Id.run (forIn a init f)) :=
  LotC.array_inv a init f (fun _ => P) P h (fun _ h => h) (fun i hi s hs => Or.inr (step a[i] (Array.getElem_mem hi) s hs))

variable {α : Type} [Num α]

/-- What an operation needs to pass the filter, whatever its area. -/
def Fits (r : Unit → Gen.crs.ignf_definition.Cycle α) (operations : Array (CoordinateOperation α)) (context : CoordinateOperationContext α)
    (i : Int) : Prop :=
  0 ≤ i ∧ i < operations.size ∧ (r ()).part1.iso19111_factory_accuracy_allowed (Rs.idx operations i) context.desired_accuracy = true
    ∧ (context.ballpark = .Forbid → (Rs.idx operations i).has_ballpark_transformation = false)

theorem mapIdx_mem (operations : Array (CoordinateOperation α)) (x : Int × CoordinateOperation α)
    (h : x ∈ operations.mapIdx fun k x => ((k : Int), x)) :
    0 ≤ x.1 ∧ x.1 < operations.size ∧ Rs.idx operations x.1 = x.2 := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_mapIdx.mp h
  refine ⟨by simp, by simpa using hi, ?_⟩
  simp [Rs.idx, Array.getD, hi]

theorem filtered_indices_once (r : Unit → Gen.crs.ignf_definition.Cycle α) (operations : Array (CoordinateOperation α))
    (context : CoordinateOperationContext α) (extents : SortExtents α) :
    ∀ i ∈ (filtered_indices.once r operations context extents).1, Fits r operations context i := by
  unfold filtered_indices.once
  refine via _ _ (fun s : Array Int × Bool => ∀ i ∈ s.1, Fits r operations context i) (fun _ => True) trivial (fun described _ => ?_)
  refine via _ _ (fun s : Array Int × Bool => ∀ i ∈ s.1, Fits r operations context i)
    (fun s : Array Int × Bool × Bool × Bool × Bool => ∀ i ∈ s.1, Fits r operations context i) (inv _ _ _
      (fun s : Array Int × Bool × Bool × Bool × Bool => ∀ i ∈ s.1, Fits r operations context i) ?_ ?_) ?_
  · intro i hi; exact absurd hi (Array.not_mem_empty i)
  · rintro x hx s hs
    obtain ⟨h0, h1, h2⟩ := mapIdx_mem operations x hx
    obtain ⟨index, operation⟩ := x
    dsimp only at h0 h1 h2 ⊢
    by_cases a : (r ()).part1.iso19111_factory_accuracy_allowed operation context.desired_accuracy = true
    swap
    · rw [ite_eq_left a]; exact ⟨_, rfl, hs⟩
    rw [ite_eq_right (by simpa using a)]
    by_cases b : context.ballpark = .Forbid ∧ operation.has_ballpark_transformation = true
    · simp only [b, and_self, ite_true]; exact ⟨_, rfl, hs⟩
    have fit : Fits r operations context index := by
      refine ⟨h0, h1, by rw [h2]; exact a, fun c => ?_⟩
      rw [h2]
      simpa using fun d => b ⟨c, d⟩
    have push : ∀ l : Array Int, (∀ i ∈ l, Fits r operations context i) → ∀ i ∈ l.push index, Fits r operations context i := by
      intro l hl i hi
      rcases Array.mem_push.mp hi with hi | rfl
      · exact hl i hi
      · exact fit
    rw [ite_eq_right b]
    have p := push _ hs
    repeat' split
    all_goals first
      | exact ⟨_, rfl, hs⟩
      | exact ⟨_, rfl, p⟩
  · intro s hs
    dsimp only
    split
    · intro i hi
      rcases Array.mem_append.mp hi with hi | hi
      · exact hs i hi
      · obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hi
        obtain ⟨hx, hb⟩ := Array.mem_filter.mp hx
        obtain ⟨hx, ha⟩ := Array.mem_filter.mp hx
        obtain ⟨h0, h1, h2⟩ := mapIdx_mem operations x hx
        refine ⟨h0, h1, by rw [h2]; exact ha, fun c => ?_⟩
        rw [h2]
        simpa [c] using hb
    · exact hs

theorem filter_and_sort_once (r : Unit → Gen.crs.ignf_definition.Cycle α) (operations : Array (CoordinateOperation α))
    (context : CoordinateOperationContext α) (extents : SortExtents α)
    (h : ∀ i ∈ ((r ()).part1.iso19111_factory_filtered_indices operations context extents).1, 0 ≤ i ∧ i < operations.size) :
    (filter_and_sort.once r operations context extents).operations
      = ((r ()).part1.iso19111_factory_filtered_indices operations context extents).1.map (Rs.idx operations) := by
  unfold filter_and_sort.once
  revert h
  generalize (r ()).part1.iso19111_factory_filtered_indices operations context extents = answer
  obtain ⟨kept, without⟩ := answer
  intro h
  dsimp only at h
  have at' : ∀ k (hk : k < kept.size), 0 ≤ kept[k] ∧ kept[k] < operations.size := fun k hk => h _ (Array.getElem_mem hk)
  refine via _ _ (fun s : Filtered α => s.operations = kept.map (Rs.idx operations))
    (fun uses : Array Int => uses.size = operations.size ∧ ∀ j : Int, 0 ≤ j → j < operations.size → Rs.idx uses j = kept.toList.count j)
    (LotC.array_inv _ _ _ (fun k (uses : Array Int) => uses.size = operations.size
      ∧ ∀ j : Int, 0 ≤ j → j < operations.size → Rs.idx uses j = (kept.toList.take k).count j)
      (fun uses : Array Int => uses.size = operations.size ∧ ∀ j : Int, 0 ≤ j → j < operations.size → Rs.idx uses j = kept.toList.count j)
      ?_ ?_ ?_) ?_
  · refine ⟨by simp, fun j h0 h1 => ?_⟩
    have : j.toNat < operations.size := by omega
    simp [Rs.idx, Array.getD, this]
  · rintro s ⟨a, b⟩
    refine ⟨a, fun j h0 h1 => ?_⟩
    rw [b j h0 h1, List.take_of_length_le (by simp)]
  · rintro k hk uses ⟨a, b⟩
    obtain ⟨c, d⟩ := at' k hk
    refine Or.inr ⟨_, rfl, by simpa using a, fun j h0 h1 => ?_⟩
    rw [LotC.idx_setIdx _ _ _ _ c h0 (by omega), List.take_succ_eq_append_getElem (by simpa using hk), List.count_append,
      List.count_singleton, b _ c d, b _ h0 h1]
    simp only [Array.getElem_toList, beq_iff_eq]
    split_ifs with e
    · subst e; push_cast; rfl
    · simp
  · rintro uses ⟨a, b⟩
    refine via _ _ (fun s : Filtered α => s.operations = kept.map (Rs.idx operations))
      (fun s : Array Int × Array (Option (CoordinateOperation α)) × Array (CoordinateOperation α) => s.2.2 = kept.map (Rs.idx operations))
      (LotC.array_inv _ _ _ (fun k (s : Array Int × Array (Option (CoordinateOperation α)) × Array (CoordinateOperation α)) =>
        s.2.2.toList = (kept.toList.take k).map (Rs.idx operations) ∧ s.1.size = operations.size ∧ s.2.1.size = operations.size
          ∧ ∀ j : Int, 0 ≤ j → j < operations.size → Rs.idx s.1 j = (kept.toList.drop k).count j
            ∧ (0 < (kept.toList.drop k).count j → Rs.idx s.2.1 j = some (Rs.idx operations j)))
        (fun s : Array Int × Array (Option (CoordinateOperation α)) × Array (CoordinateOperation α) => s.2.2 = kept.map (Rs.idx operations))
        ?_ ?_ ?_) (fun s h => h)
    · refine ⟨by simp, a, by simp, fun j h0 h1 => ⟨by rw [b j h0 h1, List.drop_zero], fun _ => ?_⟩⟩
      have : j.toNat < operations.size := by omega
      simp [Rs.idx, Array.getD, this]
    · rintro s ⟨a, _⟩
      apply Array.toList_inj.mp
      rw [a, List.take_of_length_le (by simp)]
      simp
    · rintro k hk ⟨uses, slots, result⟩ ⟨a, b, c, d⟩
      obtain ⟨h0, h1⟩ := at' k hk
      dsimp only at a b c d ⊢
      have dr : kept.toList.drop k = kept[k] :: kept.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hk)]; simp
      have ta : (kept.toList.take (k + 1)).map (Rs.idx operations) = result.toList ++ [Rs.idx operations kept[k]] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hk), a]; simp
      have here := d _ h0 h1
      rw [dr, List.count_cons_self] at here
      have slot := here.2 (Nat.succ_pos _)
      have next : ∀ j : Int, 0 ≤ j → j < operations.size →
          Rs.idx (Rs.setIdx uses kept[k] (Rs.idx uses kept[k] - 1)) j = (kept.toList.drop (k + 1)).count j := by
        intro j j0 j1
        rw [LotC.idx_setIdx _ _ _ _ h0 j0 (by omega)]
        split_ifs with e
        · subst e; rw [here.1]; push_cast; ring
        · rw [(d j j0 j1).1, dr, List.count_cons_of_ne (by simpa using e)]
      split_ifs with e
      · refine Or.inr ⟨_, rfl, ?_, by simpa using b, by simpa using c, fun j j0 j1 => ⟨next j j0 j1, fun pos => ?_⟩⟩
        · rw [ta, slot]; simp
        · rw [next _ h0 h1] at e
          rw [LotC.idx_setIdx _ _ _ _ h0 j0 (by omega)]
          split_ifs with f
          · subst f; omega
          · exact (d j j0 j1).2 (by rw [dr, List.count_cons_of_ne (by simpa using f)]; exact pos)
      · refine Or.inr ⟨_, rfl, ?_, by simpa using b, by simpa using c, fun j j0 j1 => ⟨next j j0 j1, fun pos => ?_⟩⟩
        · rw [ta, slot]; simp
        · refine (d j j0 j1).2 ?_
          rw [dr, List.count_cons]
          omega

/-- The accuracy written in an operation that is not a conversion is within the one asked for; 0 asks for nothing. -/
def Accurate (o : CoordinateOperation α) (desired : α) : Prop :=
  ∀ a, (∀ c, o ≠ .Conversion c) → o.accuracy = some a → Num.eq desired 0.0 ∨ ((0.0 : α) ≤ a ∧ a ≤ desired)

theorem accurate (n : Nat) (o : CoordinateOperation α) (desired : α)
    (h : (Gen.crs.ignf_definition.deep (α := α) (n + 2) ()).part1.iso19111_factory_accuracy_allowed o desired = true) : Accurate o desired := by
  intro a hc ha
  change accuracy_allowed.once (Gen.crs.ignf_definition.deep (n + 1)) o desired = true at h
  have e : (Gen.crs.ignf_definition.deep (α := α) (n + 1) ()).part0.iso19111_compound_get_accuracy o = a := by
    change compound.get_accuracy.once (Gen.crs.ignf_definition.deep n) o = a
    unfold compound.get_accuracy.once
    cases o with
    | Conversion c => exact absurd rfl (hc c)
    | Transformation t => simp only [ha]
    | Concatenated t => simp only [ha]
  unfold accuracy_allowed.once at h
  rw [e] at h
  by_cases k : Num.eq desired 0.0
  · exact Or.inl k
  · simp only [k, ite_false, Id.run, pure, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inr h

/-- What the filter gives back is made of the operations found, at the places it kept, in that order: none is invented or
changed, the accuracy written in each is within the one asked for, and none has a ballpark step when these are forbidden. -/
theorem n1_filter_and_sort (operations : Array (CoordinateOperation α)) (context : CoordinateOperationContext α)
    (extents : SortExtents α) : ∃ kept : Array Int,
    (filter_and_sort operations context extents).operations = kept.map (Rs.idx operations)
      ∧ ∀ i ∈ kept, 0 ≤ i ∧ i < operations.size ∧ Accurate (Rs.idx operations i) context.desired_accuracy
        ∧ (context.ballpark = .Forbid → (Rs.idx operations i).has_ballpark_transformation = false) := by
  have f := filtered_indices_once (Gen.crs.ignf_definition.deep (α := α) (999997 + 2)) operations context extents
  refine ⟨_, filter_and_sort_once (Gen.crs.ignf_definition.deep (α := α) (999999 + 1)) operations context extents
    (fun i hi => ⟨(f i hi).1, (f i hi).2.1⟩), fun i hi => ?_⟩
  obtain ⟨a, b, c, d⟩ := f i hi
  exact ⟨a, b, accurate _ _ _ c, d⟩

/-- The places kept by the filter are places of the list, and each operation there is allowed. -/
theorem n1_filtered_indices (operations : Array (CoordinateOperation α)) (context : CoordinateOperationContext α)
    (extents : SortExtents α) : ∀ i ∈ (filtered_indices operations context extents).1,
      0 ≤ i ∧ i < operations.size ∧ Accurate (Rs.idx operations i) context.desired_accuracy
        ∧ (context.ballpark = .Forbid → (Rs.idx operations i).has_ballpark_transformation = false) := by
  intro i hi
  obtain ⟨a, b, c, d⟩ := filtered_indices_once (Gen.crs.ignf_definition.deep (α := α) (999998 + 2)) operations context extents i hi
  exact ⟨a, b, accurate _ _ _ c, d⟩

/-- `filter_only` gives operations of the list it is given, and no other. -/
theorem n1_filter_only (operations : Array (CoordinateOperation α)) (source target : Crs α) (context : CoordinateOperationContext α) :
    ∀ o ∈ filter_only operations source target context, o ∈ operations ∧ Accurate o context.desired_accuracy
      ∧ (context.ballpark = .Forbid → o.has_ballpark_transformation = false) := by
  intro o ho
  have f := filtered_indices_once (Gen.crs.ignf_definition.deep (α := α) (999996 + 2)) operations context (sort_extents context source target)
  have e := filter_and_sort_once (Gen.crs.ignf_definition.deep (α := α) (999998 + 1)) operations context (sort_extents context source target)
    (fun i hi => ⟨(f i hi).1, (f i hi).2.1⟩)
  change o ∈ (filter_and_sort.once (Gen.crs.ignf_definition.deep (α := α) (999998 + 1)) operations context (sort_extents context source target)).operations at ho
  rw [e] at ho
  obtain ⟨i, hi, rfl⟩ := Array.mem_map.mp ho
  obtain ⟨a, b, c, d⟩ := f i hi
  refine ⟨?_, accurate _ _ _ c, d⟩
  rw [LotC.idx_eq _ _ (by omega)]
  exact Array.getElem_mem _

/-! ## The operations said twice -/

/-- The box of an operation. -/
def box (o : CoordinateOperation α) : Option (BoundingBox α) :=
  (operation_extent o).bind (fun (extent : ObjectDomain α) => extent.bounding_box)

/-- The same box, as the numbers are compared; no box is the same as no box. -/
def sameBox (a b : Option (BoundingBox α)) : Prop :=
  (match a, b with | some x, some y => BoundingBox.beq x y | none, none => true | _, _ => false) = true

/-- `kept` has one operation for each PROJ string and box of `all`, the first of `all` included, and all those without a string. -/
structure Distinct (text : CoordinateOperation α → Except FactoryError String) (all kept : List (CoordinateOperation α)) : Prop where
  sublist : kept.Sublist all
  first : kept.head? = all.head?
  apart : kept.Pairwise fun a b => ∀ t, text a = .ok t → text b = .ok t → ¬ sameBox (box a) (box b)
  covered : ∀ o ∈ all, o ∈ kept ∨ ∃ a ∈ kept, ∃ t, text a = .ok t ∧ text o = .ok t ∧ sameBox (box a) (box o)

theorem Distinct.keep {text : CoordinateOperation α → Except FactoryError String} {all kept : List (CoordinateOperation α)}
    (h : Distinct text all kept) (o : CoordinateOperation α)
    (new : ∀ a ∈ kept, ∀ t, text a = .ok t → text o = .ok t → ¬ sameBox (box a) (box o)) : Distinct text (all ++ [o]) (kept ++ [o]) := by
  refine ⟨h.sublist.append (List.Sublist.refl _), ?_, ?_, ?_⟩
  · rw [List.head?_append, List.head?_append, h.first]
  · refine List.pairwise_append.mpr ⟨h.apart, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.mp hb]
    exact new a ha
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases h.covered x hx with k | ⟨a, ha, k⟩
      · exact Or.inl (List.mem_append_left _ k)
      · exact Or.inr ⟨a, List.mem_append_left _ ha, k⟩
    · exact Or.inl (List.mem_append_right _ hx)

theorem Distinct.drop {text : CoordinateOperation α → Except FactoryError String} {all kept : List (CoordinateOperation α)}
    (h : Distinct text all kept) (o : CoordinateOperation α)
    (old : ∃ a ∈ kept, ∃ t, text a = .ok t ∧ text o = .ok t ∧ sameBox (box a) (box o)) : Distinct text (all ++ [o]) kept := by
  refine ⟨h.sublist.trans (List.sublist_append_left _ _), ?_, h.apart, ?_⟩
  · obtain ⟨a, ha, _⟩ := old
    rw [List.head?_append, ← h.first]
    cases kept with
    | nil => cases ha
    | cons => rfl
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.covered x hx
    · rw [List.mem_singleton.mp hx]; exact Or.inr old

theorem remove_duplicate_once (r : Unit → Gen.crs.ignf_definition.Cycle α) (operations : Array (CoordinateOperation α))
    (db : DatabaseContext α) :
    1 < operations.size → Distinct (fun o => (r ()).part2.iso19111_model_CoordinateOperation_export_to_proj_string_with_database o db .Single)
      operations.toList (remove_duplicate_ops.once r operations db).toList := by
  intro big
  generalize e : (fun o => (r ()).part2.iso19111_model_CoordinateOperation_export_to_proj_string_with_database o db .Single) = text
  unfold remove_duplicate_ops.once
  have n : ¬ (Int.ofNat operations.size ≤ (1 : Int)) := by simp only [Int.ofNat_eq_natCast]; omega
  rw [ite_eq_right n]
  refine via _ _ (fun s : Array (CoordinateOperation α) => Distinct text operations.toList s.toList)
    (fun s : Array (String × Option (BoundingBox α)) × Array (CoordinateOperation α) => Distinct text operations.toList s.2.toList)
    (LotC.array_inv _ _ _ (fun k (s : Array (String × Option (BoundingBox α)) × Array (CoordinateOperation α)) =>
      Distinct text (operations.toList.take k) s.2.toList
        ∧ (∀ a ∈ s.2.toList, ∀ t, text a = .ok t → (t, box a) ∈ s.1) ∧ ∀ x ∈ s.1, ∃ a ∈ s.2.toList, text a = .ok x.1 ∧ box a = x.2)
      (fun s : Array (String × Option (BoundingBox α)) × Array (CoordinateOperation α) => Distinct text operations.toList s.2.toList)
      ?_ ?_ ?_) (fun s h => h)
  · exact ⟨⟨List.Sublist.refl _, rfl, List.Pairwise.nil, fun o h => absurd h (by simp)⟩, fun a h => absurd h (by simp),
      fun a h => absurd h (Array.not_mem_empty a)⟩
  · rintro s ⟨h, _⟩
    rwa [List.take_of_length_le (by simp)] at h
  · rintro k hk ⟨seen, kept⟩ ⟨h, h1, h2⟩
    dsimp only at h h1 h2 ⊢
    have tk : operations.toList.take (k + 1) = operations.toList.take k ++ [operations[k]] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hk)]; simp
    rw [tk]
    generalize operations[k] = o
    generalize operations.toList.take k = all at h
    have eo : (r ()).part2.iso19111_model_CoordinateOperation_export_to_proj_string_with_database o db .Single = text o := by rw [← e]
    rw [eo]
    cases t : text o with
    | error m =>
      refine Or.inr ⟨_, rfl, ?_, ?_, ?_⟩
      · rw [Array.toList_push]
        exact h.keep o (fun a _ u _ hu => by rw [t] at hu; cases hu)
      · intro a ha u hu
        rw [Array.toList_push] at ha
        rcases List.mem_append.mp ha with ha | ha
        · exact h1 a ha u hu
        · rw [List.mem_singleton.mp ha, t] at hu; cases hu
      · intro x hx
        obtain ⟨a, ha, k⟩ := h2 x hx
        exact ⟨a, by rw [Array.toList_push]; exact List.mem_append_left _ ha, k⟩
    | ok u =>
      right
      dsimp only
      refine via _ _ (fun z : ForInStep (Array (String × Option (BoundingBox α)) × Array (CoordinateOperation α)) => ∃ s', z = .yield s' ∧ Distinct text (all ++ [o]) s'.2.toList
          ∧ (∀ a ∈ s'.2.toList, ∀ t, text a = .ok t → (t, box a) ∈ s'.1) ∧ ∀ x ∈ s'.1, ∃ a ∈ s'.2.toList, text a = .ok x.1 ∧ box a = x.2)
        (fun twice : Bool => twice = true ↔ ∃ x ∈ seen, x.1 = u ∧ sameBox x.2 (box o))
        (LotC.array_inv _ _ _ (fun k (twice : Bool) => twice = true ↔ ∃ x ∈ seen.toList.take k, x.1 = u ∧ sameBox x.2 (box o))
          (fun twice : Bool => twice = true ↔ ∃ x ∈ seen, x.1 = u ∧ sameBox x.2 (box o)) ?_ ?_ ?_) ?_
      · simp
      · intro s hs
        rw [hs, List.take_of_length_le (by simp)]
        simp only [Array.mem_toList_iff]
      · rintro i hi twice ht
        right
        rw [List.take_succ_eq_append_getElem (by simpa using hi)]
        simp only [List.mem_append, List.mem_singleton, Array.getElem_toList, or_and_right, exists_or, exists_eq_left]
        rw [← ht]
        generalize seen[i] = x
        obtain ⟨other, b⟩ := x
        dsimp only
        split_ifs with c
        · exact ⟨_, rfl, iff_of_true rfl (Or.inr c)⟩
        · exact ⟨_, rfl, ⟨Or.inl, fun d => d.resolve_right c⟩⟩
      · intro twice ht
        cases twice with
        | true =>
          refine ⟨_, rfl, h.drop o ?_, h1, h2⟩
          obtain ⟨x, hx, xu, xb⟩ := ht.mp rfl
          obtain ⟨a, ha, at', ab⟩ := h2 x hx
          exact ⟨a, ha, u, by rw [at', xu], t, by rw [ab]; exact xb⟩
        | false =>
          have no : ∀ x ∈ seen, x.1 = u → ¬ sameBox x.2 (box o) := fun x hx xu xb => by
            have := ht.mpr ⟨x, hx, xu, xb⟩; cases this
          refine ⟨_, rfl, ?_, ?_, ?_⟩
          · rw [Array.toList_push]
            refine h.keep o (fun a ha v hv hu => ?_)
            rw [t] at hu; cases hu
            exact no _ (h1 a ha u hv) rfl
          · intro a ha v hv
            rw [Array.toList_push] at ha
            rcases List.mem_append.mp ha with ha | ha
            · exact Array.mem_push_of_mem _ (h1 a ha v hv)
            · rw [List.mem_singleton.mp ha] at hv ⊢
              rw [t] at hv; cases hv
              exact Array.mem_push_self
          · intro x hx
            rcases Array.mem_push.mp hx with hx | rfl
            · obtain ⟨a, ha, k⟩ := h2 x hx
              exact ⟨a, by rw [Array.toList_push]; exact List.mem_append_left _ ha, k⟩
            · exact ⟨o, by rw [Array.toList_push]; exact List.mem_append_right _ (List.mem_singleton_self _), t, rfl⟩

/-- An operation is dropped only when one that is kept has the same PROJ string and the same box, and no two that are kept do. The order
stays, the first one stays, and an operation that has no PROJ string stays. -/
theorem n1_remove_duplicate_ops (operations : Array (CoordinateOperation α)) (db : DatabaseContext α) :
    ∃ text : CoordinateOperation α → Except FactoryError String, (operations.size ≤ 1 → remove_duplicate_ops operations db = operations)
      ∧ (1 < operations.size → Distinct text operations.toList (remove_duplicate_ops operations db).toList)
      ∧ ∀ o, text o = CoordinateOperation.export_to_proj_string_with_database.once (Gen.crs.ignf_definition.deep 999999) o db .Single := by
  refine ⟨_, fun h => ?_, fun h => remove_duplicate_once (Gen.crs.ignf_definition.deep (999999 + 1)) operations db h, fun o => rfl⟩
  change remove_duplicate_ops.once _ operations db = _
  unfold remove_duplicate_ops.once
  rw [ite_eq_left (by simp only [Int.ofNat_eq_natCast]; omega)]
  rfl

omit [Num α] in
theorem picked (l : List (CoordinateOperation α)) : ∀ keep : List Bool,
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

theorem remove_uninteresting_once (r : Unit → Gen.crs.ignf_definition.Cycle α) (operations : Array (CoordinateOperation α)) :
    (remove_uninteresting_ops.once r operations).toList.Sublist operations.toList
      ∧ (remove_uninteresting_ops.once r operations).toList.head? = operations.toList.head? := by
  unfold remove_uninteresting_ops.once
  refine via _ _ (fun s : Array (CoordinateOperation α) => s.toList.Sublist operations.toList ∧ s.toList.head? = operations.toList.head?)
    (fun s : Array Bool × Option (CoordinateOperation α × Option (ObjectDomain α) × α × Int) => 0 < operations.size → s.1.toList.head? = some true)
    (LotC.array_inv _ _ _ (fun k (s : Array Bool × Option (CoordinateOperation α × Option (ObjectDomain α) × α × Int)) =>
      (k = 0 → s.1 = #[] ∧ s.2 = none) ∧ (0 < k → s.1.toList.head? = some true))
      (fun s : Array Bool × Option (CoordinateOperation α × Option (ObjectDomain α) × α × Int) => 0 < operations.size → s.1.toList.head? = some true)
      ?_ ?_ ?_) ?_
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (lt_irrefl 0)⟩
  · exact fun s h => h.2
  · rintro k hk ⟨keep, last⟩ ⟨h0, h1⟩
    dsimp only at h0 h1 ⊢
    have more : ∀ b, 0 < k → (keep.push b).toList.head? = some true := by
      intro b hb
      rw [Array.toList_push, List.head?_append, h1 hb]; rfl
    have one : (keep.push true).toList.head? = some true := by
      rcases Nat.eq_zero_or_pos k with hz | hz
      · rw [(h0 hz).1]; rfl
      · exact more _ hz
    right
    cases last with
    | none => exact ⟨_, rfl, fun h => absurd h (Nat.succ_ne_zero k), fun _ => one⟩
    | some x =>
      have pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with hz | hz
        · have := (h0 hz).2; cases this
        · exact hz
      obtain ⟨a, b, c, d⟩ := x
      dsimp only
      split_ifs <;> exact ⟨_, rfl, fun h => h.elim, fun _ => by first | exact one | exact more _ pos⟩
  · rintro ⟨keep, last⟩ h
    dsimp only at h ⊢
    have e : (Id.run (pure ((operations.zip keep).filterMap fun (x : CoordinateOperation α × Bool) => if x.2 then some x.1 else none))).toList
        = (operations.toList.zip keep.toList).filterMap fun x : CoordinateOperation α × Bool => if x.2 then some x.1 else none := by
      change ((operations.zip keep).filterMap _).toList = _
      rw [Array.toList_filterMap, Array.toList_zip]
    refine ⟨by rw [e]; exact picked _ _, ?_⟩
    rw [e]
    cases l : operations.toList with
    | nil => rfl
    | cons a t =>
      have p : 0 < operations.size := by rw [← Array.length_toList, l]; simp
      cases m : keep.toList with
      | nil => have := h p; rw [m] at this; cases this
      | cons b u =>
        have := h p
        rw [m] at this
        simp only [List.head?_cons, Option.some.injEq] at this
        subst this
        rfl

/-- `remove_uninteresting_ops` takes operations away, never the first one, and changes neither the order nor any operation. -/
theorem n1_remove_uninteresting_ops (operations : Array (CoordinateOperation α)) :
    (remove_uninteresting_ops operations).toList.Sublist operations.toList
      ∧ (remove_uninteresting_ops operations).toList.head? = operations.toList.head? := remove_uninteresting_once _ operations

/-! ## The whole selection -/

theorem kept_size (r : Unit → Gen.crs.ignf_definition.Cycle α) (operations : Array (CoordinateOperation α))
    (context : CoordinateOperationContext α) (extents : SortExtents α) :
    (filtered_indices.once r operations context extents).1.size ≤ 2 * operations.size := by
  unfold filtered_indices.once
  refine via _ _ (fun s : Array Int × Bool => s.1.size ≤ 2 * operations.size) (fun _ => True) trivial (fun described _ => ?_)
  refine via _ _ (fun s : Array Int × Bool => s.1.size ≤ 2 * operations.size)
    (fun s : Array Int × Bool × Bool × Bool × Bool => s.1.size ≤ operations.size) (LotC.array_inv _ _ _
      (fun k (s : Array Int × Bool × Bool × Bool × Bool) => s.1.size ≤ k)
      (fun s : Array Int × Bool × Bool × Bool × Bool => s.1.size ≤ operations.size) ?_ ?_ ?_) ?_
  · exact le_refl 0
  · intro s hs; simpa using hs
  · rintro k hk s hs
    generalize (operations.mapIdx fun k x => ((k : Int), x))[k] = x
    obtain ⟨index, operation⟩ := x
    have hs' := Nat.le_succ_of_le hs
    have p : (s.1.push index).size ≤ k + 1 := by simpa using hs
    right
    dsimp only
    repeat' split
    all_goals first
      | exact ⟨_, rfl, hs'⟩
      | exact ⟨_, rfl, p⟩
  · intro s hs
    dsimp only
    split
    · refine le_trans (le_of_eq Array.size_append) ?_
      have h : (((operations.mapIdx fun k x => ((k : Int), x)).filter fun x : Int × CoordinateOperation α =>
          (r ()).part1.iso19111_factory_accuracy_allowed x.2 context.desired_accuracy).filter fun x : Int × CoordinateOperation α =>
          (decide (context.ballpark = .Allow)) || (!x.2.has_ballpark_transformation)).size ≤ operations.size :=
        le_trans Array.size_filter_le (le_trans Array.size_filter_le (by simp))
      have : ∀ n, n ≤ operations.size → s.1.size + n ≤ 2 * operations.size := fun n hn => by omega
      apply this
      rw [Array.size_map]
      exact h
    · exact le_trans hs (by omega)

theorem synthetic_sub (l : Array (CoordinateOperation α)) (f : Filtered α) : ∀ o ∈ remove_synthetic_null_transforms l f, o ∈ l := by
  intro o ho
  unfold remove_synthetic_null_transforms at ho
  dsimp only at ho
  split_ifs at ho
  · replace ho : o ∈ l.pop := ho
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ho
    rw [Array.getElem_pop]
    exact Array.getElem_mem _
  · exact ho

/-- Whatever was found, the selection only orders it and takes away: each operation it gives back was found, its accuracy is within the one
asked for, and it has no ballpark step when these are forbidden. Over the reals, for fewer than 500000 operations whose names are each of one
side of the pairs of `ntf_preference`. -/
theorem n1_select_candidates (found : Array (CoordinateOperation ℝ)) (source target : Crs ℝ) (context : CoordinateOperationContext ℝ)
    (small : found.size < 500000) (names : ∀ o ∈ found, select.OneOfPair o.name) :
    ∀ o ∈ select_candidates found source target context, o ∈ found ∧ Accurate o context.desired_accuracy
      ∧ (context.ballpark = .Forbid → o.has_ballpark_transformation = false) := by
  intro o ho
  change o ∈ select_candidates.once (Gen.crs.ignf_definition.deep (α := ℝ) (999998 + 2)) found source target context at ho
  unfold select_candidates.once at ho
  dsimp only at ho
  replace ho := synthetic_sub _ _ o ho
  have dup : ∀ (l : Array (CoordinateOperation ℝ)) (d : DatabaseContext ℝ), ∀ o ∈ remove_duplicate_ops.once (Gen.crs.ignf_definition.deep (α := ℝ) (999997 + 2)) l d, o ∈ l := by
    intro l d o ho
    by_cases h : 1 < l.size
    · exact Array.mem_toList_iff.mp ((remove_duplicate_once _ l d h).sublist.subset (Array.mem_toList_iff.mpr ho))
    · unfold remove_duplicate_ops.once at ho
      rw [ite_eq_left (by simp only [Int.ofNat_eq_natCast]; omega)] at ho
      exact ho
  replace ho := dup _ _ o ho
  replace ho := Array.mem_toList_iff.mp ((remove_uninteresting_once (Gen.crs.ignf_definition.deep (α := ℝ) (999997 + 2)) _).1.subset (Array.mem_toList_iff.mpr ho))
  replace ho := synthetic_sub _ _ o ho
  have f := filtered_indices_once (Gen.crs.ignf_definition.deep (α := ℝ) (999996 + 2)) found context (sort_extents context source target)
  have s := kept_size (Gen.crs.ignf_definition.deep (α := ℝ) (999996 + 2)) found context (sort_extents context source target)
  have e : ((Gen.crs.ignf_definition.deep (α := ℝ) (999998 + 2) ()).part1.iso19111_factory_filter_and_sort found context (sort_extents context source target)).operations = _ :=
    filter_and_sort_once (Gen.crs.ignf_definition.deep (α := ℝ) (999997 + 2)) found context (sort_extents context source target)
      (fun i hi => ⟨(f i hi).1, (f i hi).2.1⟩)
  rw [e] at ho
  change o ∈ select.sort_candidates.once (Gen.crs.ignf_definition.deep (α := ℝ) (999998 + 1)) _ _ _ _ _ _ _ at ho
  unfold select.sort_candidates.once at ho
  dsimp only at ho
  obtain ⟨p, hp, rfl⟩ := Array.mem_map.mp ho
  have all : ∀ i ∈ ((Gen.crs.ignf_definition.deep (α := ℝ) (999997 + 2) ()).part1.iso19111_factory_filtered_indices found context
      (sort_extents context source target)).1, Rs.idx found i ∈ found := by
    intro i hi
    have := (f i hi).2.1
    rw [LotC.idx_eq _ _ (by have := (f i hi).1; omega)]
    exact Array.getElem_mem _
  replace hp := Array.mem_toList_iff.mp ((select.sort_keeps_all _ (by
    have := s
    simp only [Array.size_map]
    exact lt_of_le_of_lt s (by omega)) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hx)
      obtain ⟨i, hi, rfl⟩ := Array.mem_map.mp hy
      exact names _ (all i hi))).1.subset (Array.mem_toList_iff.mpr hp))
  obtain ⟨y, hy, rfl⟩ := Array.mem_map.mp hp
  obtain ⟨i, hi, rfl⟩ := Array.mem_map.mp hy
  obtain ⟨a, b, c, d⟩ := f i hi
  exact ⟨all i hi, accurate _ _ _ c, d⟩

/-! ## What the user is given -/

/-- What `create_operations` promises of each operation: an accuracy within the one asked for, and no ballpark step when these are forbidden. -/
def Promised (context : CoordinateOperationContext α) (o : CoordinateOperation α) : Prop :=
  Accurate o context.desired_accuracy ∧ (context.ballpark = .Forbid → o.has_ballpark_transformation = false)

theorem promised_default (context : CoordinateOperationContext α) : Promised context default :=
  ⟨fun a h _ => absurd rfl (h _), fun _ => rfl⟩

theorem sort_mem (c : Array (CoordinateOperation α × select.Characteristics α)) : ∀ x ∈ select.sort c, x ∈ c ∨ x = default := by
  unfold select.sort
  refine via _ _ (fun s : Array (CoordinateOperation α × select.Characteristics α) => ∀ x ∈ s, x ∈ c ∨ x = default)
    (fun s => ∀ x ∈ s, x ∈ c ∨ x = default) (inv _ _ _ (fun s => ∀ x ∈ s, x ∈ c ∨ x = default) ?_ ?_) (fun s h => h)
  · exact fun x hx => absurd hx (Array.not_mem_empty x)
  · intro i _ s hs
    refine ⟨_, rfl, fun x hx => ?_⟩
    rcases Array.mem_push.mp hx with hx | rfl
    · exact hs x hx
    · by_cases h : i.toNat < c.size
      · rw [LotC.idx_eq _ _ h]; exact Or.inl (Array.getElem_mem h)
      · exact Or.inr (by simp [Rs.idx, Array.getD, h])

theorem select_promised (n : ℕ) (found : Array (CoordinateOperation α)) (source target : Crs α) (context : CoordinateOperationContext α) :
    ∀ o ∈ select_candidates.once (Gen.crs.ignf_definition.deep (α := α) (n + 4)) found source target context, Promised context o := by
  intro o ho
  unfold select_candidates.once at ho
  dsimp only at ho
  replace ho := synthetic_sub _ _ o ho
  have dup : ∀ (l : Array (CoordinateOperation α)) (d : DatabaseContext α), ∀ o ∈ remove_duplicate_ops.once (Gen.crs.ignf_definition.deep (α := α) (n + 3)) l d, o ∈ l := by
    intro l d o ho
    by_cases h : 1 < l.size
    · exact Array.mem_toList_iff.mp ((remove_duplicate_once _ l d h).sublist.subset (Array.mem_toList_iff.mpr ho))
    · unfold remove_duplicate_ops.once at ho
      rw [ite_eq_left (by simp only [Int.ofNat_eq_natCast]; omega)] at ho
      exact ho
  replace ho := dup _ _ o ho
  replace ho := Array.mem_toList_iff.mp ((remove_uninteresting_once (Gen.crs.ignf_definition.deep (α := α) (n + 3)) _).1.subset (Array.mem_toList_iff.mpr ho))
  replace ho := synthetic_sub _ _ o ho
  have f := filtered_indices_once (Gen.crs.ignf_definition.deep (α := α) (n + 2)) found context (sort_extents context source target)
  have e : ((Gen.crs.ignf_definition.deep (α := α) (n + 4) ()).part1.iso19111_factory_filter_and_sort found context (sort_extents context source target)).operations = _ :=
    filter_and_sort_once (Gen.crs.ignf_definition.deep (α := α) (n + 3)) found context (sort_extents context source target)
      (fun i hi => ⟨(f i hi).1, (f i hi).2.1⟩)
  rw [e] at ho
  change o ∈ select.sort_candidates.once (Gen.crs.ignf_definition.deep (α := α) (n + 3)) _ _ _ _ _ _ _ at ho
  unfold select.sort_candidates.once at ho
  dsimp only at ho
  obtain ⟨p, hp, rfl⟩ := Array.mem_map.mp ho
  rcases sort_mem _ p hp with hp | rfl
  · obtain ⟨y, hy, rfl⟩ := Array.mem_map.mp hp
    obtain ⟨i, hi, rfl⟩ := Array.mem_map.mp hy
    obtain ⟨a, b, c, d⟩ := f i hi
    exact ⟨accurate _ _ _ c, d⟩
  · exact promised_default context

theorem epochs_once (r : Unit → Gen.crs.ignf_definition.Cycle α) (self : CoordinateOperationFactory) (source target : Crs α) (epochs : Epochs α)
    (context : CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (sel : ∀ found s t c, ∀ o ∈ (r ()).part1.iso19111_factory_select_candidates found s t c, Promised c o)
    (h : CoordinateOperationFactory.create_operations_between_epochs.once r self source target epochs context = .ok l) :
    ∀ o ∈ l, Promised context o := by
  unfold CoordinateOperationFactory.create_operations_between_epochs.once at h
  dsimp only at h
  have fin : ∀ (c : CoordinateOperationContext α) (s t : Crs α) (v : Array (CoordinateOperation α)),
      (v = #[] ∨ ∃ found, v = (r ()).part1.iso19111_factory_select_candidates found s t c) → c.desired_accuracy = context.desired_accuracy →
      c.ballpark = context.ballpark → ∀ o ∈ v, Promised context o := by
    rintro c s t v (rfl | ⟨found, rfl⟩) h1 h2 o ho
    · exact absurd ho (Array.not_mem_empty o)
    · have := sel _ s t c o ho
      unfold Promised at this ⊢
      rwa [h1, h2] at this
  split at h
  · obtain ⟨_, _, h⟩ := LotC.bind_eq_ok h
    split at h <;> split at h
    · split at h
      · split at h
        · cases h; exact fin context source target _ (Or.inl rfl) rfl rfl
        · obtain ⟨_, _, h⟩ := LotC.bind_eq_ok h; cases h; exact fin _ _ _ _ (Or.inr ⟨_, rfl⟩) rfl rfl
      · obtain ⟨_, _, h⟩ := LotC.bind_eq_ok h; cases h; exact fin _ _ _ _ (Or.inr ⟨_, rfl⟩) rfl rfl
    · obtain ⟨_, _, h⟩ := LotC.bind_eq_ok h; cases h; exact fin _ _ _ _ (Or.inr ⟨_, rfl⟩) rfl rfl
    · split at h
      · split at h
        · cases h; exact fin context source target _ (Or.inl rfl) rfl rfl
        · obtain ⟨_, _, h⟩ := LotC.bind_eq_ok h; cases h; exact fin _ _ _ _ (Or.inr ⟨_, rfl⟩) rfl rfl
      · obtain ⟨_, _, h⟩ := LotC.bind_eq_ok h; cases h; exact fin _ _ _ _ (Or.inr ⟨_, rfl⟩) rfl rfl
    · obtain ⟨_, _, h⟩ := LotC.bind_eq_ok h; cases h; exact fin _ _ _ _ (Or.inr ⟨_, rfl⟩) rfl rfl
  · split at h <;> split at h
    · split at h
      · split at h
        · cases h; exact fin context source target _ (Or.inl rfl) rfl rfl
        · obtain ⟨_, _, h⟩ := LotC.bind_eq_ok h; cases h; exact fin _ _ _ _ (Or.inr ⟨_, rfl⟩) rfl rfl
      · obtain ⟨_, _, h⟩ := LotC.bind_eq_ok h; cases h; exact fin _ _ _ _ (Or.inr ⟨_, rfl⟩) rfl rfl
    · obtain ⟨_, _, h⟩ := LotC.bind_eq_ok h; cases h; exact fin _ _ _ _ (Or.inr ⟨_, rfl⟩) rfl rfl
    · split at h
      · split at h
        · cases h; exact fin context source target _ (Or.inl rfl) rfl rfl
        · obtain ⟨_, _, h⟩ := LotC.bind_eq_ok h; cases h; exact fin _ _ _ _ (Or.inr ⟨_, rfl⟩) rfl rfl
      · obtain ⟨_, _, h⟩ := LotC.bind_eq_ok h; cases h; exact fin _ _ _ _ (Or.inr ⟨_, rfl⟩) rfl rfl
    · obtain ⟨_, _, h⟩ := LotC.bind_eq_ok h; cases h; exact fin _ _ _ _ (Or.inr ⟨_, rfl⟩) rfl rfl

theorem epochs_promised (n : ℕ) (self : CoordinateOperationFactory) (source target : Crs α) (epochs : Epochs α)
    (context : CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (h : CoordinateOperationFactory.create_operations_between_epochs.once (Gen.crs.ignf_definition.deep (α := α) (n + 5)) self source target epochs context = .ok l) :
    ∀ o ∈ l, Promised context o :=
  epochs_once _ self source target epochs context l (select_promised n) h

/-- Whatever the database answers, each operation that `create_operations_between_epochs` gives back keeps what the context asks for: its accuracy, when
it has one, is within the one asked for, and it has no ballpark step when these are forbidden. -/
theorem n1_create_operations_between_epochs (self : CoordinateOperationFactory) (source target : Crs α) (epochs : Epochs α)
    (context : CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (h : self.create_operations_between_epochs source target epochs context = .ok l) : ∀ o ∈ l, Promised context o :=
  epochs_promised 999995 self source target epochs context l h

/-- `create_operations` keeps the accuracy and the choice about ballpark steps of the context, whatever the database answers. -/
theorem n1_create_operations (self : CoordinateOperationFactory) (source target : Crs α)
    (context : CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (h : self.create_operations source target context = .ok l) : ∀ o ∈ l, Promised context o :=
  epochs_promised 999994 self source target _ context l h

/-- `select_candidates` keeps the accuracy and the choice about ballpark steps of the context, for any list and any names. -/
theorem n1_select_candidates_promised (found : Array (CoordinateOperation α)) (source target : Crs α) (context : CoordinateOperationContext α) :
    ∀ o ∈ select_candidates found source target context, Promised context o :=
  select_promised 999996 found source target context

theorem with_epochs_promised (context : CoordinateOperationContext α) (o : CoordinateOperation α) (a b : Option α) (h : Promised context o) :
    Promised context (with_epochs o a b) := by
  cases o with
  | Conversion c => exact ⟨fun _ n _ => absurd rfl (n _), fun _ => rfl⟩
  | Transformation t => exact ⟨fun x _ e => h.1 x (fun _ => by simp) e, fun k => h.2 k⟩
  | Concatenated t => exact ⟨fun x _ e => h.1 x (fun _ => by simp) e, fun k => h.2 k⟩

/-- With an epoch on each side: the same promise, and the operations are those found between the epochs, in the same number and order. -/
theorem n1_create_operations_at_epochs (self : CoordinateOperationFactory) (source target : Crs α) (source_epoch target_epoch : Option α)
    (context : CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (h : self.create_operations_at_epochs source source_epoch target target_epoch context = .ok l) :
    (∀ o ∈ l, Promised context o) ∧ ∃ found, self.create_operations_between_epochs source target ⟨source_epoch, target_epoch⟩ context = .ok found
      ∧ l = found.map fun o => with_epochs o source_epoch target_epoch := by
  unfold CoordinateOperationFactory.create_operations_at_epochs at h
  obtain ⟨found, hf, h⟩ := LotC.bind_eq_ok h
  cases h
  refine ⟨fun o ho => ?_, found, hf, rfl⟩
  obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp ho
  exact with_epochs_promised _ _ _ _ (n1_create_operations_between_epochs self source target _ context found hf x hx)

/-- Between two coordinate metadata, or one and a CRS, the operations are those between their CRSs at their epochs, with the promise of the context. -/
theorem n1_create_operations_metadata (self : CoordinateOperationFactory) (a b : coordinate_metadata.CoordinateMetadata α) (c : Crs α)
    (context : CoordinateOperationContext α) (l : Array (CoordinateOperation α))
    (h : self.create_operations_between_metadata a b context = .ok l ∨ self.create_operations_from_metadata a c context = .ok l
      ∨ self.create_operations_to_metadata c b context = .ok l) : ∀ o ∈ l, Promised context o := by
  rcases h with h | h | h
  · exact (n1_create_operations_at_epochs self _ _ _ _ context l h).1
  · exact (n1_create_operations_at_epochs self _ _ _ _ context l h).1
  · exact (n1_create_operations_at_epochs self _ _ _ _ context l h).1

end ProjModel.N1Filter

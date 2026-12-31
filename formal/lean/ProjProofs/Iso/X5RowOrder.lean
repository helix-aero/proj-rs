import ProjProofs.Iso.RcSortLoop
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.factory.s16

/-! # `iso19111::factory`: the order of the rows of the database changes nothing in what is offered -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.X5RowOrder

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

private theorem x5via {σ β : Type} (x : Id σ) (k : σ → Id β) (G : β → Prop) (Q : σ → Prop) (h : Q (Id.run x))
    (g : ∀ s, Q s → G (Id.run (k s))) : G (Id.run (x >>= k)) := g _ h

variable {α : Type} [Num α]

private theorem x5_filter_and_sort_once (r : Unit → Gen.crs.ignf_definition.Cycle α) (operations : Array (CoordinateOperation α))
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
  refine x5via _ _ (fun s : Filtered α => s.operations = kept.map (Rs.idx operations))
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
    refine x5via _ _ (fun s : Filtered α => s.operations = kept.map (Rs.idx operations))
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

/-- What one operation does to the state of the filter, whatever the state and its place in the list. -/
private structure X5Mark where
  keep : Bool
  ballpark : Bool
  with_extent : Bool
  without_extent : Bool
  free : Bool

private def x5_put (m : X5Mark) (i : Int) (s : Array Int × Bool × Bool × Bool × Bool) : Array Int × Bool × Bool × Bool × Bool :=
  (if m.keep then s.1.push i else s.1, s.2.1 && m.ballpark, s.2.2.1 || m.with_extent, s.2.2.2.1 || m.without_extent, s.2.2.2.2 || m.free)

omit [Num α] in
private theorem x5_marks {operations : Array (CoordinateOperation α)} (f : Int × CoordinateOperation α → Array Int × Bool × Bool × Bool × Bool → Id (ForInStep (Array Int × Bool × Bool × Bool × Bool)))
    (mark : CoordinateOperation α → X5Mark) (h : ∀ i o s, f (i, o) s = .yield (x5_put (mark o) i s)) :
    Id.run (forIn (operations.mapIdx fun k x => ((k : Int), x)) (#[], true, false, false, false) f) =
      ((((List.range operations.size).filter fun k => ((operations[k]?).map fun o => (mark o).keep).getD false).map (fun k : ℕ => (k : Int))).toArray,
        operations.toList.all fun o => (mark o).ballpark, operations.toList.any fun o => (mark o).with_extent,
        operations.toList.any fun o => (mark o).without_extent, operations.toList.any fun o => (mark o).free) := by
  generalize hq : (((List.range operations.size).filter fun k => ((operations[k]?).map fun o => (mark o).keep).getD false).map (fun k : ℕ => (k : Int))).toArray = kept
  refine LotC.array_inv _ (#[], true, false, false, false) f (fun n s => s = ((((List.range n).filter fun k => ((operations[k]?).map fun o => (mark o).keep).getD false).map (fun k : ℕ => (k : Int))).toArray,
        (operations.toList.take n).all fun o => (mark o).ballpark, (operations.toList.take n).any fun o => (mark o).with_extent,
        (operations.toList.take n).any fun o => (mark o).without_extent, (operations.toList.take n).any fun o => (mark o).free)) (fun s => s = (kept, operations.toList.all fun o => (mark o).ballpark, operations.toList.any fun o => (mark o).with_extent,
        operations.toList.any fun o => (mark o).without_extent, operations.toList.any fun o => (mark o).free)) (by simp) (fun s hs => ?_) ?_
  · rw [hs]
    simp only [Array.size_mapIdx, hq]
    rw [List.take_of_length_le (by simp)]
  · rintro n hn s rfl
    have hn' : n < operations.size := by simpa using hn
    refine Or.inr ⟨_, by rw [Array.getElem_mapIdx]; exact h _ _ _, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hn'), List.range_succ, List.filter_append, List.map_append]
    unfold x5_put
    simp only [List.all_append, List.any_append, List.all_cons, List.any_cons, List.all_nil, List.any_nil, Bool.and_true, Bool.or_false, Array.getElem_toList, Prod.mk.injEq, and_true]
    cases c : (mark operations[n]).keep <;> simp [c, hn']

/-- What the filter keeps, once the marks are known: the places kept, and all those allowed again when nothing better is left. -/
private def x5_finish (mark : CoordinateOperation α → X5Mark) (allowed : CoordinateOperation α → Bool) (operations : Array (CoordinateOperation α)) : Array Int × Bool :=
  let kept := (((List.range operations.size).filter fun k => ((operations[k]?).map fun o => (mark o).keep).getD false).map (fun k : ℕ => (k : Int))).toArray
  (if (kept.isEmpty = true ∧ ¬ (operations.toList.any fun o => (mark o).with_extent) = true) ∨
      ((operations.toList.all fun o => (mark o).ballpark) = true ∧ (operations.toList.any fun o => (mark o).without_extent) = true) then
    kept ++ ((operations.mapIdx fun k x => ((k : Int), x)).filter fun x => allowed x.2).map Prod.fst else kept, operations.toList.any fun o => (mark o).free)

private def x5_text (context : CoordinateOperationContext α) : Option String :=
  match context.area_of_interest with | some area => ObjectDomain.description (α := α) area | none => none

private def x5_described (context : CoordinateOperationContext α) (o : CoordinateOperation α) : Bool :=
  match operation_extent o with
  | some extent => decide ((x5_text context).isSome = true ∧ ObjectDomain.description (α := α) extent = x5_text context)
  | none => false

private def x5_reach (criterion : SpatialCriterion) (contains meets : Bool) : Bool :=
  match criterion with | .StrictContainment => contains | .PartialIntersection => meets

private def x5_mark (r : Unit → Gen.crs.ignf_definition.Cycle α) (context : CoordinateOperationContext α) (extents : SortExtents α) (d : Option String)
    (o : CoordinateOperation α) : X5Mark :=
  let ball := o.has_ballpark_transformation
  let no_grid := (!ball) && (select.grid_names (α := α) o).isEmpty
  if ¬ (r ()).part1.iso19111_factory_accuracy_allowed o context.desired_accuracy = true then ⟨false, true, false, false, false⟩ else
  if context.ballpark = .Forbid ∧ ball = true then ⟨false, true, false, false, false⟩ else
  match extents.area with
  | some area =>
    match operation_extent o with
    | none => ⟨false, true, false, !ball, false⟩
    | some e =>
      if d.isSome = true ∧ ObjectDomain.description (α := α) e ≠ d then ⟨false, true, false, false, false⟩ else
      let pass := x5_reach context.spatial_criterion (extent_contains e area) (extent_intersects e area)
      ⟨pass, !pass || ball, !ball, false, extent_contains e area && no_grid⟩
  | none =>
    if context.crs_extent_use = .Both then
      match operation_extent o with
      | none => ⟨false, true, false, !ball, false⟩
      | some e =>
        let contains := (Option.map (fun source => extent_contains e source) extents.source).getD true && (Option.map (fun target => extent_contains e target) extents.target).getD true
        let meets := (Option.map (fun source => extent_intersects e source) extents.source).getD true && (Option.map (fun target => extent_intersects e target) extents.target).getD false
        let pass := x5_reach context.spatial_criterion contains meets
        ⟨pass, !pass || ball, !ball, false, contains && no_grid⟩
    else ⟨true, ball, false, false, false⟩

private def x5_allowed (r : Unit → Gen.crs.ignf_definition.Cycle α) (context : CoordinateOperationContext α) (o : CoordinateOperation α) : Bool :=
  (decide (context.ballpark = .Allow) || !o.has_ballpark_transformation) && (r ()).part1.iso19111_factory_accuracy_allowed o context.desired_accuracy

private theorem x5_filter_shape (r : Unit → Gen.crs.ignf_definition.Cycle α) (context : CoordinateOperationContext α) (extents : SortExtents α)
    (operations : Array (CoordinateOperation α)) : filtered_indices.once r operations context extents =
      x5_finish (x5_mark r context extents (if (operations.toList.any (x5_described context)) = true then x5_text context else none)) (x5_allowed r context) operations := by
  unfold filtered_indices.once
  dsimp only
  refine x5via _ _ (fun s : Array Int × Bool => s = _) (fun d : Option String => d = if (operations.toList.any (x5_described context)) = true then x5_text context else none) ?_ (fun d hd => ?_)
  · refine LotC.array_inv operations none _ (fun n d => d = if ((operations.toList.take n).any (x5_described context)) = true then x5_text context else none)
      (fun d => d = if (operations.toList.any (x5_described context)) = true then x5_text context else none) (by simp) (fun d hd => by rwa [List.take_of_length_le (by simp)] at hd) ?_
    rintro n hn d hd
    refine Or.inr ?_
    have here : (operations.toList.take (n + 1)).any (x5_described context) = ((operations.toList.take n).any (x5_described context) || x5_described context operations[n]) := by
      rw [List.take_succ_eq_append_getElem (by simpa using hn), List.any_append]; simp
    rw [here, hd]
    generalize operations[n] = o
    generalize (operations.toList.take n).any (x5_described context) = before
    unfold x5_described x5_text
    cases operation_extent o with
    | none => exact ⟨_, rfl, by simp⟩
    | some e =>
      clear hd here
      cases context.area_of_interest with
      | none => exact ⟨_, rfl, by simp⟩
      | some area =>
        dsimp only
        by_cases c : area.description.isSome = true ∧ e.description = area.description
        · rw [ite_eq_left c]; exact ⟨_, rfl, by simp [c]⟩
        · rw [ite_eq_right c]; exact ⟨_, rfl, by simp [c]⟩
  rw [← hd]
  clear hd
  refine x5via _ _ (fun s : Array Int × Bool => s = _) (fun s => s = _) (x5_marks _ (x5_mark r context extents d) ?_) ?_
  · intro i o s
    dsimp only
    unfold x5_mark x5_reach
    dsimp only
    by_cases a : (r ()).part1.iso19111_factory_accuracy_allowed o context.desired_accuracy = true
    swap
    · rw [ite_eq_left a, ite_eq_left a]; simp [x5_put]
    rw [ite_eq_right (not_not.mpr a), ite_eq_right (not_not.mpr a)]
    by_cases b : context.ballpark = .Forbid ∧ o.has_ballpark_transformation = true
    · rw [ite_eq_left b, ite_eq_left b]; simp [x5_put]
    rw [ite_eq_right b, ite_eq_right b]
    have two := fun b : Bool => Bool.eq_false_or_eq_true b
    cases extents.area with
    | some area =>
      dsimp only
      cases operation_extent o with
      | none => simp [x5_put]
      | some e =>
        dsimp only
        cases d with
        | none =>
          dsimp only
          cases context.spatial_criterion <;> rcases two (extent_contains e area) with h1 | h1 <;> rcases two (extent_intersects e area) with h2 | h2 <;>
            rcases two o.has_ballpark_transformation with h3 | h3 <;> rcases two (select.grid_names (α := α) o).isEmpty with h4 | h4 <;> simp [x5_put, h1, h2, h3, h4]
        | some t =>
          dsimp only
          by_cases w : e.description = some t
          · rw [ite_eq_right (not_not.mpr w)]
            cases context.spatial_criterion <;> rcases two (extent_contains e area) with h1 | h1 <;> rcases two (extent_intersects e area) with h2 | h2 <;>
            rcases two o.has_ballpark_transformation with h3 | h3 <;> rcases two (select.grid_names (α := α) o).isEmpty with h4 | h4 <;> simp [x5_put, h1, h2, h3, h4, w]
          · rw [ite_eq_left w]; simp [x5_put, w]
    | none =>
      dsimp only
      by_cases w : context.crs_extent_use = .Both
      · rw [ite_eq_left w, ite_eq_left w]
        cases operation_extent o with
        | none => simp [x5_put]
        | some e =>
          dsimp only
          cases context.spatial_criterion <;> rcases two ((Option.map (fun source => extent_contains e source) extents.source).getD true) with h1 | h1 <;>
            rcases two ((Option.map (fun source => extent_contains e source) extents.target).getD true) with h2 | h2 <;>
            rcases two ((Option.map (fun source => extent_intersects e source) extents.source).getD true) with h5 | h5 <;>
            rcases two ((Option.map (fun source => extent_intersects e source) extents.target).getD false) with h6 | h6 <;>
            rcases two o.has_ballpark_transformation with h3 | h3 <;> rcases two (select.grid_names (α := α) o).isEmpty with h4 | h4 <;>
            simp [x5_put, h1, h2, h3, h4, h5, h6]
      · rw [ite_eq_right w, ite_eq_right w]; simp [x5_put]
  · rintro s rfl
    unfold x5_finish x5_allowed
    dsimp only
    rw [Array.filter_filter]
    split <;> rfl

private theorem x5_list_idx (operations : Array (CoordinateOperation α)) :
    operations.toList = (List.range operations.size).map fun k : ℕ => Rs.idx operations (k : Int) := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have hk : k < operations.size := by simpa using h1
  simp [LotC.idx_eq operations (k : Int) (by simpa using hk)]

/-- The operations that pass, whatever the way the list is walked: those marked, then again all those allowed when nothing better is left. -/
private def x5_bag (mark : CoordinateOperation α → X5Mark) (allowed : CoordinateOperation α → Bool) (l : List (CoordinateOperation α)) : List (CoordinateOperation α) :=
  l.filter (fun o => (mark o).keep) ++
    if ((l.filter fun o => (mark o).keep) = [] ∧ ¬ (l.any fun o => (mark o).with_extent) = true) ∨
      ((l.all fun o => (mark o).ballpark) = true ∧ (l.any fun o => (mark o).without_extent) = true) then l.filter allowed else []

private theorem x5_finish_bag (mark : CoordinateOperation α → X5Mark) (allowed : CoordinateOperation α → Bool) (operations : Array (CoordinateOperation α)) :
    ((x5_finish mark allowed operations).1.map (Rs.idx operations)).toList = x5_bag mark allowed operations.toList := by
  have e1 : ((((List.range operations.size).filter fun k => ((operations[k]?).map fun o => (mark o).keep).getD false).map (fun k : ℕ => (k : Int))).map (Rs.idx operations))
      = operations.toList.filter fun o => (mark o).keep := by
    conv_rhs => rw [x5_list_idx operations, List.filter_map]
    rw [List.map_map]
    refine congrArg _ (List.filter_congr fun k hk => ?_)
    have hk : k < operations.size := by simpa using hk
    simp [LotC.idx_eq operations (k : Int) (by simpa using hk), hk]
  have e2 : ((((operations.mapIdx fun k x => ((k : Int), x)).filter fun x => allowed x.2).map Prod.fst).map (Rs.idx operations)).toList
      = operations.toList.filter allowed := by
    have m : (operations.mapIdx fun k x => ((k : Int), x)).toList = (List.range operations.size).map fun k : ℕ => ((k : Int), Rs.idx operations (k : Int)) := by
      refine List.ext_getElem (by simp) fun k h1 h2 => ?_
      have hk : k < operations.size := by simpa using h1
      simp [LotC.idx_eq operations (k : Int) (by simpa using hk)]
    rw [Array.toList_map, Array.toList_map, Array.toList_filter, m, List.filter_map, List.map_map, List.map_map]
    conv_rhs => rw [x5_list_idx operations, List.filter_map]
    rfl
  unfold x5_finish x5_bag
  dsimp only
  rw [← e1]
  have empty : ∀ l : List Int, l.toArray.isEmpty = true ↔ l.map (Rs.idx operations) = [] := by intro l; cases l <;> simp
  simp only [← empty]
  split
  · rw [Array.map_append, Array.toList_append, e2]; simp
  · simp

omit [Num α] in
private theorem x5_bag_perm (mark : CoordinateOperation α → X5Mark) (allowed : CoordinateOperation α → Bool) {l l' : List (CoordinateOperation α)} (p : l.Perm l') :
    (x5_bag mark allowed l).Perm (x5_bag mark allowed l') := by
  unfold x5_bag
  have a : ∀ f : CoordinateOperation α → Bool, l.any f = l'.any f := fun f => p.any_eq
  have b : ∀ f : CoordinateOperation α → Bool, l.all f = l'.all f := fun f => p.all_eq
  have q := p.filter fun o => (mark o).keep
  have e : (l.filter fun o => (mark o).keep) = [] ↔ (l'.filter fun o => (mark o).keep) = [] := ⟨fun h => (h ▸ q).nil_eq.symm, fun h => (h ▸ q).eq_nil⟩
  simp only [a, b, e]
  refine q.append ?_
  split
  · exact p.filter allowed
  · exact List.Perm.refl _

private theorem x5_flag_once (r : Unit → Gen.crs.ignf_definition.Cycle α) (operations : Array (CoordinateOperation α)) (context : CoordinateOperationContext α)
    (extents : SortExtents α) : (filter_and_sort.once r operations context extents).contains_area_without_grid =
      ((r ()).part1.iso19111_factory_filtered_indices operations context extents).2 := by
  unfold filter_and_sort.once
  generalize (r ()).part1.iso19111_factory_filtered_indices operations context extents = answer
  obtain ⟨kept, without⟩ := answer
  rfl

omit [Num α] in
private theorem x5_places (mark : CoordinateOperation α → X5Mark) (allowed : CoordinateOperation α → Bool) (operations : Array (CoordinateOperation α)) :
    ∀ i ∈ (x5_finish mark allowed operations).1, 0 ≤ i ∧ i < operations.size := by
  intro i hi
  have first : ∀ i ∈ (((List.range operations.size).filter fun k => ((operations[k]?).map fun o => (mark o).keep).getD false).map (fun k : ℕ => (k : Int))).toArray, 0 ≤ i ∧ i < operations.size := by
    intro i hi
    simp only [List.mem_toArray, List.mem_map, List.mem_filter, List.mem_range] at hi
    obtain ⟨k, ⟨hk, _⟩, rfl⟩ := hi
    omega
  unfold x5_finish at hi
  dsimp only at hi
  split at hi
  · rcases Array.mem_append.mp hi with hi | hi
    · exact first i hi
    · obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hi
      obtain ⟨n, hn, rfl⟩ := Array.mem_mapIdx.mp (Array.mem_filter.mp hx).1
      dsimp only; omega
  · exact first i hi

/-- The operations that pass the filter, as `select_candidates` takes them. -/
def x5_passed (found : Array (CoordinateOperation α)) (source target : Crs α) (context : CoordinateOperationContext α) : Filtered α :=
  (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()).part1.iso19111_factory_filter_and_sort found context (sort_extents context source target)

private theorem x5_passed_eq (found : Array (CoordinateOperation α)) (source target : Crs α) (context : CoordinateOperationContext α) :
    ∃ (desc : CoordinateOperation α → Bool) (mark : Bool → CoordinateOperation α → X5Mark) (allowed : CoordinateOperation α → Bool), ∀ found : Array (CoordinateOperation α),
      (x5_passed found source target context).operations.toList = x5_bag (mark (found.toList.any desc)) allowed found.toList ∧
        (x5_passed found source target context).contains_area_without_grid = found.toList.any fun o => (mark (found.toList.any desc) o).free := by
  let r := Gen.crs.ignf_definition.deep (α := α) (999997 + 1)
  let ext := sort_extents context source target
  refine ⟨x5_described context, fun b => x5_mark r context ext (if b = true then x5_text context else none), x5_allowed r context, fun found => ?_⟩
  have shape : (Gen.crs.ignf_definition.deep (α := α) (999998 + 1) ()).part1.iso19111_factory_filtered_indices found context ext = _ := x5_filter_shape r context ext found
  constructor
  · change (filter_and_sort.once (Gen.crs.ignf_definition.deep (α := α) (999998 + 1)) found context ext).operations.toList = _
    rw [x5_filter_and_sort_once _ found context ext (by rw [shape]; exact x5_places _ _ _), shape, x5_finish_bag]
  · change (filter_and_sort.once (Gen.crs.ignf_definition.deep (α := α) (999998 + 1)) found context ext).contains_area_without_grid = _
    rw [x5_flag_once, shape]
    rfl

/-- The filter keeps the same operations, each as many times, whatever the order in which they were found. -/
theorem x5_filter_any_order (found found' : Array (CoordinateOperation α)) (source target : Crs α) (context : CoordinateOperationContext α) (p : found.toList.Perm found'.toList) :
    (x5_passed found source target context).operations.toList.Perm (x5_passed found' source target context).operations.toList ∧
      (x5_passed found source target context).contains_area_without_grid = (x5_passed found' source target context).contains_area_without_grid := by
  obtain ⟨desc, mark, allowed, h⟩ := x5_passed_eq found source target context
  rw [(h found).1, (h found').1, (h found).2, (h found').2, p.any_eq, p.any_eq]
  exact ⟨x5_bag_perm _ _ p, rfl⟩

/-- The rank of an operation for this pair of systems: what `precedes` compares. -/
noncomputable def x5_rank (source target : Crs ℝ) (context : CoordinateOperationContext ℝ) (o : CoordinateOperation ℝ) : select.Characteristics ℝ :=
  (Gen.crs.ignf_definition.deep (α := ℝ) 999999 ()).part2.iso19111_select_characteristics o context.db source target context.grid_availability
    context.alternative_grid_names (sort_extents context source target)

/-- The rows of the database can come in any order: the same operations found in another order give the same answer, the same list in the same order, when no two different ones
have a rank that `precedes` cannot tell apart, for fewer than a million that pass the filter. -/
theorem x5_select_any_order (found found' : Array (CoordinateOperation ℝ)) (source target : Crs ℝ) (context : CoordinateOperationContext ℝ) (p : found.toList.Perm found'.toList)
    (small : (x5_passed found source target context).operations.size < 1000000)
    (apart : ∀ a ∈ (x5_passed found source target context).operations, ∀ b ∈ (x5_passed found source target context).operations,
      select.precedes (x5_rank source target context a) (x5_rank source target context b) = false →
      select.precedes (x5_rank source target context b) (x5_rank source target context a) = false → a = b) :
    select_candidates found source target context = select_candidates found' source target context := by
  obtain ⟨q, flag⟩ := x5_filter_any_order found found' source target context p
  let r := Gen.crs.ignf_definition.deep (α := ℝ) 999999
  let sorted := fun f : Array (CoordinateOperation ℝ) => (select.sort ((x5_passed f source target context).operations.map fun o => (o, x5_rank source target context o))).map Prod.fst
  let rest := fun (l : Array (CoordinateOperation ℝ)) (free : Bool) => remove_synthetic_null_transforms (remove_duplicate_ops.once r (remove_uninteresting_ops.once r
      (remove_synthetic_null_transforms l { operations := default, contains_area_without_grid := free })) context.db) { operations := default, contains_area_without_grid := free }
  have e : ∀ f, select_candidates f source target context = rest (sorted f) (x5_passed f source target context).contains_area_without_grid := fun f => rfl
  rw [e, e, flag]
  refine congrArg (fun l => rest l _) ?_
  have facts : ∀ f, (x5_passed f source target context).operations.size < 1000000 → (sorted f).toList.Perm (x5_passed f source target context).operations.toList ∧
      (sorted f).toList.Pairwise fun x y => select.precedes (x5_rank source target context y) (x5_rank source target context x) = false := by
    intro f hf
    have hf' : ((x5_passed f source target context).operations.map fun o => (o, x5_rank source target context o)).size < 1000000 := by simpa using hf
    have perm := (select.sort_keeps_all _ hf').1
    refine ⟨?_, ?_⟩
    · simp only [sorted]
      rw [Array.toList_map]
      refine (perm.map Prod.fst).trans ?_
      rw [Array.toList_map, List.map_map]
      exact List.Perm.of_eq (List.map_id _)
    · simp only [sorted]
      rw [Array.toList_map, List.pairwise_map]
      have own : ∀ x ∈ (select.sort ((x5_passed f source target context).operations.map fun o => (o, x5_rank source target context o))).toList, x.2 = x5_rank source target context x.1 := by
        intro x hx
        obtain ⟨o, _, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp (perm.subset hx))
        rfl
      refine (select.sort_in_order _ hf').imp_of_mem fun {x y} hx hy h => ?_
      rw [← own x hx, ← own y hy]; exact h
  have small' : (x5_passed found' source target context).operations.size < 1000000 := by
    have := q.length_eq; simp only [Array.length_toList] at this; omega
  obtain ⟨p1, o1⟩ := facts found small
  obtain ⟨p2, o2⟩ := facts found' small'
  refine Array.toList_inj.mp (List.Perm.eq_of_pairwise (le := fun x y => select.precedes (x5_rank source target context y) (x5_rank source target context x) = false) ?_ o1 o2
    (p1.trans (q.trans p2.symm)))
  intro a b ha hb h1 h2
  exact apart a (Array.mem_toList_iff.mp (p1.subset ha)) b (Array.mem_toList_iff.mp (q.symm.subset (p2.subset hb))) h2 h1

end ProjModel.X5RowOrder

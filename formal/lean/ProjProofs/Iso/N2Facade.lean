import ProjProofs.LemmasC
import ProjProofs.Iso.PickPrepare
import ProjProofs.Iso.ChoiceList
import ProjProofs.Iso.ChoiceSelect
import ProjModel.Gen.iso19111.select.s17

/-! # `iso19111::select`: every candidate handed to a pair of CRS was found for that pair and kept by the filter -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.select

open LotC

private abbrev Op := Gen.iso19111.model.CoordinateOperation ℝ
private abbrev Ranked := Gen.iso19111.model.CoordinateOperation ℝ × Characteristics ℝ

private def Post {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ b, x = .ok b → P b

private theorem post_bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {f : β → Except ε γ}
    (h : ∀ a, x = .ok a → Post P (f a)) : Post P (x >>= f) := fun b e => by
  obtain ⟨a, ha, e⟩ := bind_eq_ok e
  exact h a ha b e

private theorem post_pure {ε β : Type} {P : β → Prop} {a : β} (h : P a) : Post P (pure a : Except ε β) := fun b e => by
  cases e; exact h

private theorem post_throw {β : Type} {P : β → Prop} (e : Gen.iso19111.model.FactoryError) :
    Post P (throw e : Except Gen.iso19111.model.FactoryError β) := fun b h => by cases h

private theorem post_ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β}
    (hx : c → Post P x) (hy : ¬c → Post P y) : Post P (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

/-- The search between the two CRS at the two epochs, for one authority and one area, gives `op`, and the filter keeps it. -/
def Found (filter : CandidateFilter ℝ) (db : Gen.iso19111.factory.DatabaseContext ℝ) (authority : String)
    (area : Option (Gen.iso19111.model.ObjectDomain ℝ)) (epochs : Option ℝ × Option ℝ) (s t : Gen.iso19111.model.Crs ℝ)
    (op : Gen.iso19111.model.CoordinateOperation ℝ) : Prop :=
  filter.keeps op = true ∧ ∃ (x : Gen.iso19111.factory.CoordinateOperationContext ℝ) (ops : Array Op),
    x.db = db ∧ x.authority = Gen.iso19111.factory.canonical_authority (α := ℝ) authority ∧ x.area_of_interest = area ∧
    Gen.iso19111.factory.CoordinateOperationFactory.create_operations_at_epochs (Gen.iso19111.factory.CoordinateOperationFactory.create (α := ℝ))
      s epochs.1 t epochs.2 x = .ok ops ∧ op ∈ ops

/-- Each candidate of the list satisfies `K`, or is the default one (read out of range: not exportable). -/
def All (K : Op → Prop) (l : Array Ranked) : Prop := ∀ p ∈ l, p = default ∨ K p.1

theorem all_sort {K : Op → Prop} {l : Array Ranked} (h : All K l) : All K (sort l) := by
  intro p hp
  have e : ∀ (o : Array ℤ) (i : Array Ranked),
      (forIn o i (fun k r => ForInStep.yield (r.push (Rs.idx l k))) : Id _) = i ++ o.map (Rs.idx l) := by
    intro o i
    change forIn o i (fun k r => (pure (ForInStep.yield (r.push (Rs.idx l k))) : Id _)) = _
    rw [Array.forIn_pure_yield_eq_foldl, Array.foldl_push_eq_append]
    try rfl
    all_goals simp
  unfold sort at hp
  simp only [id_run, id_pure, id_bind, e, Array.empty_append] at hp
  obtain ⟨k, _, rfl⟩ := Array.mem_map.mp hp
  change l.getD k.toNat default = default ∨ K (l.getD k.toNat default).1
  rw [Array.getD_eq_getD_getElem?]
  cases x : l[k.toNat]? with
  | none => exact Or.inl rfl
  | some y => exact h y (Array.mem_of_getElem? x)

theorem all_rank {K : Op → Prop} {ops : Array Op} (h : ∀ o ∈ ops, K o) (db s t av ex) : All K (rank ops db s t av ex) := by
  unfold rank Gen.grid_info.with_records_untouched
  refine all_sort ?_
  intro p hp
  obtain ⟨o, ho, rfl⟩ := Array.mem_map.mp hp
  exact Or.inr (h o ho)

theorem all_discard {K : Op → Prop} {l : Array Ranked} (h : All K l) : All K (discard_missing l) := fun p hp => by
  obtain ⟨m, _⟩ := (discard_missing_spec l).2 p |>.mp hp
  exact h p m

theorem all_first {K : Op → Prop} {l : Array Ranked} (h : All K l) (policy db) : All K (first_instantiable l policy db) :=
  fun p hp => h p ((first_instantiable_spec l policy db).2.1 p hp)

/-- One alternative of the answer. It can be run only when its operation satisfies `K`, its definition is the export of that
operation for the pair, and every grid of that operation is at hand or optional. -/
def Sound (K : Op → Prop) (db : Gen.iso19111.factory.DatabaseContext ℝ) (s t : Gen.iso19111.model.Crs ℝ)
    (x : Gen.iso19111.alternatives.Item ℝ) : Prop :=
  x.instantiable = true → K x.iso ∧ x.definition = (export' x.iso s t db).toOption ∧ Serves db x.iso

theorem prepare_sound {K : Op → Prop} (self : Preparer ℝ) {l : Array Ranked} (k : All K l) :
    ∀ x ∈ self.prepare l, Sound K self.db self.source self.target x := by
  intro x hx yes
  obtain ⟨p, hp, iso, _, _, _, definition, _, inst⟩ := prepare_describes self l x hx
  obtain ⟨ex, grids⟩ := inst yes
  refine ⟨?_, by rw [iso]; exact definition, ?_⟩
  · rcases k p hp with d | m
    · rw [d] at ex; cases ex
    · rw [iso]; exact m
  · rw [iso]
    unfold Serves
    rw [Array.all_eq_true] at grids ⊢
    intro i hi
    have := grids i hi
    revert this
    cases self.optional_grids_serve <;> simp
    exact Or.inl

theorem mem_slice {β : Type} {a : Array β} {lo hi : ℤ} {x : β} (h : x ∈ Rs.slice a lo hi) : x ∈ a := by
  unfold Rs.slice at h
  rw [Array.mem_iff_getElem] at h
  obtain ⟨i, hi, rfl⟩ := h
  simp

/-- What an answer of `facade_candidates` says about the pair it was asked for. -/
structure Answers (source target : String) (r : FacadeRequest ℝ) (c : FacadeCandidates ℝ)
    (db : Gen.iso19111.factory.DatabaseContext ℝ) : Prop where
  source : Gen.iso19111.json.create_from_user_input_with_init_rules (α := ℝ) (Gen.iso19111.factory.add_type_crs_if_needed (α := ℝ) source) db
    ((Gen.network.active_or_environment (α := ℝ)).init_rules.getD (Gen.context.Context.default_init_rules (α := ℝ))) = .ok c.source
  target : Gen.iso19111.json.create_from_user_input_with_init_rules (α := ℝ) (Gen.iso19111.factory.add_type_crs_if_needed (α := ℝ) target) db
    ((Gen.network.active_or_environment (α := ℝ)).init_rules.getD (Gen.context.Context.default_init_rules (α := ℝ))) = .ok c.target
  items : ∀ x ∈ c.items, Sound (Found r.filter db r.authority
    (r.filter.area_of_interest.map (Gen.iso19111.model.ObjectDomain.from_bounding_box (α := ℝ))) r.epochs c.source c.target) db c.source c.target x
  first : ∀ x, c.items[0]? = some x → x.iso = c.first

attribute [local irreducible] Gen.iso19111.json.create_from_user_input_with_init_rules Gen.iso19111.factory.DatabaseContext.create
  Gen.iso19111.factory.add_type_crs_if_needed proj_grids export' missing_grid_message Gen.network.active_or_environment
  Gen.iso19111.factory.CoordinateOperationFactory.create_operations_at_epochs rank discard_missing first_instantiable
  Preparer.prepare Gen.iso19111.factory.sort_extents base_to_crs geocentric_to_lon_lat degree_order horizontal_crs
  Gen.iso19111.factory.canonical_authority CandidateFilter.keeps Gen.context.Context.default_init_rules is_engineering

set_option maxHeartbeats 1000000 in
/-- **Every candidate the facade hands out was found for the pair asked for.** An answer holds the two CRS the names give; each
of its alternatives that can be run is an operation the search between these two CRS gave, for the authority, the area and the
epochs of the request, that the filter keeps; its definition is the export of that operation for the pair, and its grids are at
hand or optional. `first` is the operation of the first alternative. -/
theorem n2_facade_candidates (source target : String) (r : FacadeRequest ℝ) (c : FacadeCandidates ℝ)
    (h : facade_candidates source target r = .ok c) :
    ∃ db, Gen.iso19111.factory.DatabaseContext.create (α := ℝ) = .ok db ∧ Answers source target r c db := by
  obtain ⟨filter, policy, authority, es, et⟩ := r
  refine (?_ : Post (fun c => ∃ db, Gen.iso19111.factory.DatabaseContext.create (α := ℝ) = .ok db ∧
    Answers source target ⟨filter, policy, authority, es, et⟩ c db) _) c h
  unfold facade_candidates
  dsimp -zeta only
  refine post_bind (fun db hdb => ?_)
  extract_lets db' rules ctx0 grids pol network discards availability plain
  refine post_bind (fun s hs => ?_)
  extract_lets s' geo source_part
  refine post_bind (fun t ht => ?_)
  extract_lets t' search eng target_part target_axes finish preparer0 run
  let K : Op → Prop := Found filter db authority
    (filter.area_of_interest.map (Gen.iso19111.model.ObjectDomain.from_bounding_box (α := ℝ))) (es, et) s t
  have finish_ok : ∀ u (l : Array (Gen.iso19111.alternatives.Item ℝ)), (∀ x ∈ l, Sound K db s t x) →
      Post (fun c => ∃ db, Gen.iso19111.factory.DatabaseContext.create (α := ℝ) = .ok db ∧
        Answers source target ⟨filter, policy, authority, es, et⟩ c db) (finish u l) := by
    intro u l hl
    simp only [finish]
    cases e : Rs.getO l 0 with
    | none => exact post_throw _
    | some y =>
      have done : ∀ a b c, Answers source target ⟨filter, policy, authority, es, et⟩
          { items := l, first := y.iso, source_axes := a, target_axes := b, first_axis := c, source := s', target := t' } db :=
        fun a b c => ⟨hs, ht, hl, fun x hx => by
          have e' : l[0]? = some y := e
          rw [e'] at hx; cases hx; rfl⟩
      dsimp only [Option.map_some]
      refine post_ite (fun _ => post_bind fun _ _ => ?_) (fun _ => ?_)
      all_goals exact post_pure ⟨db, hdb, done _ _ _⟩
  have run_ok : ∀ u (x : Gen.iso19111.factory.CoordinateOperationContext ℝ), x.db = db →
      x.authority = Gen.iso19111.factory.canonical_authority (α := ℝ) authority →
      x.area_of_interest = filter.area_of_interest.map (Gen.iso19111.model.ObjectDomain.from_bounding_box (α := ℝ)) →
      Post (fun c => ∃ db, Gen.iso19111.factory.DatabaseContext.create (α := ℝ) = .ok db ∧
        Answers source target ⟨filter, policy, authority, es, et⟩ c db) (run u x) := by
    intro u x h1 h2 h3
    dsimp -zeta only [run]
    clear_value finish
    extract_lets x1 x2 extents x3 x4 found2 discarded
    refine post_bind (fun reg hreg => ?_)
    have kept : ∀ o ∈ reg.filter (fun operation => filter.keeps operation), K o := fun o ho => by
      obtain ⟨m, k⟩ := Array.mem_filter.mp ho
      exact ⟨k, x2, reg, h1, h2, h3, hreg, m⟩
    extract_lets registered count operations ranked ranked1 ranked2 list part work op ch gs i1 i2 finish1 finish2
    have all2 : All K ranked2 := by
      have a : All K ranked := all_rank kept _ _ _ _ _
      have b : All K ranked1 := by simp only [ranked1]; split; exacts [all_discard a, a]
      simp only [ranked2]; split; exacts [all_first b _ _, b]
    have work_ok : ∀ u, Post (fun c => ∃ db, Gen.iso19111.factory.DatabaseContext.create (α := ℝ) = .ok db ∧
        Answers source target ⟨filter, policy, authority, es, et⟩ c db) (work u) := by
      intro u
      dsimp -zeta only [work]
      refine post_bind (fun a _ => post_bind (fun b _ => ?_))
      extract_lets tc p prepared rerun joined joined2
      have ok1 : ∀ x ∈ prepared, Sound K db s t x := prepare_sound p all2
      refine post_ite (fun _ => post_ite (fun _ => finish_ok () _ ?_) (fun _ => finish_ok () _ ok1)) (fun _ => finish_ok () _ ok1)
      intro x hx
      rcases Array.mem_append.mp hx with hx | hx
      · exact ok1 x (Array.mem_filter.mp hx).1
      · refine prepare_sound p (all_rank ?_ _ _ _ _ _) x hx
        intro o ho
        obtain ⟨m, k⟩ := Array.mem_filter.mp ho
        cases e : search x4 with
        | error _ => rw [e] at m; exact absurd m (Array.not_mem_empty o)
        | ok l => rw [e] at m; exact ⟨k, x4, l, h1, h2, h3, e, m⟩
    refine post_ite (fun _ => post_bind fun _ e => by cases e) (fun _ => ?_)
    dsimp -zeta only [finish2]
    refine post_ite (fun _ => post_bind fun _ e => by cases e) (fun _ => ?_)
    dsimp -zeta only [finish1]
    refine post_ite (fun one => post_ite (fun _ => ?_) (fun _ => work_ok ())) (fun _ => work_ok ())
    refine post_pure ⟨db, hdb, hs, ht, fun x hx => prepare_sound preparer0 all2 x (mem_slice hx), fun x hx => ?_⟩
    obtain ⟨p, hp, iso, _⟩ := prepare_describes preparer0 ranked2 x (mem_slice (Array.mem_of_getElem? hx))
    rw [iso]
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hp
    have : k = 0 := by have : ranked2.size = 1 := one; omega
    subst this
    show _ = (Rs.idx ranked2 0).1
    rw [idx_eq _ _ (by simpa using hk)]
    rfl
  cases e : filter.area_of_interest with
  | none => exact run_ok () _ rfl rfl (by rw [e]; rfl)
  | some b => exact run_ok () _ rfl rfl (by rw [e]; rfl)

end ProjModel.Gen.iso19111.select

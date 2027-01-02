import ProjProofs.Iso.N2Facade

/-! # `iso19111::select`: what a selection holds for a pair of CRS -/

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

attribute [local irreducible] Gen.iso19111.json.create_from_user_input_with_init_rules Gen.iso19111.factory.DatabaseContext.create
  Gen.iso19111.factory.add_type_crs_if_needed proj_grids export' missing_grid_message Gen.network.active_or_environment
  Gen.iso19111.factory.CoordinateOperationFactory.create_operations_at_epochs rank discard_missing first_instantiable
  Preparer.prepare Gen.iso19111.factory.sort_extents base_to_crs geocentric_to_lon_lat degree_order horizontal_crs
  Gen.iso19111.factory.canonical_authority CandidateFilter.keeps Gen.context.Context.default_init_rules is_engineering

/-- What a selection says: an operation alone, or several alternatives. -/
def Selects (K : Op → Prop) (db : Gen.iso19111.factory.DatabaseContext ℝ) (s t : Gen.iso19111.model.Crs ℝ) : Selection ℝ → Prop
  | .Single (.Pipeline d lat _ _ _) => (∃ op, K op ∧ export' op s t db = .ok d ∧ Serves db op) ∧ lat = lat_or_northing_first t
  | .Single (.MissingGrid _) => True
  | .Single (.Refused _) => False
  | .Several a => 2 ≤ a.items.size ∧ (∀ x ∈ a.items, Sound K db s t x) ∧ a.last_failure = none ∧ a.creation.size ≤ 1

theorem single_lat (op : Op) (c : Characteristics ℝ) (db s t) (b : BestOperation ℝ) (h : single_operation op c db s t = .ok b) :
    (∀ d lat n a k, b = .Pipeline d lat n a k → lat = lat_or_northing_first t) ∧ ∀ m, b ≠ .Refused m := by
  unfold single_operation at h
  obtain ⟨grids, hg, h⟩ := bind_eq_ok h
  by_cases all : grids.all (fun g => grid_serves (α := ℝ) g) = true
  · simp only [all, not_true_eq_false, ite_false] at h
    by_cases ex : c.exportable = true
    · simp only [ex, not_true_eq_false, ite_false, pure_bind] at h
      obtain ⟨d, hd, h⟩ := bind_eq_ok h
      cases h
      exact ⟨fun _ _ _ _ _ e => (by cases e; rfl), fun _ e => (by cases e)⟩
    · simp only [ex, not_false_eq_true, ite_true] at h
      cases h
  · simp only [all, not_false_eq_true, ite_true] at h
    cases h
    exact ⟨fun _ _ _ _ _ e => (by cases e), fun _ e => (by cases e)⟩

theorem single_selects {K : Op → Prop} {l : Array Ranked} (all : All K l) (one : l.size = 1) {db s t} {b : BestOperation ℝ}
    (h : single_operation (Rs.idx l 0).1 (Rs.idx l 0).2 db s t = .ok b) : Selects K db s t (.Single b) := by
  have m : Rs.idx l 0 ∈ l := by
    rw [idx_eq _ _ (by rw [one]; decide)]
    exact Array.getElem_mem _
  revert m h
  generalize Rs.idx l 0 = p
  intro h m
  have k := single_lat _ _ _ _ _ _ h
  cases b with
  | MissingGrid _ => exact True.intro
  | Refused m => exact absurd rfl (k.2 m)
  | Pipeline d lat n a b =>
    obtain ⟨h1, h2, h3, _⟩ := single_operation_pipeline _ _ _ _ _ _ _ _ _ _ h
    refine ⟨⟨_, ?_, h1, h3⟩, k.1 _ _ _ _ _ rfl⟩
    rcases all _ m with d | m
    · rw [d] at h2; cases h2
    · exact m

set_option match.ignoreUnusedAlts true in
theorem answer_ok {K : Op → Prop} {db s t} (l : Array (Gen.iso19111.alternatives.Item ℝ)) (h : ∀ x ∈ l, Sound K db s t x)
    (w : Option Gen.iso19111.alternatives.LogLine) (grids) (policy) (sa ax) (e e' e'' : Gen.iso19111.model.FactoryError) :
    Post (ε := Gen.iso19111.model.FactoryError) (Selects K db s t) (match Int.ofNat l.size with
      | 0 => (throw e : Except Gen.iso19111.model.FactoryError (Selection ℝ))
      | 1 =>
        have item := Rs.idx l 0
        have d := item.definition
        if ¬item.instantiable = true then pure (Selection.Single (BestOperation.MissingGrid item.grid_message))
        else match d with
          | some definition => pure (Selection.Single (BestOperation.Pipeline definition (lat_or_northing_first t) item.name
              (if decide (item.accuracy ≥ (0.0 : ℝ)) = true then some item.accuracy else none) item.approximate))
          | none => throw e'
          | _ => throw e''
      | _ =>
        have alternatives := Gen.iso19111.alternatives.Alternatives.new l grids policy sa .Plain ax
        pure (Selection.Several (match w with
            | some line => alternatives.warned_at_creation line
            | none => alternatives))) := by
  obtain ⟨l⟩ := l
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · exact post_throw _
  · show Post _ (if ¬x.instantiable = true then _ else _)
    refine post_ite (fun _ => post_pure True.intro) (fun yes => ?_)
    obtain ⟨k, d, g⟩ := h x (by simp) (not_not.mp yes)
    simp only [idx0]
    cases q : x.definition with
    | none => exact post_throw _
    | some v =>
      rw [q] at d
      refine post_pure ⟨⟨x.iso, k, ?_, g⟩, rfl⟩
      cases z : export' x.iso s t db with
      | error _ => rw [z] at d; cases d
      | ok v' => rw [z] at d; cases d; rfl
  · refine post_pure ?_
    cases w with
    | none => exact ⟨by simp [Gen.iso19111.alternatives.Alternatives.new], h, rfl, by simp [Gen.iso19111.alternatives.Alternatives.new]⟩
    | some v => exact ⟨by simp [Gen.iso19111.alternatives.Alternatives.new, Gen.iso19111.alternatives.Alternatives.warned_at_creation], h, rfl,
        by simp [Gen.iso19111.alternatives.Alternatives.new, Gen.iso19111.alternatives.Alternatives.warned_at_creation]⟩

set_option maxHeartbeats 1000000 in
/-- **A selection is made of operations of the pair asked for.** A single pipeline is the export, for the pair, of an operation the
search between the two CRS gave (for the authority, area and epochs of the request), that the filter keeps and whose grids are at hand
or optional; its axis mark is the one of the target. Otherwise it is the message of a missing grid, never a refusal, or a list of
two alternatives or more, each of which is sound in the same sense if it can be run, with at most one line logged at creation. -/
theorem n2_select_alternatives_for_crs (db : Gen.iso19111.factory.DatabaseContext ℝ) (s t : Gen.iso19111.model.Crs ℝ)
    (labels : String × String) (r : SelectionRequest ℝ) (c : Selection ℝ)
    (h : select_alternatives_for_crs db s t labels r = .ok c) :
    Selects (Found r.filter db r.authority r.area r.epochs s t) db s t c := by
  obtain ⟨source, target⟩ := labels
  obtain ⟨policy, filter, authority, area, es, et⟩ := r
  let K : Op → Prop := Found filter db authority area (es, et) s t
  refine (?_ : Post (Selects K db s t) _) c h
  unfold select_alternatives_for_crs
  dsimp -zeta only
  extract_lets c0 c1 c2 grids pol ctx extents network discards availability eng warn0 geo nothing answer axis d0 d1 found2 discarded none0
  refine post_bind (fun reg hreg => ?_)
  have kept : ∀ o ∈ reg.filter (fun operation => filter.keeps operation), K o := fun o ho => by
    obtain ⟨m, k⟩ := Array.mem_filter.mp ho
    exact ⟨k, ctx, reg, rfl, rfl, rfl, hreg, m⟩
  have kept2 : ∀ o ∈ found2, K o := by
    intro o ho
    obtain ⟨m, k⟩ := Array.mem_filter.mp ho
    cases e : Gen.iso19111.factory.CoordinateOperationFactory.create_operations_at_epochs (Gen.iso19111.factory.CoordinateOperationFactory.create (α := ℝ)) s es t et d1 with
    | error _ => rw [e] at m; exact absurd m (Array.not_mem_empty o)
    | ok l => rw [e] at m; exact ⟨k, d1, l, rfl, rfl, rfl, e, m⟩
  extract_lets operations ranked ranked1 ranked2 list part work op ch gs inst line
  have all2 : All K ranked2 := by
    have a : All K ranked := all_rank kept _ _ _ _ _
    have b : All K ranked1 := by simp only [ranked1]; split; exacts [all_discard a, a]
    simp only [ranked2]; split; exacts [all_first b _ _, b]
  have work_ok : ∀ u w, Post (Selects K db s t) (work u w) := by
    intro u w
    dsimp -zeta only [work]
    extract_lets go
    have go_ok : ∀ u, Post (Selects K db s t) (go u) := by
      intro u
      dsimp -zeta only [go]
      refine post_bind (fun a _ => ?_)
      refine post_bind (fun b _ => ?_)
      extract_lets tc p prepared kept1 joined1 joined last
      have ok1 : ∀ x ∈ prepared, Sound K db s t x := prepare_sound p all2
      have ok2 : ∀ x ∈ joined, Sound K db s t x := by
        intro x hx
        rcases Array.mem_append.mp hx with hx | hx
        · exact ok1 x (Array.mem_filter.mp hx).1
        · exact prepare_sound p (all_discard (all_rank kept2 _ _ _ _ _)) x hx
      have last_ok : ∀ u o, Post (Selects K db s t) (last u o) := by
        intro u o
        dsimp -zeta only [last]
        clear_value ranked2 prepared joined
        extract_lets lonlat sa fin
        have fin_ok : ∀ u l, (∀ x ∈ l, Sound K db s t x) → Post (Selects K db s t) (fin u l) := fun u l hl =>
          answer_ok l hl w (some grids) policy _ axis _ _ _
        exact post_ite (fun _ => fin_ok () _ ok2) (fun _ => fin_ok () _ ok1)
      exact post_ite (fun _ => post_bind fun a _ => last_ok () (some a)) (fun _ => last_ok () none0)
    exact post_ite (fun _ => post_bind fun _ e => by cases e) (fun _ => go_ok ())
  clear_value work ranked2
  refine post_ite (fun one => post_ite (fun _ => post_bind fun b hb => ?_) (fun _ => work_ok () _)) (fun _ => work_ok () _)
  exact post_pure (single_selects all2 one hb)

/-- The two names are read as CRS, with the rules given for `+init=`, and the selection is one for these two CRS. -/
def Named (source target : String) (rules : Gen.iso19111.json.InitRules) (filter : CandidateFilter ℝ) (authority : String)
    (area : Option (Gen.iso19111.model.ObjectDomain ℝ)) (c : Selection ℝ) : Prop :=
  ∃ db s t, Gen.iso19111.factory.DatabaseContext.create (α := ℝ) = .ok db ∧
    Gen.iso19111.json.create_from_user_input_with_init_rules (α := ℝ) (Gen.iso19111.factory.add_type_crs_if_needed (α := ℝ) source) db rules = .ok s ∧
    Gen.iso19111.json.create_from_user_input_with_init_rules (α := ℝ) (Gen.iso19111.factory.add_type_crs_if_needed (α := ℝ) target) db rules = .ok t ∧
    Selects (Found filter db authority area (none, none) s t) db s t c

/-- Every selection by names is a selection for the two CRS these names give, in the area and for the authority asked. -/
theorem n2_select_in_area_with_rules (source target : String) (policy) (filter : CandidateFilter ℝ) (authority : String) (area) (rules)
    (c : Selection ℝ) (h : select_alternatives_in_area_with_rules source target policy filter authority area rules = .ok c) :
    Named source target rules filter authority area c := by
  unfold select_alternatives_in_area_with_rules at h
  obtain ⟨db, hdb, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  exact ⟨db, s, t, hdb, hs, ht, n2_select_alternatives_for_crs db s t _ _ c h⟩

/-- The same, `+init=` read as ISO 19111 asks. -/
theorem n2_select_in_area (source target : String) (policy) (filter : CandidateFilter ℝ) (authority : String) (area)
    (c : Selection ℝ) (h : select_alternatives_in_area source target policy filter authority area = .ok c) :
    Named source target .Iso19111 filter authority area c :=
  n2_select_in_area_with_rules source target policy filter authority area _ c h

/-- The same without an area. -/
theorem n2_select_with_authority (source target : String) (policy) (filter : CandidateFilter ℝ) (authority : String)
    (c : Selection ℝ) (h : select_alternatives_with_authority source target policy filter authority = .ok c) :
    Named source target .Iso19111 filter authority none c :=
  n2_select_in_area source target policy filter authority none c h

/-- The same without an area nor an authority. -/
theorem n2_select_alternatives (source target : String) (policy) (filter : CandidateFilter ℝ)
    (c : Selection ℝ) (h : select_alternatives source target policy filter = .ok c) :
    Named source target .Iso19111 filter "" none c :=
  n2_select_with_authority source target policy filter "" c h

end ProjModel.Gen.iso19111.select

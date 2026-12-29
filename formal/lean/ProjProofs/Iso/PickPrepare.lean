import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.select.s16

/-! # `iso19111::select`: the alternatives prepared from ranked candidates describe them, and the filter reaches them -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.select

open LotC

private theorem mem_forIn_id {ι β : Type} (G : β → Prop) (l : List ι) (f : ι → Array β → Id (ForInStep (Array β)))
    (hf : ∀ a ∈ l, ∀ s : Array β, (∀ x ∈ s, G x) → ∀ x ∈ (show ForInStep (Array β) from f a s).value, G x) :
    ∀ s : Array β, (∀ x ∈ s, G x) → ∀ x ∈ (show Array β from forIn (m := Id) l s f), G x := by
  induction l with
  | nil => intro s hs x hx; rw [List.forIn_nil] at hx; exact hs x hx
  | cons a l ih =>
    intro s hs x hx
    rw [List.forIn_cons] at hx
    have h := hf a List.mem_cons_self s hs
    match e : f a s with
    | .done s' => rw [e] at hx h; exact h x hx
    | .yield s' =>
      rw [e] at hx h
      exact ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)) s' h x hx

/-- What the item says of the operation `op`, ranked with the characteristics `c`. -/
def Describes (self : Preparer ℝ) (item : Gen.iso19111.alternatives.Item ℝ)
    (op : Gen.iso19111.model.CoordinateOperation ℝ) (c : Characteristics ℝ) : Prop :=
  item.iso = op ∧ item.name = c.name ∧ item.accuracy = c.accuracy ∧ item.approximate = c.approx ∧
    item.definition = (export' op self.source self.target self.db).toOption ∧
    item.grid_free = (grid_names (α := ℝ) op).isEmpty ∧
    (item.instantiable = true → c.exportable = true ∧
      (((proj_grids (α := ℝ) op self.db).toOption.getD (grid_names (α := ℝ) op)).all
        (fun g => Gen.gridpath.known_available (α := ℝ) g || (self.optional_grids_serve && Rs.startsWith g (Rs.pChar '@')))) = true)

/-- `prepare` makes nothing but descriptions of the candidates it is given: same operation, name, accuracy and
ballpark mark, its own export, and `instantiable` only with every grid at hand (or optional). -/
theorem prepare_describes (self : Preparer ℝ) (ranked : Array (Gen.iso19111.model.CoordinateOperation ℝ × Characteristics ℝ))
    (item : Gen.iso19111.alternatives.Item ℝ) (h : item ∈ self.prepare ranked) :
    ∃ p ∈ ranked, Describes self item p.1 p.2 := by
  revert item
  unfold Preparer.prepare
  simp only [id_run, id_pure, id_bind]
  rw [← Array.forIn_toList]
  refine mem_forIn_id (fun x => ∃ p ∈ ranked, Describes self x p.1 p.2) _ _ ?_ #[] (by simp)
  rintro ⟨op, c⟩ hm s hs
  have hm' : (op, c) ∈ ranked := Array.mem_toList_iff.mp hm
  dsimp only
  simp only [id_run, id_pure, id_bind, ForInStep.value]
  rw [← Array.forIn_toList]
  refine mem_forIn_id (fun x => ∃ p ∈ ranked, Describes self x p.1 p.2) _ _ ?_ s hs
  rintro ⟨pw, pe⟩ _ t ht x hx
  dsimp only at hx
  repeat' split at hx
  all_goals
    simp only [id_pure, id_bind, ForInStep.value] at hx
    try (exact ht x hx)
  all_goals
    rcases Array.mem_push.mp hx with old | rfl
    · exact ht x old
    · refine ⟨(op, c), hm', rfl, rfl, rfl, rfl, rfl, rfl, fun yes => ?_⟩
      exact Bool.and_eq_true_iff.mp yes

/-- Every grid of the operation is on disk, or is an optional one (`@`). -/
def Serves (db : Gen.iso19111.factory.DatabaseContext ℝ) (op : Gen.iso19111.model.CoordinateOperation ℝ) : Prop :=
  (((proj_grids (α := ℝ) op db).toOption.getD (grid_names (α := ℝ) op)).all
    (fun g => Gen.gridpath.known_available (α := ℝ) g || Rs.startsWith g (Rs.pChar '@'))) = true

/-- An item that can be run: the filter keeps its operation, its pipeline is that operation's export for the pair, and
its grids are at hand. -/
def SoundItem (filter : CandidateFilter ℝ) (db : Gen.iso19111.factory.DatabaseContext ℝ) (s t : Gen.iso19111.model.Crs ℝ)
    (x : Gen.iso19111.alternatives.Item ℝ) : Prop :=
  x.instantiable = true → filter.keeps x.iso = true ∧ x.definition = (export' x.iso s t db).toOption ∧ Serves db x.iso

private abbrev Ranked := Gen.iso19111.model.CoordinateOperation ℝ × Characteristics ℝ

/-- Each candidate of the list is kept by the filter, or is the default one (read out of range: not exportable). -/
def FilterKept (filter : CandidateFilter ℝ) (l : Array Ranked) : Prop := ∀ p ∈ l, p = default ∨ filter.keeps p.1 = true

theorem filterKept_rank (filter : CandidateFilter ℝ) (ops : Array (Gen.iso19111.model.CoordinateOperation ℝ)) (db s t av ex) :
    FilterKept filter (rank (ops.filter (fun o => filter.keeps o)) db s t av ex) := by
  intro p hp
  unfold rank Gen.grid_info.with_records_untouched at hp
  dsimp only at hp
  generalize hcs : (Array.map _ (ops.filter (fun o => filter.keeps o))) = cs at hp
  have m : p = default ∨ p ∈ cs := by
    have e : ∀ (o : Array ℤ) (i : Array Ranked),
        (forIn o i (fun k r => ForInStep.yield (r.push (Rs.idx cs k))) : Id _) = i ++ o.map (Rs.idx cs) := by
      intro o i
      change forIn o i (fun k r => (pure (ForInStep.yield (r.push (Rs.idx cs k))) : Id _)) = _
      rw [Array.forIn_pure_yield_eq_foldl, Array.foldl_push_eq_append]
      try rfl
      all_goals simp
    unfold sort at hp
    simp only [id_run, id_pure, id_bind, e, Array.empty_append] at hp
    obtain ⟨k, _, rfl⟩ := Array.mem_map.mp hp
    change cs.getD k.toNat default = default ∨ cs.getD k.toNat default ∈ cs
    rw [Array.getD_eq_getD_getElem?]
    cases x : cs[k.toNat]? with
    | none => exact Or.inl rfl
    | some y => exact Or.inr (Array.mem_of_getElem? x)
  refine m.imp id (fun m => ?_)
  subst hcs
  obtain ⟨o, ho, rfl⟩ := Array.mem_map.mp m
  exact (Array.mem_filter.mp ho).2

private theorem filterKept_discard {filter : CandidateFilter ℝ} {l : Array Ranked} (h : FilterKept filter l) :
    FilterKept filter (discard_missing l) := fun p hp => h p (by unfold discard_missing at hp; exact (Array.mem_filter.mp hp).1)

theorem sound_prepare {filter : CandidateFilter ℝ} (self : Preparer ℝ) {ranked : Array Ranked}
    (k : FilterKept filter ranked) : ∀ x ∈ self.prepare ranked, SoundItem filter self.db self.source self.target x := by
  intro x hx yes
  obtain ⟨p, hp, iso, _, _, _, definition, _, inst⟩ := prepare_describes self ranked x hx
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

/-- Every alternative that can be run, prepared from the ranking of the candidates the filter keeps, is of a kept
operation, carries that operation's export for the pair, and has its grids at hand. -/
theorem prepare_rank_sound (filter : CandidateFilter ℝ) (self : Preparer ℝ)
    (ops : Array (Gen.iso19111.model.CoordinateOperation ℝ)) (av ex) :
    ∀ x ∈ self.prepare (rank (ops.filter (fun o => filter.keeps o)) self.db self.source self.target av ex),
      SoundItem filter self.db self.source self.target x :=
  sound_prepare self (filterKept_rank filter ops self.db self.source self.target av ex)

/-- The same when the candidates with a missing grid are dropped first (the second search of the selection). -/
theorem prepare_discard_sound (filter : CandidateFilter ℝ) (self : Preparer ℝ)
    (ops : Array (Gen.iso19111.model.CoordinateOperation ℝ)) (av ex) :
    ∀ x ∈ self.prepare (discard_missing
        (rank (ops.filter (fun o => filter.keeps o)) self.db self.source self.target av ex)),
      SoundItem filter self.db self.source self.target x :=
  sound_prepare self (filterKept_discard (filterKept_rank filter ops self.db self.source self.target av ex))

/-- A pipeline from `single_operation` is the export of the operation it was given, which exports and has every grid on
disk or optional; its name, ballpark mark and accuracy are those of the characteristics. -/
theorem single_operation_pipeline (op : Gen.iso19111.model.CoordinateOperation ℝ) (c : Characteristics ℝ)
    (db : Gen.iso19111.factory.DatabaseContext ℝ) (s t : Gen.iso19111.model.Crs ℝ) (definition : String) (lf : Bool)
    (name : String) (accuracy : Option ℝ) (ballpark : Bool)
    (h : single_operation op c db s t = .ok (.Pipeline definition lf name accuracy ballpark)) :
    export' op s t db = .ok definition ∧ c.exportable = true ∧ Serves db op ∧ name = c.name ∧ ballpark = c.approx ∧
      accuracy = (if c.accuracy ≥ (0.0 : ℝ) then some c.accuracy else none) := by
  unfold single_operation at h
  obtain ⟨grids, hg, h⟩ := bind_eq_ok h
  by_cases all : grids.all (fun g => grid_serves (α := ℝ) g) = true
  · simp only [all, not_true_eq_false, if_false] at h
    by_cases ex : c.exportable = true
    · simp only [ex, not_true_eq_false, if_false, pure_bind] at h
      obtain ⟨d, hd, h⟩ := bind_eq_ok h
      cases h
      refine ⟨hd, ex, ?_, rfl, rfl, ?_⟩
      · unfold Serves
        rw [hg]; exact all
      · split
        · exact (if_pos (of_decide_eq_true (by assumption))).symm
        · exact (if_neg (fun c => absurd (decide_eq_true c) (by assumption))).symm
    · simp only [ex, not_false_eq_true, if_true] at h
      cases h
  · simp only [all, not_false_eq_true, if_true] at h
    cases h

end ProjModel.Gen.iso19111.select

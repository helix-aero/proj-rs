import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the chains through two CRSs of the datums, and the operations made without the registry -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N1Links

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

theorem via {σ β : Type} (x : Id σ) (k : σ → Id β) (G : β → Prop) (Q : σ → Prop) (h : Q (Id.run x))
    (g : ∀ s, Q s → G (Id.run (k s))) : G (Id.run (x >>= k)) := g _ h

/-- One round of a loop: it stops with `Q`, or goes on with `P`. -/
def Round {σ : Type} (P Q : σ → Prop) (t : ForInStep σ) : Prop := (∃ s, t = .done s ∧ Q s) ∨ (∃ s, t = .yield s ∧ P s)

theorem search {σ β : Type} (a : Array β) (init : σ) (f : β → σ → Id (ForInStep σ)) (P Q : σ → Prop) (h : P init) (hq : ∀ s, P s → Q s)
    (step : ∀ x ∈ a, ∀ s, P s → Round P Q (Id.run (f x s))) : Q (Id.run (forIn a init f)) :=
  LotC.array_inv a init f (fun _ => P) Q h hq (fun i hi s hs => step a[i] (Array.getElem_mem hi) s hs)

variable {α : Type} [Num α]

/-- A chain of a pivot: what goes from the source to the pivot, a change of epoch, the operation prepared, another change of epoch, what goes
from the pivot to the target; its first end and its last one are the source and the target asked for. -/
def Pivoted (r : Unit → Gen.crs.ignf_definition.Cycle α) (second : Array (CoordinateOperation α)) (first third : Option (CoordinateOperation α))
    (changes : Array (CoordinateOperation α) × Array (CoordinateOperation α)) (prepare : CoordinateOperation α → CoordinateOperation α)
    (source target : Crs α) (context : CoordinateOperationContext α) (o : CoordinateOperation α) : Prop :=
  ∃ operation ∈ second, ∃ index : Int, (r ()).part0.iso19111_compound_compute_metadata
    (pivot_endpoints (first.toArray ++ (Rs.getO changes.1 index).toArray ++ #[prepare operation] ++ (Rs.getO changes.2 index).toArray ++ third.toArray) source target)
    context = some o

theorem pivot_chains_once (r : Unit → Gen.crs.ignf_definition.Cycle α) (second : Array (CoordinateOperation α)) (first third : Option (CoordinateOperation α))
    (changes : Array (CoordinateOperation α) × Array (CoordinateOperation α)) (prepare : CoordinateOperation α → CoordinateOperation α)
    (source target : Crs α) (context : CoordinateOperationContext α) :
    ∀ o ∈ pivot_chains.once r second first third changes prepare source target context, Pivoted r second first third changes prepare source target context o := by
  unfold pivot_chains.once
  obtain ⟨src, dst⟩ := changes
  let P := fun s : Array (CoordinateOperation α) => ∀ o ∈ s, Pivoted r second first third (src, dst) prepare source target context o
  change P _
  refine via _ _ P P (search _ _ _ P P (fun o ho => absurd ho (Array.not_mem_empty o)) (fun _ h => h) ?_) (fun s h => h)
  intro index _ s hs
  refine via _ _ (Round P P) P (search _ _ _ P P hs (fun _ h => h) ?_) (fun s h => Or.inr ⟨s, rfl, h⟩)
  intro operation ho s hs
  refine Or.inr ⟨_, rfl, ?_⟩
  intro o h
  rcases Array.mem_append.mp h with h | h
  · exact hs o h
  · refine ⟨operation, ho, index, ?_⟩
    have := Option.mem_toArray.mp h
    dsimp only
    rw [Array.append_singleton]
    rw [Array.empty_append] at this
    exact this

/-- Every operation given back is such a chain, for one of the operations between the two pivots. -/
theorem n1_pivot_chains (second : Array (CoordinateOperation α)) (first third : Option (CoordinateOperation α))
    (changes : Array (CoordinateOperation α) × Array (CoordinateOperation α)) (prepare : CoordinateOperation α → CoordinateOperation α)
    (source target : Crs α) (context : CoordinateOperationContext α) :
    ∀ o ∈ pivot_chains second first third changes prepare source target context,
      Pivoted (Gen.crs.ignf_definition.deep Rs.loopFuel) second first third changes prepare source target context o :=
  pivot_chains_once _ second first third changes prepare source target context

/-- A chain through a CRS on the datum of the source and one on the datum of the target, with a leg on each side. -/
def TwoDatums (r : Unit → Gen.crs.ignf_definition.Cycle α) (source target : Crs α) (context : CoordinateOperationContext α)
    (o : CoordinateOperation α) : Prop :=
  ∃ source_datum target_datum left right left_leg right_leg first third second changes prepare,
    (r ()).part1.iso19111_factory_datum_identity source context.db = some source_datum
    ∧ (r ()).part1.iso19111_factory_datum_identity target context.db = some target_datum
    ∧ left ∈ (r ()).part1.iso19111_factory_candidate_geodetic_crs context.db context.authority source_datum source
    ∧ right ∈ (r ()).part1.iso19111_factory_candidate_geodetic_crs context.db context.authority target_datum target
    ∧ (left_leg = left ∨ left_leg = (r ()).part1.iso19111_factory_promote_crs_to_3d left context.db)
    ∧ (right_leg = right ∨ right_leg = (r ()).part1.iso19111_factory_promote_crs_to_3d right context.db)
    ∧ (r ()).part1.iso19111_factory_pivot_leg source left_leg = some first ∧ (r ()).part1.iso19111_factory_pivot_leg right_leg target = some third
    ∧ o ∈ (r ()).part1.iso19111_factory_pivot_chains second first third changes prepare source target context

theorem datum_pivot_once (r : Unit → Gen.crs.ignf_definition.Cycle α) (source target : Crs α) (epochs : Epochs α)
    (context : CoordinateOperationContext α) :
    ∀ o ∈ datum_pivot_operations.once r source target epochs context, TwoDatums r source target context o := by
  unfold datum_pivot_operations.once
  let P := fun s : Array (CoordinateOperation α) => ∀ o ∈ s, TwoDatums r source target context o
  have p0 : P #[] := fun o ho => absurd ho (Array.not_mem_empty o)
  change P _
  split
  swap
  · exact p0
  rename_i source_datum target_datum e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  split
  · exact p0
  extract_lets both sources targets factory single pairs0 pairs res0 kind inner0 inner linked iterations
  have pairs_mem : ∀ x ∈ pairs, x.1 ∈ sources ∧ x.2 ∈ targets := by
    intro x hx
    have hx : x ∈ pairs0 := by
      have : x ∈ Rs.sortBy _ pairs0 := hx
      unfold Rs.sortBy at this
      simpa using this
    have hx : x ∈ (if single = true then #[] else sources.flatMap fun left => targets.map fun right => (left, right)) := hx
    split at hx
    · exact absurd hx (Array.not_mem_empty x)
    · obtain ⟨a, ha, hx⟩ := Array.mem_flatMap.mp hx
      obtain ⟨b, hb, rfl⟩ := Array.mem_map.mp hx
      exact ⟨ha, hb⟩
  have linked_ok : ∀ left ∈ sources, ∀ right ∈ targets, P (linked left right) := by
    intro left hl right hr o ho
    by_cases b : both = true
    · simp only [linked, b, ite_true] at ho
      split at ho
      · rename_i first third e
        obtain ⟨l1, l2⟩ := Prod.mk.inj e
        split at ho
        · split at ho
          · exact ⟨_, _, left, right, _, _, first, third, _, _, _, e1, e2, hl, hr, Or.inr rfl, Or.inr rfl, l1, l2, ho⟩
          · exact absurd ho (Array.not_mem_empty o)
        · exact absurd ho (Array.not_mem_empty o)
      · exact absurd ho (Array.not_mem_empty o)
    · simp only [linked, b] at ho
      split at ho
      · rename_i first third e
        obtain ⟨l1, l2⟩ := Prod.mk.inj e
        split at ho
        · split at ho
          · exact ⟨_, _, left, right, _, _, first, third, _, _, _, e1, e2, hl, hr, Or.inl rfl, Or.inl rfl, l1, l2, ho⟩
          · exact absurd ho (Array.not_mem_empty o)
        · exact absurd ho (Array.not_mem_empty o)
      · exact absurd ho (Array.not_mem_empty o)
  clear_value linked pairs
  let S := fun s : Option (Array (CoordinateOperation α)) × Array (CoordinateOperation α) => P s.2 ∧ ∀ v, s.1 = some v → P v
  have app : ∀ a b, P a → P b → P (a ++ b) := by
    intro a b ha hb o ho
    rcases Array.mem_append.mp ho with ho | ho
    · exact ha o ho
    · exact hb o ho
  have go : ∀ a, P a → Round S S (.yield (none, a)) := fun a h => Or.inr ⟨_, rfl, h, fun v e => by cases e⟩
  have stop : ∀ v a, P v → P a → Round S S (.done (some v, a)) := fun v a hv h => Or.inl ⟨_, rfl, h, fun w e => by cases e; exact hv⟩
  have fork : ∀ (c : Prop) [Decidable c] v, P v → Round S S (Id.run (if c then pure (ForInStep.done (some v, v)) else pure (ForInStep.yield (none, v)))) := by
    intro c _ v hv
    split
    · exact stop _ _ hv hv
    · exact go _ hv
  have start : ∀ a, P a → S (none, a) := fun a h => ⟨h, fun v e => by cases e⟩
  refine via _ _ P S (search _ _ _ S S (start _ p0) (fun _ h => h) ?_) (fun s hs => ?_)
  · intro x hx s hs
    obtain ⟨left, right⟩ := x
    obtain ⟨hl, hr⟩ := pairs_mem _ hx
    dsimp only
    by_cases b : both = true
    · simp only [b, ite_true]
      split
      · rename_i first third e
        obtain ⟨l1, l2⟩ := Prod.mk.inj e
        split
        · exact fork _ _ (app _ _ hs.1 (fun o ho => ⟨_, _, left, right, _, _, first, third, _, _, _, e1, e2, hl, hr, Or.inr rfl, Or.inr rfl, l1, l2, ho⟩))
        · exact go _ hs.1
      · exact go _ hs.1
    · simp only [b]
      split
      · rename_i first third e
        obtain ⟨l1, l2⟩ := Prod.mk.inj e
        split
        · exact fork _ _ (app _ _ hs.1 (fun o ho => ⟨_, _, left, right, _, _, first, third, _, _, _, e1, e2, hl, hr, Or.inl rfl, Or.inl rfl, l1, l2, ho⟩))
        · exact go _ hs.1
      · exact go _ hs.1
  obtain ⟨ret, res⟩ := s
  dsimp only
  cases ret with
  | some v => exact hs.2 v rfl
  | none =>
    dsimp only
    split
    · exact hs.1
    refine via _ _ P S (search _ _ _ S S (start _ hs.1) (fun _ h => h) ?_) (fun s hs => ?_)
    swap
    · obtain ⟨x, y⟩ := s
      cases x with
      | none => exact hs.1
      | some v => exact hs.2 v rfl
    intro iteration _ s hs
    refine via _ _ (Round S S) S (search _ _ _ S S (start _ hs.1) (fun _ h => h) ?_) (fun s hs => ?_)
    · intro left hl s hs
      split
      · exact go _ hs.1
      refine via _ _ (Round S S) S (search _ _ _ S S (start _ hs.1) (fun _ h => h) ?_) (fun s hs => ?_)
      swap
      · obtain ⟨x, y⟩ := s
        cases x with
        | none => exact go _ hs.1
        | some v => exact stop _ _ (hs.2 v rfl) hs.1
      intro right hr s hs
      split
      · exact go _ hs.1
      split
      · exact go _ hs.1
      have hres := app _ _ hs.1 (linked_ok left hl right hr)
      split
      · exact stop _ _ hres hres
      · exact go _ hres
    · obtain ⟨x, y⟩ := s
      cases x with
      | some v => exact stop _ _ (hs.2 v rfl) hs.1
      | none =>
        dsimp only
        refine via _ _ (Round S S) S (search _ _ _ S S (start _ hs.1) (fun _ h => h) ?_) (fun s hs => ?_)
        swap
        · obtain ⟨x, y⟩ := s
          cases x with
          | none => exact go _ hs.1
          | some v => exact stop _ _ (hs.2 v rfl) hs.1
        intro left hl s hs
        refine via _ _ (Round S S) S (search _ _ _ S S (start _ hs.1) (fun _ h => h) ?_) (fun s hs => ?_)
        swap
        · obtain ⟨x, y⟩ := s
          cases x with
          | none => exact go _ hs.1
          | some v => exact stop _ _ (hs.2 v rfl) hs.1
        intro right hr s hs
        split
        · exact go _ hs.1
        have hres := app _ _ hs.1 (linked_ok left hl right hr)
        split
        · exact stop _ _ hres hres
        · exact go _ hres

/-- Every operation given back goes through a CRS on the datum of the source and one on the datum of the target, both candidates of the registry
(or their 3D form), with a leg on each side; without a datum on one side there is none. -/
theorem n1_datum_pivot_operations (source target : Crs α) (epochs : Epochs α) (context : CoordinateOperationContext α) :
    ∀ o ∈ datum_pivot_operations source target epochs context,
      TwoDatums (Gen.crs.ignf_definition.deep Rs.loopFuel) source target context o :=
  datum_pivot_once _ source target epochs context

end ProjModel.N1Links

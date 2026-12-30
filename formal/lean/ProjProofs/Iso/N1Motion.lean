import ProjProofs.LemmasC
import ProjProofs.Iso.M5Ops
import ProjModel.Gen.crs.s15

/-! # `iso19111::factory`: the chains made of candidates -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.N1Motion

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

/-- What is known of the value of a computation when it does not fail. -/
def Ok {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ v, x = .ok v → P v

theorem Ok.bind {ε β γ : Type} {P : γ → Prop} {x : Except ε β} {k : β → Except ε γ} (h : ∀ v, x = .ok v → Ok P (k v)) : Ok P (x >>= k) := by
  intro v hv
  obtain ⟨a, ha, hv⟩ := LotC.bind_eq_ok hv
  exact h a ha v hv

theorem Ok.pure {ε β : Type} {P : β → Prop} {v : β} (h : P v) : Ok P (Pure.pure v : Except ε β) := by
  intro w hw; cases hw; exact h

theorem Ok.ite {ε β : Type} {P : β → Prop} {c : Prop} [Decidable c] {x y : Except ε β} (h1 : c → Ok P x) (h2 : ¬ c → Ok P y) :
    Ok P (if c then x else y) := by
  split
  · exact h1 (by assumption)
  · exact h2 (by assumption)

/-- A loop that keeps `P` and never stops early. -/
def Stays {σ : Type} (P : σ → Prop) (t : ForInStep σ) : Prop := ∃ s, t = .yield s ∧ P s

theorem Ok.loop {ε β σ : Type} {P : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (h0 : P init)
    (step : ∀ x ∈ a, ∀ s, P s → Ok (Stays P) (f x s)) : Ok P (forIn a init f) := by
  intro v hv
  refine LotC.array_inv_e a init v f (fun _ => P) P h0 (fun _ h => h) ?_ hv
  intro i hi s t hs ht
  obtain ⟨s', rfl, h⟩ := step _ (Array.getElem_mem hi) s hs t ht
  exact h

theorem Ok.next {ε σ : Type} {P : σ → Prop} {s : σ} (h : P s) : Ok (Stays P) (Pure.pure (ForInStep.yield s) : Except ε _) :=
  Ok.pure ⟨s, rfl, h⟩

/-- A loop that may stop early with an answer. -/
theorem Ok.search {ε β σ : Type} {P : σ → Prop} {Q : σ → Prop} (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (h0 : P init)
    (hq : ∀ s, P s → Q s) (step : ∀ x ∈ a, ∀ s, P s → Ok (fun t => (∃ s', t = .done s' ∧ Q s') ∨ (∃ s', t = .yield s' ∧ P s')) (f x s)) :
    Ok Q (forIn a init f) := by
  intro v hv
  refine LotC.array_inv_e a init v f (fun _ => P) Q h0 hq ?_ hv
  intro i hi s t hs ht
  rcases step _ (Array.getElem_mem hi) s hs t ht with ⟨s', rfl, h⟩ | ⟨s', rfl, h⟩ <;> exact h

variable {α : Type} [Num α]

/-- One operation found with a point motion: a chain that holds the point motion of the registry with the two epochs asked for, or an operation
without the registry. -/
def Moved (r : Unit → Gen.crs.ignf_definition.Cycle α) (self : CoordinateOperationFactory) (source target : Crs α) (a b : α)
    (context : CoordinateOperationContext α) (o : CoordinateOperation α) : Prop :=
  (∃ crs, ∃ motions : Array (Transformation α), ∃ motion ∈ motions, ∃ chain,
    (r ()).part1.iso19111_factory_AuthorityFactory_get_point_motion_operations_for (AuthorityFactory.create context.db context.authority) crs .Proj = .ok motions
    ∧ CoordinateOperation.Transformation (point_motion_with_epochs motion a b) ∈ chain
    ∧ (r ()).part0.iso19111_compound_compute_metadata chain context = some o)
  ∨ ∃ forced, (r ()).part1.iso19111_factory_CoordinateOperationFactory_forced_geodetic_operations self source target context = .ok forced ∧ o ∈ forced

/-- With two epochs: an answer needs two epochs that differ, and each operation given back either is a chain that holds a point motion of the registry
for the source, moved from the first epoch to the second, or is one of the operations made without the registry. -/
theorem n1_point_motion_from_database (self : CoordinateOperationFactory) (source target : Crs α) (a b : α) (context : CoordinateOperationContext α) :
    Ok (fun x => ∀ l, x = some l → ¬ Num.eq a b ∧ ∀ o ∈ l, Moved (Gen.crs.ignf_definition.deep Rs.loopFuel) self source target a b context o)
      (self.point_motion_from_database source a target b context) := by
  unfold CoordinateOperationFactory.point_motion_from_database
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
  unfold CoordinateOperationFactory.point_motion_from_database.once
  refine Ok.ite (fun _ => Ok.pure (fun l h => by cases h)) (fun n => ?_)
  split
  swap
  · exact Ok.pure (fun l h => by cases h)
  dsimp only
  refine Ok.bind (fun sources hsources => ?_)
  refine Ok.ite (fun _ => Ok.pure (fun l h => by cases h)) (fun _ => Ok.bind (fun targets _ => ?_))
  refine Ok.ite (fun _ => Ok.pure (fun l h => by cases h)) (fun _ => ?_)
  let L := fun s : Array (CoordinateOperation α) => ∀ o ∈ s, Moved r self source target a b context o
  refine Ok.bind (fun s hs => ?_)
  have key := Ok.search (P := fun s : Option (Option (Array (CoordinateOperation α))) × Array (CoordinateOperation α) => s.1 = none ∧ L s.2)
    (Q := fun s => s.1 = some none ∨ (s.1 = none ∧ L s.2)) _ _ _ ⟨rfl, fun o ho => absurd ho (Array.not_mem_empty o)⟩ (fun _ h => Or.inr h) ?_ s hs
  · obtain ⟨x, y⟩ := s
    rcases key with h | ⟨h, hl⟩
    · cases h
      exact Ok.pure (fun l h => by cases h)
    · cases h
      refine Ok.bind (fun forced hf => Ok.pure (fun l h => ?_))
      cases h
      refine ⟨n, fun o ho => ?_⟩
      rcases Array.mem_append.mp ho with ho | ho
      · exact hl o ho
      · exact Or.inr ⟨forced, hf, ho⟩
  · intro x hx s hs
    have hm : x.1 ∈ sources := (Array.of_mem_zip hx).1
    have add : ∀ chain o, (r ()).part0.iso19111_compound_compute_metadata chain context = some o →
        CoordinateOperation.Transformation (point_motion_with_epochs x.1 a b) ∈ chain → L (s.2.push o) := by
      intro chain o ho hc o' h
      rcases Array.mem_push.mp h with h | rfl
      · exact hs.2 o' h
      · exact Or.inl ⟨_, sources, x.1, hm, chain, hsources, hc, ho⟩
    repeat' first
      | with_reducible refine Ok.ite (fun _ => ?_) (fun _ => ?_)
      | with_reducible refine Ok.bind (fun _ _ => ?_)
      | with_reducible exact Ok.pure (Or.inl ⟨_, rfl, Or.inl rfl⟩)
      | with_reducible exact Ok.pure (Or.inr ⟨_, rfl, rfl, hs.2⟩)
      | (refine Ok.pure (Or.inr ⟨_, rfl, rfl, add _ _ (by assumption) ?_⟩); simp only [Array.mem_push, true_or, or_true])
      | split

end ProjModel.N1Motion

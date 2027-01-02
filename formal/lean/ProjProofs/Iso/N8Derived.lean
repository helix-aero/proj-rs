import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.derived.s03
import ProjModel.Gen.iso19111.derived.s11
import ProjModel.Gen.iso19111.derived.s04

/-! # `iso19111/derived.rs`: a chain without its steps that undo each other, the conversion of a derived CRS -/

set_option linter.unusedSectionVars false

namespace ProjModel.N8Derived

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

/-- `m` is `l` without some neighbours `a, b` for which `p a b` holds, taken away one pair after the other. -/
inductive Drops {β : Type} (p : β → β → Prop) (l : List β) : List β → Prop
  | refl : Drops p l l
  | step (x y : List β) (a b : β) : Drops p l (x ++ a :: b :: y) → p a b → Drops p l (x ++ y)

theorem Drops.facts {β : Type} {p : β → β → Prop} {l m : List β} (h : Drops p l m) :
    m.Sublist l ∧ m.length % 2 = l.length % 2 ∧ (m = l ∨ m.length < l.length) := by
  induction h with
  | refl => exact ⟨List.Sublist.refl _, rfl, Or.inl rfl⟩
  | step x y a b _ _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨List.Sublist.trans (List.Sublist.append (List.Sublist.refl x)
      (((List.Sublist.refl y).cons b).cons a)) h1, ?_, Or.inr ?_⟩
    · simp only [List.length_append, List.length_cons] at h2 ⊢; omega
    · have : (x ++ a :: b :: y).length ≤ l.length := h1.length_le
      simp only [List.length_append, List.length_cons] at this ⊢; omega

/-- `r` leads back from where `l` goes, to the CRS `l` starts from. -/
def Undone (l r : CoordinateOperation α) : Prop :=
  l.is_equivalent_to r.inverse = true ∧ ∃ s t, l.source_crs = some s ∧ r.target_crs = some t ∧
    s.is_equivalent_to_with t equiv.Equivalence.Equivalent = true

theorem via {σ β : Type} (x : Id σ) (k : σ → Id β) (G : β → Prop) (Q : σ → Prop) (h : Q (Id.run x))
    (g : ∀ s, Q s → G (Id.run (k s))) : G (Id.run (x >>= k)) := g _ h

theorem slice_drop {β : Type} (a : Array β) (k : ℕ) :
    (Rs.slice a 0 (k : ℤ) ++ Rs.slice a ((k : ℤ) + 2) (Int.ofNat a.size)).toList
      = a.toList.take k ++ a.toList.drop (k + 2) := by
  have e : ((k : ℤ) + 2).toNat = k + 2 := by omega
  simp [Rs.slice, e]

theorem list_split {β : Type} (l : List β) (k : ℕ) (h : k + 1 < l.length) :
    l = l.take k ++ l[k] :: l[k + 1] :: l.drop (k + 2) := by
  conv_lhs => rw [← List.take_append_drop k l]
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]

/-- What the outer loop leaves. -/
def Left (steps : Array (CoordinateOperation α)) (ix : Array ℤ) : Prop :=
  Drops Undone steps.toList (ix.toList.map (Rs.idx steps))

def Done (steps : Array (CoordinateOperation α)) (ix : Array ℤ) : Prop :=
  Left steps ix ∧ (ix.size ≤ 2 ∨ ∀ k : ℕ, k + 1 < ix.size → ¬ Undone (Rs.idx steps (Rs.idx ix k)) (Rs.idx steps (Rs.idx ix (k + 1))))

theorem left_start (steps : Array (CoordinateOperation α)) : Left steps (Rs.rangeI 0 (Int.ofNat steps.size)) := by
  have : (Rs.rangeI 0 (Int.ofNat steps.size)).toList.map (Rs.idx steps) = steps.toList := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, Array.getElem_toList, LotC.rangeI_get, zero_add]
      rw [LotC.idx_eq _ _ (by simpa using h2)]
      rfl
  unfold Left
  rw [this]
  exact .refl

theorem left_drop (steps : Array (CoordinateOperation α)) (ix : Array ℤ) (h : Left steps ix) (k : ℕ) (hk : k + 1 < ix.size)
    (u : Undone (Rs.idx steps (Rs.idx ix k)) (Rs.idx steps (Rs.idx ix (k + 1)))) :
    Left steps (Rs.slice ix 0 (k : ℤ) ++ Rs.slice ix ((k : ℤ) + 2) (Int.ofNat ix.size)) := by
  unfold Left at *
  rw [slice_drop ix k, List.map_append]
  refine .step _ _ (Rs.idx steps (Rs.idx ix k)) (Rs.idx steps (Rs.idx ix (k + 1))) ?_ u
  rw [list_split ix.toList k (by simpa using hk), List.map_append] at h
  have e : ((k : ℤ) + 1).toNat = k + 1 := by omega
  rw [LotC.idx_eq ix k (by simp; omega), LotC.idx_eq ix (k + 1) (by omega)]
  simpa [e] using h

theorem cancels_iff (l r : CoordinateOperation α) :
    ((l.is_equivalent_to r.inverse) && (match (l.source_crs, r.target_crs) with | (some source, some target) => (if ((source.is_equivalent_to_with target equiv.Equivalence.Equivalent) = true) then true else false) | _ => false)) = true
      ↔ Undone l r := by
  unfold Undone
  cases l.source_crs <;> cases r.target_crs <;> simp

/-- What the inner loop leaves: the same places with nothing to take away, or fewer places. -/
def Mid (steps : Array (CoordinateOperation α)) (ix : Array ℤ) (s : Array ℤ × Bool) : Prop :=
  (s.2 = false ∧ s.1 = ix ∧ ∀ k : ℕ, k + 1 < ix.size → ¬ Undone (Rs.idx steps (Rs.idx ix k)) (Rs.idx steps (Rs.idx ix (k + 1)))) ∨
    (s.2 = true ∧ Left steps s.1 ∧ s.1.size < ix.size)

/-- What is said of a result. -/
def Good (steps out : Array (CoordinateOperation α)) : Prop :=
  Drops Undone steps.toList out.toList ∧
    (out.size ≤ 2 ∨ ∀ k : ℕ, k + 1 < out.size → ¬ Undone (Rs.idx out k) (Rs.idx out (k + 1)))

theorem good_of_done (steps : Array (CoordinateOperation α)) (ix : Array ℤ) (h : Done steps ix) :
    Good steps (ix.map (Rs.idx steps)) := by
  refine ⟨by simpa [Left] using h.1, h.2.imp (by simp) fun g k hk => ?_⟩
  rw [Array.size_map] at hk
  have := g k hk
  rw [LotC.idx_eq _ _ (by simp; omega), LotC.idx_eq _ _ (by simp; omega)]
  rw [LotC.idx_eq ix _ (by simp; omega), LotC.idx_eq ix _ (by simp; omega)] at this
  simpa using this

/-- Every result of `remove_consecutive_inverse`, for fewer than a million steps: the steps in their order without pairs of
neighbours that undo each other, taken away one pair after the other; and when more than two steps are left, no such pair is. -/
theorem n8_remove_consecutive_inverse (steps : Array (CoordinateOperation α)) (h : steps.size < 1000000) :
    Drops Undone steps.toList (derived.remove_consecutive_inverse steps).toList ∧
      ((derived.remove_consecutive_inverse steps).size ≤ 2 ∨
        ∀ k : ℕ, k + 1 < (derived.remove_consecutive_inverse steps).size →
          ¬ Undone (Rs.idx (derived.remove_consecutive_inverse steps) k) (Rs.idx (derived.remove_consecutive_inverse steps) (k + 1))) := by
  change Good steps _
  unfold derived.remove_consecutive_inverse
  split
  · next g => exact ⟨.refl, Or.inl (by simpa using g)⟩
  next g =>
  refine via _ _ (Good steps) (Done steps) (LotC.while_inv Rs.loopFuel _ _ (Left steps) (Done steps) (fun ix => ix.size) ?_ ?_ ?_) ?_
  · exact left_start steps
  · simpa [Rs.loopFuel] using h
  · intro i ix hl
    have hs : ix.size ≤ steps.size := by simpa using hl.facts.1.length_le
    simp only []
    refine via _ _ (fun t => (∃ s', t = ForInStep.done s' ∧ Done steps s') ∨ ∃ s', t = ForInStep.yield s' ∧ Left steps s' ∧ s'.size < ix.size)
      (Mid steps ix) (LotC.range_inv 0 _ (by unfold Rs.imax; omega) _ _
        (fun i s => s = (ix, false) ∧ ∀ k : ℕ, (k : ℤ) < i → ¬ Undone (Rs.idx steps (Rs.idx ix k)) (Rs.idx steps (Rs.idx ix (k + 1))))
        (Mid steps ix) ⟨rfl, fun k hk => by omega⟩ ?_ ?_) ?_
    · rintro s ⟨rfl, hn⟩
      refine Or.inl ⟨rfl, rfl, fun k hk => hn k ?_⟩
      unfold Rs.imax Rs.imin
      simp only [Int.ofNat_eq_natCast]
      omega
    · rintro i s hi hi2 ⟨rfl, hn⟩
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      have hk : k + 1 < ix.size := by
        unfold Rs.imax Rs.imin at hi2
        simp only [Int.ofNat_eq_natCast] at hi2
        omega
      simp only []
      by_cases u : Undone (Rs.idx steps (Rs.idx ix k)) (Rs.idx steps (Rs.idx ix (k + 1)))
      · refine Or.inl ⟨_, ite_eq_left ((cancels_iff _ _).2 u), Or.inr ⟨rfl, left_drop steps ix hl k hk u, ?_⟩⟩
        change (Rs.slice ix 0 (k : ℤ) ++ Rs.slice ix ((k : ℤ) + 2) (Int.ofNat ix.size)).size < _
        have := congrArg List.length (slice_drop ix k)
        simp only [Array.length_toList, List.length_append, List.length_take, List.length_drop] at this
        omega
      · refine Or.inr ⟨_, ite_eq_right (fun c => u ((cancels_iff _ _).1 c)), rfl, fun j hj => ?_⟩
        rcases (by omega : (j : ℤ) < k ∨ j = k) with c | rfl
        · exact hn j c
        · exact u
    · rintro ⟨s, b⟩ hm
      simp only []
      rcases hm with ⟨hb, rfl, hn⟩ | ⟨hb, h1, h2⟩
      · simp only [] at hb
        subst hb
        exact Or.inl ⟨_, rfl, hl, Or.inr hn⟩
      · simp only [] at hb h1 h2
        subst hb
        split
        · next c => exact Or.inl ⟨_, rfl, h1, Or.inl (by simpa using c)⟩
        · exact Or.inr ⟨_, rfl, h1, h2⟩
  · intro ix hd
    simp only []
    split
    · next e =>
      have := good_of_done steps ix hd
      have f := this.1.facts.2.2
      have q : (ix.map (Rs.idx steps)) = steps := by
        apply Array.toList_inj.mp
        refine f.resolve_right ?_
        simp only [Int.ofNat_eq_natCast, Nat.cast_inj] at e
        simp [e]
      rw [q] at this
      exact this
    · exact good_of_done steps ix hd

/-- A result of `remove_consecutive_inverse` keeps steps in their order and takes away an even number of them. -/
theorem n8_remove_consecutive_inverse_sublist (steps : Array (CoordinateOperation α)) (h : steps.size < 1000000) :
    (derived.remove_consecutive_inverse steps).toList.Sublist steps.toList ∧
      (derived.remove_consecutive_inverse steps).size % 2 = steps.size % 2 := by
  have := (n8_remove_consecutive_inverse steps h).1.facts
  exact ⟨this.1, by simpa using this.2.1⟩

/-- `derived_parts` answers exactly for a projected, derived projected or derived CRS, with the base CRS of that CRS and a
conversion that goes from this base to the CRS itself. -/
theorem n8_derived_parts (crs base : Crs α) (c : Conversion α) (h : derived.derived_parts crs = some (c, base)) :
    c.source_crs = some base ∧ c.target_crs = some crs := by
  unfold derived.derived_parts at h
  cases crs <;> cases h <;> exact ⟨rfl, rfl⟩

/-- `is_derived` holds exactly for a projected, derived projected or derived CRS. -/
theorem n8_is_derived (crs : Crs α) :
    derived.is_derived crs = true ↔ (∃ p, crs = .Projected p) ∨ (∃ p, crs = .DerivedProjected p) ∨ ∃ p, crs = .Derived p := by
  unfold derived.is_derived derived.derived_parts
  cases crs <;> simp

/-- `derived_base` of a CRS is where its deriving conversion starts. -/
theorem n8_derived_base (crs base : Crs α) (h : derived.derived_base crs = some base) :
    ∃ c, derived.derived_parts crs = some (c, base) ∧ c.source_crs = some base ∧ c.target_crs = some crs := by
  unfold derived.derived_base at h
  obtain ⟨⟨c, b⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  cases h2
  exact ⟨c, h1, n8_derived_parts _ _ _ h1⟩

theorem joint_loop (l : List (ObjectDomain α)) (init r : Option (ObjectDomain α)) (f : ObjectDomain α → Option (ObjectDomain α) → Option (ForInStep (Option (ObjectDomain α))))
    (hf : ∀ p s t, f p s = some t → ∃ d, t = .yield (some d)) (h : forIn l init f = some r) :
    r = none ↔ l = [] ∧ init = none := by
  induction l generalizing init with
  | nil => cases h; simp
  | cons a l ih =>
    rw [List.forIn_cons] at h
    cases ht : f a init with
    | none => rw [ht] at h; cases h
    | some t =>
      obtain ⟨d, rfl⟩ := hf _ _ _ ht
      rw [ht] at h
      have := ih (some d) h
      simp [this]

/-- When `joint_extent` answers, it has no extent exactly when no step has one. -/
theorem n8_joint_extent (steps : Array (CoordinateOperation α)) (r : Option (ObjectDomain α))
    (h : derived.joint_extent steps = some r) :
    r = none ↔ ∀ o ∈ steps, factory.operation_extent o = none := by
  unfold derived.joint_extent at h
  dsimp only at h
  rw [← Array.forIn_toList] at h
  obtain ⟨s, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  cases h2
  rw [joint_loop _ _ _ _ ?_ h1]
  · simp
  · intro p s t ht
    cases s with
    | none => cases ht; exact ⟨_, rfl⟩
    | some q =>
      obtain ⟨e, _, h4⟩ := Option.bind_eq_some_iff.1 ht
      cases h4; exact ⟨_, rfl⟩

end ProjModel.N8Derived

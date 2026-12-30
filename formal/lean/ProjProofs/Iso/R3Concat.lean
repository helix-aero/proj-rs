import ProjProofs.Reals
import ProjModel.Gen.iso19111.buildop.s11

/-! # The interpolation CRS of a chain of operations -/

namespace ProjModel.R3Concat

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.buildop

variable {α : Type} [Num α]

/-- `c` is the interpolation CRS that a chain shares: that of the first step that has one, and every step after that one has one
that is equivalent. -/
def Shared (l : List (CoordinateOperation α)) (c : Crs α) : Prop :=
  ∃ a s b, l = a ++ s :: b ∧ (∀ x ∈ a, interpolation_crs_of x = none) ∧ interpolation_crs_of s = some c
    ∧ ∀ x ∈ b, ∃ d, interpolation_crs_of x = some d ∧ d.is_equivalent_to_with c equiv.Equivalence.Equivalent = true

private def r3_step (s : CoordinateOperation α) (p : Option (Crs α) × Bool) : Option (Crs α) × Bool :=
  if p.2 = true then
    match p.1, interpolation_crs_of s with
    | none, d => (d, p.2)
    | some c, some d => if d.is_equivalent_to_with c equiv.Equivalence.Equivalent = true then p else (none, false)
    | some _, none => (none, false)
  else p

private theorem r3_forIn (l : List (CoordinateOperation α)) (p : Option (Crs α) × Bool)
    (f : CoordinateOperation α → Option (Crs α) × Bool → Id (ForInStep (Option (Crs α) × Bool)))
    (hf : ∀ s p, f s p = pure (.yield (r3_step s p))) :
    forIn l p f = pure (l.foldl (fun p s => r3_step s p) p) := by
  induction l generalizing p with
  | nil => rfl
  | cons m l ih => rw [List.forIn_cons, hf, List.foldl_cons]; exact ih _

private theorem r3_dead (l : List (CoordinateOperation α)) : l.foldl (fun p s => r3_step s p) (none, false) = (none, false) := by
  induction l with
  | nil => rfl
  | cons s l ih => rw [List.foldl_cons]; exact ih

private theorem r3_live (l : List (CoordinateOperation α)) (c d : Crs α) :
    (l.foldl (fun p s => r3_step s p) (some c, true)).1 = some d ↔
      d = c ∧ ∀ x ∈ l, ∃ e, interpolation_crs_of x = some e ∧ e.is_equivalent_to_with c equiv.Equivalence.Equivalent = true := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨rfl, by simp⟩
    · rintro ⟨rfl, -⟩; rfl
  | cons s l ih =>
    rw [List.foldl_cons]
    unfold r3_step
    cases h : interpolation_crs_of s with
    | none =>
      simp only [ite_true]
      have := r3_dead l
      unfold r3_step at this
      rw [this]; simp [h]
    | some e =>
      simp only [ite_true]
      split_ifs with g
      · unfold r3_step at ih
        rw [ih]; simp [h, g]
      · have := r3_dead l
        unfold r3_step at this
        rw [this]; simp [h, g]

private theorem r3_fold (l : List (CoordinateOperation α)) (c : Crs α) :
    (l.foldl (fun p s => r3_step s p) (none, true)).1 = some c ↔ Shared l c := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨a, s, b, h, -⟩; simp at h
  | cons s l ih =>
    have e : r3_step s (none, true) = (interpolation_crs_of s, true) := by simp [r3_step]
    rw [List.foldl_cons, e]
    cases h : interpolation_crs_of s with
    | none =>
      rw [ih]
      constructor
      · rintro ⟨a, x, b, rfl, h1, h2, h3⟩
        exact ⟨s :: a, x, b, rfl, by simpa [h] using h1, h2, h3⟩
      · rintro ⟨a, x, b, h0, h1, h2, h3⟩
        cases a with
        | nil => cases h0; rw [h] at h2; cases h2
        | cons y a => cases h0; exact ⟨a, x, b, rfl, fun z hz => h1 z (by simp [hz]), h2, h3⟩
    | some d =>
      rw [r3_live]
      constructor
      · rintro ⟨rfl, h1⟩
        exact ⟨[], s, l, rfl, by simp, h, h1⟩
      · rintro ⟨a, x, b, h0, h1, h2, h3⟩
        cases a with
        | nil => cases h0; rw [h] at h2; cases h2; exact ⟨rfl, h3⟩
        | cons y a => cases h0; have := h1 s (by simp); rw [h] at this; cases this

/-- The interpolation CRS of a chain is the one its steps share. When they share none, only a chain of two steps between two
vertical CRS has one: the geographic CRS where the first step arrives. -/
theorem r3_concatenation_interpolation (steps : Array (CoordinateOperation α)) (c : Crs α) :
    (Shared steps.toList c → concatenation_interpolation steps = some c)
      ∧ (concatenation_interpolation steps = some c → Shared steps.toList c
          ∨ ∃ x y u v g, steps.toList = [x, y] ∧ x.source_crs = some (.Vertical u) ∧ y.target_crs = some (.Vertical v)
              ∧ x.target_crs = some c ∧ y.source_crs = some g ∧ (factory.geographic_of c).isSome = true
              ∧ c.is_equivalent_to_with g equiv.Equivalence.Equivalent = true) := by
  have body : ∀ (f : CoordinateOperation α → Option (Crs α) × Bool → Id (ForInStep (Option (Crs α) × Bool))),
      (∀ s p, f s p = pure (.yield (r3_step s p))) →
      forIn steps (none, true) f = pure (steps.toList.foldl (fun p s => r3_step s p) (none, true)) := by
    intro f hf
    rw [← Array.forIn_toList]; exact r3_forIn _ _ _ hf
  unfold concatenation_interpolation
  dsimp only
  rw [body _ (by
    rintro s ⟨i, v⟩
    unfold r3_step
    cases v
    · rfl
    · cases i <;> cases interpolation_crs_of s <;> simp
      split_ifs <;> rfl)]
  have key := r3_fold steps.toList
  generalize steps.toList.foldl (fun p s => r3_step s p) (none, true) = q at key ⊢
  obtain ⟨i, v⟩ := q
  dsimp only at key
  simp only [pure_bind]
  cases i with
  | some d => exact ⟨fun h => (key c).2 h, fun h => Or.inl ((key c).1 h)⟩
  | none =>
    refine ⟨fun h => absurd ((key c).2 h) (by simp), fun h => Or.inr ?_⟩
    dsimp only at h
    split_ifs at h with n
    · obtain ⟨l⟩ := steps
      match l, n with
      | [x, y], _ =>
        change (match (x.source_crs, y.target_crs) with
          | (some (.Vertical _), some (.Vertical _)) => (match (x.target_crs, y.source_crs) with
            | (some g, some h) => if ((factory.geographic_of g).isSome = true ∧ (factory.geographic_of h).isSome = true) ∧
                g.is_equivalent_to_with h equiv.Equivalence.Equivalent = true then some g else none
            | _ => none)
          | _ => none : Option (Crs α)) = some c at h
        split at h
        · rename_i u v e
          split at h
          · rename_i g g' e'
            split_ifs at h with q
            cases h
            simp only [Prod.mk.injEq] at e e'
            exact ⟨x, y, u, v, g', rfl, e.1, e.2, e'.1, e'.2, q.1.1, q.2⟩
          · cases h
        · cases h
    · cases h

end ProjModel.R3Concat

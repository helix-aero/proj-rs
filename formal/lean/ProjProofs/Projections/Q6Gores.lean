import ProjProofs.LemmasC
import ProjModel.Gen.projections.interrupted.s01

/-! # `+gores=`: what the list says, and what it refuses -/

namespace ProjModel.Gen.projections.interrupted

variable {α : Type} [Num α]

/-- What one piece of the list between two commas gives. -/
private def q6Piece (piece : String) : Except engine.CreateError α :=
  if (Rs.trim piece).isEmpty = true then .error (.IllegalValue "gores")
  else match (Rs.parseF (Rs.trim piece) : Except Unit α) with
    | .ok v => if Num.isFinite v = true then .ok v else .error (.IllegalValue "gores")
    | .error _ => .error (.IllegalValue "gores")

private theorem q6_gore_loop (l : List String) (acc : Array α)
    (f : String → Array α → Except engine.CreateError (ForInStep (Array α)))
    (hf : ∀ p a, f p a = if p.isEmpty = true then .ok (.yield a) else
      (q6Piece p).map fun v => .yield (a.push v)) :
    (∀ r, forIn (m := Except engine.CreateError) l acc f = .ok r →
      ∃ vs : List α, r.toList = acc.toList ++ vs ∧
        List.Forall₂ (fun p v => q6Piece p = .ok v) (l.filter fun p => !p.isEmpty) vs) ∧
    (∀ e, forIn (m := Except engine.CreateError) l acc f = .error e →
      e = .IllegalValue "gores" ∧ ∃ p ∈ l, p.isEmpty = false ∧ (q6Piece p : Except _ α) = .error e) := by
  have only : ∀ p e, (q6Piece p : Except _ α) = .error e → e = .IllegalValue "gores" := by
    intro p e h
    unfold q6Piece at h
    split at h
    · cases h; rfl
    · split at h
      · split at h
        · cases h
        · cases h; rfl
      · cases h; rfl
  induction l generalizing acc with
  | nil =>
    rw [List.forIn_nil]
    exact ⟨fun r h => ⟨[], by cases h; simp, List.Forall₂.nil⟩, fun e h => by cases h⟩
  | cons p l ih =>
    rw [List.forIn_cons, hf]
    cases hp : p.isEmpty with
    | true =>
      obtain ⟨i1, i2⟩ := ih acc
      constructor
      · intro r h
        obtain ⟨vs, h1, h2⟩ := i1 r h
        exact ⟨vs, h1, by rw [List.filter_cons, hp]; exact h2⟩
      · intro e h
        obtain ⟨h1, q, hq, h2⟩ := i2 e h
        exact ⟨h1, q, List.mem_cons_of_mem _ hq, h2⟩
    | false =>
      rw [ite_eq_right (by simp)]
      cases hv : (q6Piece p : Except _ α) with
      | error e =>
        refine ⟨fun r h => (by cases h), fun e' h => ?_⟩
        have : e = e' := by cases h; rfl
        subst this
        exact ⟨only p e hv, p, List.mem_cons_self .., hp, hv⟩
      | ok v =>
        obtain ⟨i1, i2⟩ := ih (acc.push v)
        constructor
        · intro r h
          obtain ⟨vs, h1, h2⟩ := i1 r h
          refine ⟨v :: vs, by rw [h1]; simp, ?_⟩
          rw [List.filter_cons, hp]
          exact List.Forall₂.cons hv h2
        · intro e h
          obtain ⟨h1, q, hq, h2⟩ := i2 e h
          exact ⟨h1, q, List.mem_cons_of_mem _ hq, h2⟩

/-- A list of gores that is accepted has one width for each piece between commas that is not empty, in order: the number
the piece reads as once its white space is gone, and it is finite. A refusal is always about `gores`, and some piece
that is not empty is blank or no finite number. -/
theorem q6_parse_gore_list (t : String) :
    (∀ r : Array α, parse_gore_list t = .ok r →
      List.Forall₂ (fun p v => (Rs.trim p).isEmpty = false ∧ Rs.parseF (Rs.trim p) = Except.ok v ∧ Num.isFinite v = true)
        ((Rs.split t (Rs.pChar ',')).toList.filter fun p => !p.isEmpty) r.toList) ∧
    (∀ e, parse_gore_list (α := α) t = .error e → e = .IllegalValue "gores" ∧
      ∃ p ∈ (Rs.split t (Rs.pChar ',')).toList, p.isEmpty = false ∧ ((Rs.trim p).isEmpty = true ∨
        ∀ v : α, Rs.parseF (Rs.trim p) = Except.ok v → Num.isFinite v = false)) := by
  have L : (∀ r : Array α, parse_gore_list t = .ok r → ∃ vs : List α, r.toList = (#[] : Array α).toList ++ vs ∧
        List.Forall₂ (fun p v => q6Piece p = .ok v)
          ((Rs.split t (Rs.pChar ',')).toList.filter fun p => !p.isEmpty) vs) ∧
      (∀ e, parse_gore_list (α := α) t = .error e → e = .IllegalValue "gores" ∧
        ∃ p ∈ (Rs.split t (Rs.pChar ',')).toList, p.isEmpty = false ∧ (q6Piece p : Except _ α) = .error e) := by
    unfold parse_gore_list
    generalize Rs.split t (Rs.pChar ',') = pieces
    dsimp only
    rw [← Array.forIn_toList]
    simp only [bind_pure]
    refine q6_gore_loop pieces.toList #[] _ fun p a => ?_
    split
    · rfl
    · unfold q6Piece
      split
      · rfl
      · cases (Rs.parseF (Rs.trim p) : Except Unit α) with
        | error e => rfl
        | ok v =>
          dsimp only [Except.mapError, bind, Except.bind]
          cases hv : Num.isFinite v <;> rfl
  constructor
  · intro r h
    obtain ⟨vs, h1, h2⟩ := L.1 r h
    rw [show r.toList = vs by simpa using h1]
    refine h2.imp fun p v hp => ?_
    unfold q6Piece at hp
    split at hp
    · cases hp
    · next hb =>
      split at hp
      · next w hw =>
        split at hp
        · next hw2 => cases hp; exact ⟨by simpa using hb, hw, hw2⟩
        · cases hp
      · cases hp
  · intro e h
    obtain ⟨h1, p, hp, h2, h3⟩ := L.2 e h
    refine ⟨h1, p, hp, h2, ?_⟩
    unfold q6Piece at h3
    split at h3
    · next hb => exact Or.inl hb
    · refine Or.inr fun v hv => ?_
      rw [hv] at h3
      dsimp only at h3
      split at h3
      · cases h3
      · next hb => simpa using hb

end ProjModel.Gen.projections.interrupted

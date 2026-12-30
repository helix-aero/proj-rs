import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.property.s02

/-! # `set_identified_properties`: which properties are read, and what they give -/

set_option linter.unusedSectionVars false

namespace ProjModel.N8Property

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.property

variable {α : Type} [Num α]

def grow {β ε : Type} (acc : Except ε (Array β)) (x : Except ε β) : Except ε (Array β) := do
  let acc ← acc
  let x ← x
  return acc.push x

theorem grow_stuck {β ε : Type} (e : ε) (l : List (Except ε β)) : l.foldl grow (.error e) = .error e := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

theorem sequence_acc {β γ ε : Type} (g : γ → Except ε β) (inj : β → γ) (hg : ∀ x y, g x = .ok y → x = inj y) (l : List γ) :
    ∀ (acc r : Array β), (l.map g).foldl grow (.ok acc) = .ok r → r.toList.map inj = acc.toList.map inj ++ l := by
  induction l with
  | nil => intro acc r h; cases h; simp
  | cons x l ih =>
    intro acc r h
    rw [List.map_cons, List.foldl_cons] at h
    cases hx : g x with
    | error e =>
      rw [hx] at h
      have h : (l.map g).foldl grow (.error e) = .ok r := h
      rw [grow_stuck] at h
      cases h
    | ok y =>
      rw [hx] at h
      rw [ih _ _ h, hg x y hx]
      simp

theorem sequence_map {β γ ε : Type} (g : γ → Except ε β) (inj : β → γ) (hg : ∀ x y, g x = .ok y → x = inj y) (a : Array γ) (r : Array β)
    (h : Rs.sequence (a.map g) = .ok r) : a = r.map inj := by
  have h : (a.map g).foldl grow (.ok #[]) = .ok r := h
  rw [← Array.foldl_toList, Array.toList_map] at h
  have := sequence_acc g inj hg a.toList #[] r h
  apply Array.toList_inj.1
  simpa using this.symm

/-- One value read under a key: nothing there and the old one stays, or a value of the right kind. -/
def Read {β : Type} (m : PropertyMap) (key : String) (old new : β) (shape : PropertyValue → β → Prop) : Prop :=
  (m.get (α := α) key = none ∧ new = old) ∨ ∃ v, m.get (α := α) key = some v ∧ shape v new

/-- One property: the value under the key goes through `read`, and the rest follows. -/
def at' {β : Type} (m : PropertyMap) (key : String) (old : β) (read : PropertyValue → Except InvalidValueTypeError β)
    (k : β → Except InvalidValueTypeError (Identified α)) : Except InvalidValueTypeError (Identified α) :=
  match m.get (α := α) key with
  | some v => read v >>= k
  | _ => k old

theorem stage {β : Type} (m : PropertyMap) (key : String) (old : β) (read : PropertyValue → Except InvalidValueTypeError β)
    (shape : PropertyValue → β → Prop) (k : β → Except InvalidValueTypeError (Identified α)) (r : Identified α)
    (hr : ∀ v x, read v = .ok x → shape v x) (h : at' m key old read k = .ok r) :
    ∃ x, Read (α := α) m key old x shape ∧ k x = .ok r := by
  unfold at' at h
  unfold Read
  cases hv : m.get (α := α) key with
  | none => rw [hv] at h; exact ⟨old, Or.inl ⟨rfl, rfl⟩, h⟩
  | some v =>
    rw [hv] at h
    obtain ⟨x, hx, h⟩ := LotC.bind_eq_ok h
    exact ⟨x, Or.inr ⟨v, rfl, hr v x hx⟩, h⟩

def readText (key : String) : PropertyValue → Except InvalidValueTypeError String
  | .Text t => .ok t
  | _ => .error (InvalidValueTypeError.for_key (α := α) key)

def readBool (key : String) : PropertyValue → Except InvalidValueTypeError Bool
  | .Bool t => .ok t
  | _ => .error (InvalidValueTypeError.for_key (α := α) key)

def readIds (key : String) : PropertyValue → Except InvalidValueTypeError (Array Identifier)
  | .Identifier t => .ok #[t]
  | .Array l => Rs.sequence (l.map fun item => match item with | .Identifier t => .ok t | _ => .error (InvalidValueTypeError.for_key (α := α) key))
  | _ => .error (InvalidValueTypeError.for_key (α := α) key)

def readTexts (key : String) : PropertyValue → Except InvalidValueTypeError (Array String)
  | .Text t => .ok #[t]
  | .Array l => Rs.sequence (l.map fun item => match item with | .Text t => .ok t | _ => .error (InvalidValueTypeError.for_key (α := α) key))
  | _ => .error (InvalidValueTypeError.for_key (α := α) key)

def stages (i : Identified α) (m : PropertyMap) : Except InvalidValueTypeError (Identified α) :=
  at' m (NAME_KEY (α := α)) i.name (readText (α := α) (NAME_KEY (α := α))) fun n =>
  at' m (IDENTIFIERS_KEY (α := α)) i.identifiers (readIds (α := α) (IDENTIFIERS_KEY (α := α))) fun ids =>
  at' m (ALIAS_KEY (α := α)) i.aliases (readTexts (α := α) (ALIAS_KEY (α := α))) fun al =>
  at' m (REMARKS_KEY (α := α)) i.remarks (readText (α := α) (REMARKS_KEY (α := α))) fun rem =>
  at' m (DEPRECATED_KEY (α := α)) i.deprecated (readBool (α := α) (DEPRECATED_KEY (α := α))) fun d =>
  .ok { i with name := n, identifiers := ids, aliases := al, remarks := rem, deprecated := d }

theorem set_eq (i : Identified α) (m : PropertyMap) : set_identified_properties i m = stages i m := by
  unfold set_identified_properties stages at'
  dsimp only
  generalize m.get (α := α) (NAME_KEY (α := α)) = v1
  generalize m.get (α := α) (IDENTIFIERS_KEY (α := α)) = v2
  generalize m.get (α := α) (ALIAS_KEY (α := α)) = v3
  generalize m.get (α := α) (REMARKS_KEY (α := α)) = v4
  generalize m.get (α := α) (DEPRECATED_KEY (α := α)) = v5
  cases i
  rcases v1 with _ | (_ | _ | _ | _ | _ | _) <;> try rfl
  all_goals
    dsimp only [readText, LotC.except_bind_ok]
    rcases v2 with _ | (_ | _ | _ | _ | _ | l) <;> try rfl
  all_goals
    dsimp only [readIds, LotC.except_bind_ok]
    try (apply bind_congr; intro ids)
    rcases v3 with _ | (_ | _ | _ | _ | _ | l) <;> try rfl
  all_goals
    dsimp only [readTexts, LotC.except_bind_ok]
    try (apply bind_congr; intro al)
    rcases v4 with _ | (_ | _ | _ | _ | _ | _) <;> try rfl
  all_goals
    dsimp only [readText, LotC.except_bind_ok]
    rcases v5 with _ | (_ | _ | _ | _ | _ | _) <;> rfl

/-- Every answer of `set_identified_properties`: the name, the identifiers, the aliases, the remarks and the deprecation come
from their key, or stay when the key is missing; a list of identifiers or of aliases is taken whole and in its order; nothing
else of the object changes. A value of another kind is refused. -/
theorem n8_set_identified_properties (i r : Identified α) (m : PropertyMap) (h : set_identified_properties i m = .ok r) :
    Read (α := α) m (NAME_KEY (α := α)) i.name r.name (fun v x => v = .Text x) ∧
    Read (α := α) m (IDENTIFIERS_KEY (α := α)) i.identifiers r.identifiers (fun v x => (∃ y, v = .Identifier y ∧ x = #[y]) ∨ v = .Array (x.map .Identifier)) ∧
    Read (α := α) m (ALIAS_KEY (α := α)) i.aliases r.aliases (fun v x => (∃ y, v = .Text y ∧ x = #[y]) ∨ v = .Array (x.map .Text)) ∧
    Read (α := α) m (REMARKS_KEY (α := α)) i.remarks r.remarks (fun v x => v = .Text x) ∧
    Read (α := α) m (DEPRECATED_KEY (α := α)) i.deprecated r.deprecated (fun v x => v = .Bool x) ∧
    r = { i with name := r.name, identifiers := r.identifiers, aliases := r.aliases, remarks := r.remarks, deprecated := r.deprecated } := by
  rw [set_eq] at h
  obtain ⟨n, h1, h⟩ := stage m _ _ _ (fun v x => v = .Text x) _ r (by
    intro v s h
    unfold readText at h
    split at h <;> cases h
    rfl) h
  obtain ⟨ids, h2, h⟩ := stage m _ _ _ (fun v x => (∃ y, v = .Identifier y ∧ x = #[y]) ∨ v = .Array (x.map .Identifier)) _ r (by
    intro v s h
    unfold readIds at h
    split at h
    · cases h; exact Or.inl ⟨_, rfl, rfl⟩
    · refine Or.inr (congrArg _ (sequence_map _ PropertyValue.Identifier ?_ _ _ h))
      intro x y h
      split at h <;> cases h
      rfl
    · cases h) h
  obtain ⟨al, h3, h⟩ := stage m _ _ _ (fun v x => (∃ y, v = .Text y ∧ x = #[y]) ∨ v = .Array (x.map .Text)) _ r (by
    intro v s h
    unfold readTexts at h
    split at h
    · cases h; exact Or.inl ⟨_, rfl, rfl⟩
    · refine Or.inr (congrArg _ (sequence_map _ PropertyValue.Text ?_ _ _ h))
      intro x y h
      split at h <;> cases h
      rfl
    · cases h) h
  obtain ⟨rem, h4, h⟩ := stage m _ _ _ (fun v x => v = .Text x) _ r (by
    intro v s h
    unfold readText at h
    split at h <;> cases h
    rfl) h
  obtain ⟨d, h5, h⟩ := stage m _ _ _ (fun v x => v = .Bool x) _ r (by
    intro v s h
    unfold readBool at h
    split at h <;> cases h
    rfl) h
  cases h
  exact ⟨h1, h2, h3, h4, h5, rfl⟩

end ProjModel.N8Property
